"""Assemble real PTX with the CUDA driver JIT. One thread per input triple."""
import ctypes as ct
import struct
import sys

cuda = ct.CDLL('libcuda.so.1')
ptr = ct.c_void_p
ref = ct.byref


def call(name, *args):
    code = getattr(cuda, 'cu' + name)(*args)
    if code:
        msg = ct.c_char_p()
        cuda.cuGetErrorString(code, ref(msg))
        raise RuntimeError(f'{name}: {code} {msg.value}')


def kernel(w, flush, count):
    ftz = '.ftz' if flush and w == 32 else ''
    ty = f'f{w}'
    code = [f""".version 8.0
.target sm_80
.address_size 64
.visible .entry golden(.param .u64 src, .param .u64 dst) {{
.reg .u64 s,d,t,u,raw;
.reg .u32 i,j,k,low;
.reg .pred p;
.reg .{ty} a,b,c;
mov.u32 i,%ctaid.x;
mov.u32 j,%ntid.x;
mov.u32 k,%tid.x;
mad.lo.u32 i,i,j,k;
setp.ge.u32 p,i,{count};
@p ret;
ld.param.u64 s,[src];
ld.param.u64 d,[dst];
mul.wide.u32 t,i,24;
add.u64 s,s,t;
mul.wide.u32 t,i,184;
add.u64 d,d,t;
ld.global.u64 raw,[s];
cvt.u32.u64 low,raw;
ld.global.{ty} a,[s];
ld.global.{ty} b,[s+8];
ld.global.{ty} c,[s+16];"""]
    outputs = []

    def emit(inst, args, dest=ty):
        idx = len(outputs)
        reg = f'r{idx}'
        outputs.append(dest)
        code.append(f'.reg .{dest} {reg};')
        code.append(f'{inst} {reg},{args};')
        if dest.endswith('32'):
            code.append(f'mov.b32 j,{reg}; cvt.u64.u32 u,j;')
        else:
            code.append(f'mov.b64 u,{reg};')
        code.append(f'st.global.u64 [d+{idx*8}],u;')

    for op in ['neg','abs','add.rn','sub.rn','mul.rn','div.rn','sqrt.rn','fma.rn','min','max']:
        args = 'a' if op in ('neg','abs','sqrt.rn') else 'a,b,c' if op == 'fma.rn' else 'a,b'
        emit(f'{op}{ftz}.{ty}', args)
    for cond in ['eq','lt','le','nan']:
        code.append(f'setp.{cond}{ftz}.{ty} p,a,b;')
        emit('selp.u32', '1,0,p', 'u32')
    other = 'f64' if w == 32 else 'f32'
    rnd = '' if w == 32 else '.rn'
    emit(f"cvt{rnd}{'.ftz' if flush else ''}.{other}.{ty}", 'a', other)
    ints = ['s32','u32','s64','u64']
    for typ in ints:
        rnd = '.rn'
        emit(f'cvt{rnd}{ftz}.{ty}.{typ}', 'low' if typ.endswith('32') else 'raw')
    for typ in ints:
        emit(f'cvt.rzi{ftz}.{typ}.{ty}', 'a', typ)
    assert len(outputs) == 23
    return ('\n'.join(code) + '\nret;\n}').encode()


def run(w, rows, flush):
    mod, fun, src, dst = ptr(), ptr(), ptr(), ptr()
    data = b''.join(struct.pack('<QQQ', *row) for row in rows)
    result = ct.create_string_buffer(184 * len(rows))
    log = ct.create_string_buffer(4096)
    try:
        call('ModuleLoadDataEx', ref(mod), kernel(w, flush, len(rows)), 2,
             (ct.c_int*2)(5, 6), (ptr*2)(ct.addressof(log), len(log)))
    except RuntimeError:
        print(log.value.decode(), file=sys.stderr)
        raise
    call('ModuleGetFunction', ref(fun), mod, b'golden')
    call('MemAlloc_v2', ref(src), len(data))
    call('MemAlloc_v2', ref(dst), len(result))
    call('MemcpyHtoD_v2', src, data, len(data))
    args = (ptr * 2)(ct.addressof(src), ct.addressof(dst))
    call('LaunchKernel', fun, (len(rows)+127)//128, 1, 1, 128, 1, 1, 0, None, args, None)
    call('MemcpyDtoH_v2', result, dst, len(result))
    call('MemFree_v2', src)
    call('MemFree_v2', dst)
    call('ModuleUnload', mod)
    return iter(struct.iter_unpack('<23Q', result))


call('Init', 0)
ctx = ptr()
call('DevicePrimaryCtxRetain', ref(ctx), 0)
call('CtxSetCurrent', ctx)
vectors = [list(map(int, line.split())) for line in sys.stdin]
results = {w: run(w, [row for width,*row in vectors if width == w], sys.argv[1]=='ftz')
           for w in (32,64) if any(v[0] == w for v in vectors)}
for width,*_ in vectors:
    print(' '.join(f'{v:x}' for v in next(results[width])))
call('DevicePrimaryCtxRelease_v2', 0)
