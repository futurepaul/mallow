"""Compare raw words and status flags without normalizing NaNs."""
import collections
import itertools
from pathlib import Path
import random
import shlex
import struct
import subprocess
import sys


def vectors(w):
    rng = random.Random(7542019 + w)
    s, bias = (23, 127) if w == 32 else (52, 1023)
    sign = 1 << (w-1)
    base = 1 << s
    inf = sign - base
    one = bias * base
    half = one - base
    qnan = inf + base//2
    pool = [0, 1, 2, base//2, base-2, base-1, base, base+1, base+2,
            one-(s+1)*base, half, one-2, one-1, one, one+1, one+2,
            one+base, one+base*3//2, one+2*base-1, one+2*base, one+2*base+1,
            inf-2, inf-1, inf, inf+1, inf+0x12345, qnan-1, qnan, qnan+0x123, sign-1]
    pool += [sign+x for x in pool]
    for a,b in itertools.product(pool,repeat=2):
        yield a,b,rng.choice(pool)
    for a,b,c in itertools.product([0,sign,inf,inf+sign,one,inf+9,qnan+7,sign+qnan+6], repeat=3):
        yield a,b,c
    for a in [one-2,one-1,one,one+1,one+2,half,inf-1,base,base+1]:
        for b in [one-2,one-1,one,one+1,one+2,half,one+base]:
            for c in [sign+one,sign+a,sign+b,sign+base]:
                yield a,b,c
    # Exact normal product at a halfway point. Even a wider intermediate
    # can lose the tiny addend, then round the tie in the wrong direction.
    yield one+1, one+base//2, sign+base
    yield one+3, one+base//2, base
    for k in [24,31,32,53,63,64]:
        for delta in [-2,-1,0,1,2]:
            for a in [((bias+k)<<s)+delta, (1<<k)+delta]:
                yield a % (1<<64),one,0
                yield (a | sign) % (1<<64),one,0
    if w == 32:
        yield 0xbd9362d4,0x3f0c4b15,0x3ec0aef6  # cinema Horner step
        for b in [0xb3000000,0xb3000001,0xb2ffffff]:
            yield base,b,base
    if w == 64:
        for a in [0x3690000000000000,0x380fffffe0000000,0x380ffffff0000000,0x3ff0000010000000,0x47effffff0000000]:
            for delta in [-1,0,1]:
                yield a+delta,one,0
                yield sign+a+delta,one,0
    for _ in range(4096):
        yield rng.getrandbits(64),rng.getrandbits(w),rng.getrandbits(w)


def x86_unsigned_cases(w):
    # Round finite inputs to the source width. In f32, both 2**k - 1
    # cases round up. Supply NaNs as raw words to preserve signaling bits.
    fmt, inf, quiet = (">f", 0x7f800000, 1 << 22) if w == 32 else (">d", 0x7ff0000000000000, 1 << 51)
    sign = 1 << (w - 1)
    for x in [0., -0., -1., -2., -0.5, 1.5, 2**31-1, 2**31, 2**32-1, 2**32,
              2**32+1024, -2**63, 2**63, 2**64]:
        yield w, int.from_bytes(struct.pack(fmt, x), 'big'), 0, 0
    for bits in [inf, inf | quiet | 1, inf | 1]:
        yield w, bits, 0, 0
        yield w, sign | bits, 0, 0


def columns(profile):
    arith = 'add sub mul div sqrt fma'.split()
    names = ['neg','abs'] + (arith[:-1] if profile == 'wasm' else arith)
    names += 'min max eq lt le unordered convert fromI32 fromU32 fromI64 fromU64 toI32 toU32 toI64 toU64'.split()
    if profile == 'arm':
        names += ['minnm','maxnm'] + [f'{op}.dn' for op in arith + ['min','max']]
    if profile in ('arm','x86'):
        names += [f'{op}.{mode}' for mode in ['rtz','rdn','rup'] for op in arith]
        names.append('underflow.mul')
    return names


def compare(profile, cmd, vectors):
    if profile == 'x86':
        vectors = vectors + [row for w in (32, 64) for row in x86_unsigned_cases(w)]
    data = ''.join(' '.join(map(str,row))+'\n' for row in vectors).encode()

    def rows(command):
        result = subprocess.run(command, input=data, stdout=subprocess.PIPE, check=True)
        return result.stdout.splitlines()
    actual = rows(cmd)
    expected = rows(['../../lean/.lake/build/bin/mw-ieee754-eval', profile])
    names = columns(profile)
    errors = collections.Counter()
    bits = 0
    for vector, obs, model in zip(vectors, actual, expected, strict=True):
        w,a,b,c = vector
        for name, left, right in zip(names, obs.split(), model.split(), strict=True):
            diff = int(left,16) ^ int(right,16)
            if diff:
                key = f'f{w}.{name}'
                if errors[key] < 3:
                    print(f'{profile} {key} {a:x} {b:x} {c:x}: hardware {left.decode()} Lean {right.decode()}')
                errors[key] += 1
                bits += diff.bit_count()
    print(f'{profile}: {len(vectors)} triples, {len(names)*len(vectors)} results, {bits} differing bits', flush=True)
    if errors:
        print(errors)
    return bool(errors)


source = 'SOURCE=' + shlex.quote(Path('native.c').read_text()) + '\n' + Path('run_native.sh').read_text()
commands = {
    'x86': ['bash','-c',source],
    'arm': ['ssh','mac','bash -c ' + shlex.quote(source)],
    'wasm': ['node','--liftoff-only','wasm.js'],
    'rn': ['python3','gpu.py','rn'],
    'ftz': ['python3','gpu.py','ftz'],
}
cases = [(w,*v) for w in [32,64] for v in vectors(w)]
failed = [p for p in sys.argv[1:] or commands if compare(p, commands[p], cases)]
sys.exit(bool(failed))
