.intel_syntax noprefix
.text

.globl mw_bloom_psf_h_b8_row_f32_base
.type mw_bloom_psf_h_b8_row_f32_base, @function
mw_bloom_psf_h_b8_row_f32_base:
  push rbx
  cmp r8, 4
  jb .L_mw_bloom_psf_h_b8_row_f32_base_bb1
  cmp r9, r8
  jbe .L_mw_bloom_psf_h_b8_row_f32_base_bb1
  cmp r9, 268435456
  ja .L_mw_bloom_psf_h_b8_row_f32_base_bb1
  imul r8, r8, 4
  imul r9, r9, 4
  mov rbx, r9
  cmp r8, 16
  jb .L_mw_bloom_psf_h_b8_row_f32_base_bb5
  cmp rbx, r8
  jbe .L_mw_bloom_psf_h_b8_row_f32_base_bb5
  cmp rbx, rsi
  ja .L_mw_bloom_psf_h_b8_row_f32_base_bb5
  cmp rcx, 32
  jb .L_mw_bloom_psf_h_b8_row_f32_base_bb5
  mov r9, rcx
  sub r9, 16
  cmp rbx, r9
  ja .L_mw_bloom_psf_h_b8_row_f32_base_bb7
  mov r9, r8
  sub r9, 16
  cmp rcx, 33
  jb .L_mw_bloom_psf_h_b8_row_f32_base_bb13
  sub rcx, 33
.L_mw_bloom_psf_h_b8_row_f32_base_bb10:
  cmp r8, rbx
  jae .L_mw_bloom_psf_h_b8_row_f32_base_bb13
  cmp r9, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_base_bb13
  vmovss xmm0, dword ptr [rdx + r9*4]
  vmovss xmm1, dword ptr [rdx + r9*4 + 128]
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + r9*4 + 16]
  vmovss xmm2, dword ptr [rdx + r9*4 + 112]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1090519040
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + r9*4 + 32]
  vmovss xmm2, dword ptr [rdx + r9*4 + 96]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1105199104
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + r9*4 + 48]
  vmovss xmm2, dword ptr [rdx + r9*4 + 80]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1113587712
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + r9*4 + 64]
  mov eax, 1116471296
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  mov eax, 998244352
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + r8*4], xmm0
  add r8, 1
  add r9, 1
  jmp .L_mw_bloom_psf_h_b8_row_f32_base_bb10
.L_mw_bloom_psf_h_b8_row_f32_base_bb13:
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_base_bb7:
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_base_bb5:
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_base_bb1:
  pop rbx
  ret
.size mw_bloom_psf_h_b8_row_f32_base, .-mw_bloom_psf_h_b8_row_f32_base

.globl mw_bloom_psf_v_b8_row_f32_base
.type mw_bloom_psf_v_b8_row_f32_base, @function
mw_bloom_psf_v_b8_row_f32_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  mov qword ptr [rsp], r8
  mov qword ptr [rsp + 8], rcx
  cmp r9, 4
  jb .L_mw_bloom_psf_v_b8_row_f32_base_bb1
  mov rax, qword ptr [rsp]
  test rax, rax
  je .L_mw_bloom_psf_v_b8_row_f32_base_bb1
  mov rax, qword ptr [rsp]
  cmp rax, rsi
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb1
  cmp r9, 65536
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb1
  mov rax, qword ptr [rsp]
  cmp rax, 65536
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb1
  sub r9, 4
  mov r8, r9
  mov r10, qword ptr [rsp]
  imul r8, r10
  mov rcx, r8
  mov r10, qword ptr [rsp]
  add rcx, r10
  mov rsi, rcx
  mov r10, qword ptr [rsp]
  add rsi, r10
  mov rbx, rsi
  mov r10, qword ptr [rsp]
  add rbx, r10
  mov r12, rbx
  mov r10, qword ptr [rsp]
  add r12, r10
  mov r13, r12
  mov r10, qword ptr [rsp]
  add r13, r10
  mov r14, r13
  mov r10, qword ptr [rsp]
  add r14, r10
  mov r15, r14
  mov r10, qword ptr [rsp]
  add r15, r10
  mov rbp, r15
  mov r10, qword ptr [rsp]
  add rbp, r10
  mov r10, qword ptr [rsp + 8]
  cmp r8, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb3
  mov r10, qword ptr [rsp + 8]
  cmp rcx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb3
  mov r10, qword ptr [rsp + 8]
  cmp rsi, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb3
  mov r10, qword ptr [rsp + 8]
  cmp rbx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb3
  mov r10, qword ptr [rsp + 8]
  cmp r12, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb3
  mov r10, qword ptr [rsp + 8]
  cmp r13, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb3
  mov r10, qword ptr [rsp + 8]
  cmp r14, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb3
  mov r10, qword ptr [rsp + 8]
  cmp r15, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb3
  mov r10, qword ptr [rsp + 8]
  cmp rbp, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_base_bb3
  xor r9d, r9d
.L_mw_bloom_psf_v_b8_row_f32_base_bb5:
  mov r10, qword ptr [rsp]
  cmp r9, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  mov r10, qword ptr [rsp + 8]
  cmp r8, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  mov r10, qword ptr [rsp + 8]
  cmp rcx, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  mov r10, qword ptr [rsp + 8]
  cmp rsi, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  mov r10, qword ptr [rsp + 8]
  cmp rbx, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  mov r10, qword ptr [rsp + 8]
  cmp r12, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  mov r10, qword ptr [rsp + 8]
  cmp r13, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  mov r10, qword ptr [rsp + 8]
  cmp r14, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  mov r10, qword ptr [rsp + 8]
  cmp r15, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  mov r10, qword ptr [rsp + 8]
  cmp rbp, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_base_bb7
  vmovss xmm0, dword ptr [rdx + r8*4]
  vmovss xmm1, dword ptr [rdx + rbp*4]
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + rcx*4]
  vmovss xmm2, dword ptr [rdx + r15*4]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1090519040
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + rsi*4]
  vmovss xmm2, dword ptr [rdx + r14*4]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1105199104
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + rbx*4]
  vmovss xmm2, dword ptr [rdx + r13*4]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1113587712
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + r12*4]
  mov eax, 1116471296
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  mov eax, 998244352
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + r9*4], xmm0
  add r9, 1
  add r8, 1
  add rcx, 1
  add rsi, 1
  add rbx, 1
  add r12, 1
  add r13, 1
  add r14, 1
  add r15, 1
  add rbp, 1
  jmp .L_mw_bloom_psf_v_b8_row_f32_base_bb5
.L_mw_bloom_psf_v_b8_row_f32_base_bb7:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_v_b8_row_f32_base_bb3:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_v_b8_row_f32_base_bb1:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_psf_v_b8_row_f32_base, .-mw_bloom_psf_v_b8_row_f32_base

.globl mw_bloom_psf_reduce_v_b9_row_f32_base
.type mw_bloom_psf_reduce_v_b9_row_f32_base, @function
mw_bloom_psf_reduce_v_b9_row_f32_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 32
  mov qword ptr [rsp + 8], r8
  mov qword ptr [rsp + 16], rcx
  cmp r9, 2
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb1
  mov rax, qword ptr [rsp + 8]
  test rax, rax
  je .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb1
  mov rax, qword ptr [rsp + 8]
  cmp rax, rsi
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb1
  cmp r9, 32768
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb1
  mov rax, qword ptr [rsp + 8]
  cmp rax, 65536
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb1
  imul r9, r9, 2
  sub r9, 4
  mov r8, r9
  mov r10, qword ptr [rsp + 8]
  imul r8, r10
  mov rcx, r8
  mov r10, qword ptr [rsp + 8]
  add rcx, r10
  mov rsi, rcx
  mov r10, qword ptr [rsp + 8]
  add rsi, r10
  mov rbx, rsi
  mov r10, qword ptr [rsp + 8]
  add rbx, r10
  mov r12, rbx
  mov r10, qword ptr [rsp + 8]
  add r12, r10
  mov r13, r12
  mov r10, qword ptr [rsp + 8]
  add r13, r10
  mov r14, r13
  mov r10, qword ptr [rsp + 8]
  add r14, r10
  mov r15, r14
  mov r10, qword ptr [rsp + 8]
  add r15, r10
  mov rbp, r15
  mov r10, qword ptr [rsp + 8]
  add rbp, r10
  mov r9, rbp
  mov r10, qword ptr [rsp + 8]
  add r9, r10
  mov r10, qword ptr [rsp + 16]
  cmp r8, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  mov r10, qword ptr [rsp + 16]
  cmp rcx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  mov r10, qword ptr [rsp + 16]
  cmp rsi, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  mov r10, qword ptr [rsp + 16]
  cmp rbx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  mov r10, qword ptr [rsp + 16]
  cmp r12, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  mov r10, qword ptr [rsp + 16]
  cmp r13, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  mov r10, qword ptr [rsp + 16]
  cmp r14, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  mov r10, qword ptr [rsp + 16]
  cmp r15, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  mov r10, qword ptr [rsp + 16]
  cmp rbp, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  mov r10, qword ptr [rsp + 16]
  cmp r9, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3
  xor eax, eax
  mov qword ptr [rsp], rax
  mov r10, r9
  mov r9, qword ptr [rsp]
  mov qword ptr [rsp], r10
.L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb5:
  mov r10, qword ptr [rsp + 8]
  cmp r9, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov r10, qword ptr [rsp + 16]
  cmp r8, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov r10, qword ptr [rsp + 16]
  cmp rcx, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov r10, qword ptr [rsp + 16]
  cmp rsi, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov r10, qword ptr [rsp + 16]
  cmp rbx, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov r10, qword ptr [rsp + 16]
  cmp r12, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov r10, qword ptr [rsp + 16]
  cmp r13, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov r10, qword ptr [rsp + 16]
  cmp r14, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov r10, qword ptr [rsp + 16]
  cmp r15, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov r10, qword ptr [rsp + 16]
  cmp rbp, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 16]
  cmp rax, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7
  vmovss xmm0, dword ptr [rdx + r8*4]
  mov r11, qword ptr [rsp]
  vmovss xmm1, dword ptr [rdx + r11*4]
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + rcx*4]
  vmovss xmm2, dword ptr [rdx + rbp*4]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1091567616
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + rsi*4]
  vmovss xmm2, dword ptr [rdx + r15*4]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1108344832
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + rbx*4]
  vmovss xmm2, dword ptr [rdx + r14*4]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1118306304
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss xmm1, dword ptr [rdx + r12*4]
  vmovss xmm2, dword ptr [rdx + r13*4]
  vaddss xmm1, xmm1, xmm2
  mov eax, 1123811328
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  mov eax, 989855744
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + r9*4], xmm0
  add r9, 1
  add r8, 1
  add rcx, 1
  add rsi, 1
  add rbx, 1
  add r12, 1
  add r13, 1
  add r14, 1
  add r15, 1
  add rbp, 1
  mov rax, qword ptr [rsp]
  add rax, 1
  mov qword ptr [rsp], rax
  jmp .L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb5
.L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb7:
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb3:
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_reduce_v_b9_row_f32_base_bb1:
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_psf_reduce_v_b9_row_f32_base, .-mw_bloom_psf_reduce_v_b9_row_f32_base

.globl mw_bloom_blend_lerp_rgba_f32_base
.type mw_bloom_blend_lerp_rgba_f32_base, @function
mw_bloom_blend_lerp_rgba_f32_base:
  cmp rsi, rcx
  ja .L_mw_bloom_blend_lerp_rgba_f32_base_bb1
  xor r9d, r9d
  cmp rsi, 4
  jb .L_mw_bloom_blend_lerp_rgba_f32_base_bb8
  mov r8, rsi
  sub r8, 4
  cmp r9, r8
  ja .L_mw_bloom_blend_lerp_rgba_f32_base_bb8
.L_mw_bloom_blend_lerp_rgba_f32_base_bb5:
  vmovss xmm2, dword ptr [rdi + r9*4]
  vmovss xmm3, dword ptr [rdi + r9*4 + 4]
  vmovss xmm4, dword ptr [rdi + r9*4 + 8]
  vmovss xmm5, dword ptr [rdi + r9*4 + 12]
  vmovss xmm6, dword ptr [rdx + r9*4]
  vsubss xmm6, xmm6, xmm2
  vmulss xmm6, xmm6, xmm0
  vaddss xmm2, xmm2, xmm6
  vmovss dword ptr [rdi + r9*4], xmm2
  vmovss xmm2, dword ptr [rdx + r9*4 + 4]
  vsubss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  vaddss xmm2, xmm3, xmm2
  vmovss dword ptr [rdi + r9*4 + 4], xmm2
  vmovss xmm2, dword ptr [rdx + r9*4 + 8]
  vsubss xmm2, xmm2, xmm4
  vmulss xmm2, xmm2, xmm0
  vaddss xmm2, xmm4, xmm2
  vmovss dword ptr [rdi + r9*4 + 8], xmm2
  vmovss xmm2, dword ptr [rdx + r9*4 + 12]
  vsubss xmm2, xmm2, xmm5
  vmulss xmm2, xmm2, xmm1
  vaddss xmm2, xmm5, xmm2
  vmovss dword ptr [rdi + r9*4 + 12], xmm2
  add r9, 4
  cmp r9, r8
  jbe .L_mw_bloom_blend_lerp_rgba_f32_base_bb5
.L_mw_bloom_blend_lerp_rgba_f32_base_bb8:
  cmp r9, rsi
  jae .L_mw_bloom_blend_lerp_rgba_f32_base_bb10
  mov r8, r9
  and r8, 3
  cmp r8, 3
  je .L_mw_bloom_blend_lerp_rgba_f32_base_bb11
  vmovsd xmm2, xmm2, xmm0
  jmp .L_mw_bloom_blend_lerp_rgba_f32_base_bb12
.L_mw_bloom_blend_lerp_rgba_f32_base_bb11:
  vmovsd xmm2, xmm2, xmm1
.L_mw_bloom_blend_lerp_rgba_f32_base_bb12:
  vmovss xmm3, dword ptr [rdi + r9*4]
  vmovss xmm4, dword ptr [rdx + r9*4]
  vsubss xmm4, xmm4, xmm3
  vmulss xmm2, xmm4, xmm2
  vaddss xmm2, xmm3, xmm2
  vmovss dword ptr [rdi + r9*4], xmm2
  add r9, 1
  jmp .L_mw_bloom_blend_lerp_rgba_f32_base_bb8
.L_mw_bloom_blend_lerp_rgba_f32_base_bb10:
  ret
.L_mw_bloom_blend_lerp_rgba_f32_base_bb1:
  ret
.size mw_bloom_blend_lerp_rgba_f32_base, .-mw_bloom_blend_lerp_rgba_f32_base

.globl mw_bloom_expand_tap13_row_f32_base
.type mw_bloom_expand_tap13_row_f32_base, @function
mw_bloom_expand_tap13_row_f32_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 80
  cmp r9, 4
  jb .L_mw_bloom_expand_tap13_row_f32_base_bb3
  cmp r8, 20
  jb .L_mw_bloom_expand_tap13_row_f32_base_bb3
  cmp r8, 65536
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb3
  mov rbx, r8
  and rbx, 3
  test rbx, rbx
  jne .L_mw_bloom_expand_tap13_row_f32_base_bb3
  cmp rsi, 32
  jb .L_mw_bloom_expand_tap13_row_f32_base_bb3
  mov rbx, r9
  shr rbx, 1
  cmp rbx, 2
  jb .L_mw_bloom_expand_tap13_row_f32_base_bb5
  cmp rbx, 32768
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb5
  mov r12, rbx
  sub r12, 2
  imul r12, r8
  mov r13, rbx
  sub r13, 1
  imul r13, r8
  mov r14, rbx
  imul r14, r8
  mov r15, rbx
  add r15, 1
  imul r15, r8
  and r9, 1
  test r9, r9
  jne .L_mw_bloom_expand_tap13_row_f32_base_bb7
  mov r9, r12
  mov rbx, r13
  mov r12, r14
  mov r13, r15
  jmp .L_mw_bloom_expand_tap13_row_f32_base_bb8
.L_mw_bloom_expand_tap13_row_f32_base_bb7:
  mov r9, rbx
  add r9, 2
  imul r9, r8
  mov r12, rbx
  add r12, 1
  imul r12, r8
  mov r13, rbx
  imul r13, r8
  sub rbx, 1
  imul rbx, r8
  mov r10, rbx
  mov rbx, r12
  mov r12, r13
  mov r13, r10
.L_mw_bloom_expand_tap13_row_f32_base_bb8:
  cmp r9, rcx
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb12
  cmp rbx, rcx
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb12
  cmp r12, rcx
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb12
  cmp r13, rcx
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb12
  mov eax, 1001040555
  movq xmm2, rax
  xor eax, eax
  mov qword ptr [rsp + 56], rax
  mov eax, 16
  mov qword ptr [rsp + 64], rax
  cmp rcx, 17
  jae .L_mw_bloom_expand_tap13_row_f32_base_bb14
  mov rsi, r9
  mov r9, rbx
  mov r8, r12
  mov rbx, r13
  mov r12, qword ptr [rsp + 56]
  mov rcx, qword ptr [rsp + 64]
  jmp .L_mw_bloom_expand_tap13_row_f32_base_bb23
.L_mw_bloom_expand_tap13_row_f32_base_bb14:
  cmp rsi, 5
  jae .L_mw_bloom_expand_tap13_row_f32_base_bb15
  mov rsi, r9
  mov r9, rbx
  mov r8, r12
  mov rbx, r13
  mov r12, qword ptr [rsp + 56]
  mov rcx, qword ptr [rsp + 64]
  jmp .L_mw_bloom_expand_tap13_row_f32_base_bb23
.L_mw_bloom_expand_tap13_row_f32_base_bb15:
  mov r14, r8
  sub r14, 16
  mov r15, rcx
  sub r15, 17
  mov rbp, rsi
  sub rbp, 5
  mov rsi, r9
  mov r9, rbx
  mov r8, r12
  mov rbx, r13
  mov rcx, qword ptr [rsp + 64]
  mov r12, qword ptr [rsp + 56]
.L_mw_bloom_expand_tap13_row_f32_base_bb16:
  cmp r12, r14
  jae .L_mw_bloom_expand_tap13_row_f32_base_bb23
  cmp rsi, r15
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb23
  cmp r9, r15
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb23
  cmp r8, r15
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb23
  cmp rbx, r15
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb23
  cmp rcx, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_base_bb23
  mov r13, r12
  and r13, 3
  cmp r13, 3
  je .L_mw_bloom_expand_tap13_row_f32_base_bb19
  vmovsd xmm3, xmm3, xmm0
  jmp .L_mw_bloom_expand_tap13_row_f32_base_bb20
.L_mw_bloom_expand_tap13_row_f32_base_bb19:
  vmovsd xmm3, xmm3, xmm1
.L_mw_bloom_expand_tap13_row_f32_base_bb20:
  vmovss xmm4, dword ptr [rdx + rsi*4 + 32]
  mov eax, 1077936128
  movq xmm5, rax
  vmulss xmm4, xmm4, xmm5
  vmovss xmm5, dword ptr [rdx + r9*4 + 32]
  mov eax, 1107820544
  movq xmm6, rax
  vmulss xmm5, xmm5, xmm6
  vaddss xmm4, xmm4, xmm5
  vmovss xmm5, dword ptr [rdx + r8*4 + 32]
  mov eax, 1108869120
  movq xmm6, rax
  vmulss xmm5, xmm5, xmm6
  vaddss xmm4, xmm4, xmm5
  vmovss xmm5, dword ptr [rdx + rbx*4 + 32]
  mov eax, 1099431936
  movq xmm6, rax
  vmulss xmm5, xmm5, xmm6
  vaddss xmm4, xmm4, xmm5
  vmovss xmm5, dword ptr [rdx + r9*4 + 16]
  vmovss xmm6, dword ptr [rdx + r8*4 + 16]
  vmovss xmm7, dword ptr [rdx + rbx*4 + 16]
  vmovss xmm8, dword ptr [rdx + r9*4 + 48]
  vmovss xmm9, dword ptr [rdx + r8*4 + 48]
  vmovss xmm10, dword ptr [rdx + rbx*4 + 48]
  vmovss xmm11, dword ptr [rdx + rsi*4 + 16]
  vmovss xmm12, dword ptr [rdx + r9*4]
  vaddss xmm11, xmm11, xmm12
  vmovss xmm12, dword ptr [rdx + r8*4]
  mov eax, 1077936128
  mov qword ptr [rsp], rax
  mov rax, qword ptr [rsp]
  movq xmm15, rax
  vmulss xmm12, xmm12, xmm15
  vaddss xmm11, xmm11, xmm12
  mov eax, 1103101952
  movq xmm12, rax
  vmulss xmm12, xmm5, xmm12
  vaddss xmm11, xmm11, xmm12
  mov eax, 1107820544
  movq xmm12, rax
  vmulss xmm12, xmm6, xmm12
  vaddss xmm11, xmm11, xmm12
  vaddss xmm12, xmm7, xmm8
  mov eax, 1091567616
  mov qword ptr [rsp + 8], rax
  mov rax, qword ptr [rsp + 8]
  movq xmm15, rax
  vmulss xmm12, xmm12, xmm15
  vaddss xmm11, xmm11, xmm12
  mov eax, 1099431936
  movq xmm12, rax
  vmulss xmm12, xmm9, xmm12
  vaddss xmm11, xmm11, xmm12
  mov eax, 1073741824
  movq xmm12, rax
  vmulss xmm12, xmm10, xmm12
  vaddss xmm11, xmm11, xmm12
  vaddss xmm11, xmm11, xmm4
  vmulss xmm11, xmm11, xmm2
  vmovss xmm12, dword ptr [rdx + rsi*4 + 48]
  vmovss xmm14, dword ptr [rdx + r9*4 + 64]
  movq rax, xmm14
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 16]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  vmovss xmm14, dword ptr [rdx + r8*4 + 64]
  movq rax, xmm14
  mov qword ptr [rsp + 24], rax
  mov eax, 1077936128
  mov qword ptr [rsp + 32], rax
  mov rax, qword ptr [rsp + 24]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 32]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 40], rax
  mov rax, qword ptr [rsp + 40]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  mov eax, 1103101952
  mov qword ptr [rsp + 48], rax
  mov rax, qword ptr [rsp + 48]
  movq xmm15, rax
  vmulss xmm8, xmm8, xmm15
  vaddss xmm8, xmm12, xmm8
  mov eax, 1107820544
  movq xmm12, rax
  vmulss xmm9, xmm9, xmm12
  vaddss xmm8, xmm8, xmm9
  vaddss xmm5, xmm10, xmm5
  mov eax, 1091567616
  movq xmm9, rax
  vmulss xmm5, xmm5, xmm9
  vaddss xmm5, xmm8, xmm5
  mov eax, 1099431936
  movq xmm8, rax
  vmulss xmm6, xmm6, xmm8
  vaddss xmm5, xmm5, xmm6
  mov eax, 1073741824
  movq xmm6, rax
  vmulss xmm6, xmm7, xmm6
  vaddss xmm5, xmm5, xmm6
  vaddss xmm4, xmm5, xmm4
  vmulss xmm4, xmm4, xmm2
  vmovss xmm5, dword ptr [rdi + rcx*4]
  vsubss xmm6, xmm11, xmm5
  vmulss xmm6, xmm6, xmm3
  vaddss xmm5, xmm5, xmm6
  vmovss dword ptr [rdi + rcx*4], xmm5
  vmovss xmm5, dword ptr [rdi + rcx*4 + 16]
  vsubss xmm4, xmm4, xmm5
  vmulss xmm3, xmm4, xmm3
  vaddss xmm3, xmm5, xmm3
  vmovss dword ptr [rdi + rcx*4 + 16], xmm3
  add rsi, 1
  add r9, 1
  add r8, 1
  add rbx, 1
  add rcx, 1
  mov r13, r12
  and r13, 3
  cmp r13, 3
  jne .L_mw_bloom_expand_tap13_row_f32_base_bb22
  add rcx, 4
.L_mw_bloom_expand_tap13_row_f32_base_bb22:
  add r12, 1
  jmp .L_mw_bloom_expand_tap13_row_f32_base_bb16
.L_mw_bloom_expand_tap13_row_f32_base_bb23:
  add rsp, 80
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_expand_tap13_row_f32_base_bb12:
  add rsp, 80
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_expand_tap13_row_f32_base_bb5:
  add rsp, 80
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_expand_tap13_row_f32_base_bb3:
  add rsp, 80
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_expand_tap13_row_f32_base, .-mw_bloom_expand_tap13_row_f32_base

.section .note.GNU-stack,"",@progbits
