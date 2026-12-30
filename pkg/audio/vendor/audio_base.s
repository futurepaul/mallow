.intel_syntax noprefix
.text

.globl mw_audio_mix_scaled_f32_base
.type mw_audio_mix_scaled_f32_base, @function
mw_audio_mix_scaled_f32_base:
  mov r8, rsi
  cmp rcx, r8
  jae .L_mw_audio_mix_scaled_f32_base_bb2
  mov r8, rcx
.L_mw_audio_mix_scaled_f32_base_bb2:
  test r8, r8
  je .L_mw_audio_mix_scaled_f32_base_bb5
  cmp r8, rsi
  ja .L_mw_audio_mix_scaled_f32_base_bb5
  cmp r8, rcx
  ja .L_mw_audio_mix_scaled_f32_base_bb5
  xor r9d, r9d
  cmp r8, 4
  jb .L_mw_audio_mix_scaled_f32_base_bb12
  mov rcx, r8
  sub rcx, 4
  cmp r9, rcx
  ja .L_mw_audio_mix_scaled_f32_base_bb12
.L_mw_audio_mix_scaled_f32_base_bb9:
  vmovss xmm1, dword ptr [rdi + r9*4]
  vmovss xmm2, dword ptr [rdx + r9*4]
  vmulss xmm2, xmm2, xmm0
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4], xmm1
  vmovss xmm1, dword ptr [rdi + r9*4 + 4]
  vmovss xmm2, dword ptr [rdx + r9*4 + 4]
  vmulss xmm2, xmm2, xmm0
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4 + 4], xmm1
  vmovss xmm1, dword ptr [rdi + r9*4 + 8]
  vmovss xmm2, dword ptr [rdx + r9*4 + 8]
  vmulss xmm2, xmm2, xmm0
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4 + 8], xmm1
  vmovss xmm1, dword ptr [rdi + r9*4 + 12]
  vmovss xmm2, dword ptr [rdx + r9*4 + 12]
  vmulss xmm2, xmm2, xmm0
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4 + 12], xmm1
  add r9, 4
  cmp r9, rcx
  jbe .L_mw_audio_mix_scaled_f32_base_bb9
.L_mw_audio_mix_scaled_f32_base_bb12:
  cmp r9, r8
  jae .L_mw_audio_mix_scaled_f32_base_bb14
.L_mw_audio_mix_scaled_f32_base_bb13:
  vmovss xmm1, dword ptr [rdi + r9*4]
  vmovss xmm2, dword ptr [rdx + r9*4]
  vmulss xmm2, xmm2, xmm0
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4], xmm1
  add r9, 1
  cmp r9, r8
  jb .L_mw_audio_mix_scaled_f32_base_bb13
.L_mw_audio_mix_scaled_f32_base_bb14:
  ret
.L_mw_audio_mix_scaled_f32_base_bb5:
  ret
.size mw_audio_mix_scaled_f32_base, .-mw_audio_mix_scaled_f32_base

.globl mw_audio_mix_ducked_f32_base
.type mw_audio_mix_ducked_f32_base, @function
mw_audio_mix_ducked_f32_base:
  push rbx
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_audio_mix_ducked_f32_base_bb2
  mov rbx, rcx
.L_mw_audio_mix_ducked_f32_base_bb2:
  cmp r9, rbx
  jae .L_mw_audio_mix_ducked_f32_base_bb4
  mov rbx, r9
.L_mw_audio_mix_ducked_f32_base_bb4:
  test rbx, rbx
  je .L_mw_audio_mix_ducked_f32_base_bb8
  cmp rbx, rsi
  ja .L_mw_audio_mix_ducked_f32_base_bb8
  cmp rbx, rcx
  ja .L_mw_audio_mix_ducked_f32_base_bb8
  cmp rbx, r9
  ja .L_mw_audio_mix_ducked_f32_base_bb8
  xor r9d, r9d
  cmp rbx, 4
  jb .L_mw_audio_mix_ducked_f32_base_bb15
  mov rcx, rbx
  sub rcx, 4
  cmp r9, rcx
  ja .L_mw_audio_mix_ducked_f32_base_bb15
.L_mw_audio_mix_ducked_f32_base_bb12:
  vmovss xmm1, dword ptr [rdi + r9*4]
  vmovss xmm2, dword ptr [rdx + r9*4]
  vmovss xmm3, dword ptr [r8 + r9*4]
  vmulss xmm3, xmm3, xmm0
  vmulss xmm2, xmm2, xmm3
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4], xmm1
  vmovss xmm1, dword ptr [rdi + r9*4 + 4]
  vmovss xmm2, dword ptr [rdx + r9*4 + 4]
  vmovss xmm3, dword ptr [r8 + r9*4 + 4]
  vmulss xmm3, xmm3, xmm0
  vmulss xmm2, xmm2, xmm3
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4 + 4], xmm1
  vmovss xmm1, dword ptr [rdi + r9*4 + 8]
  vmovss xmm2, dword ptr [rdx + r9*4 + 8]
  vmovss xmm3, dword ptr [r8 + r9*4 + 8]
  vmulss xmm3, xmm3, xmm0
  vmulss xmm2, xmm2, xmm3
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4 + 8], xmm1
  vmovss xmm1, dword ptr [rdi + r9*4 + 12]
  vmovss xmm2, dword ptr [rdx + r9*4 + 12]
  vmovss xmm3, dword ptr [r8 + r9*4 + 12]
  vmulss xmm3, xmm3, xmm0
  vmulss xmm2, xmm2, xmm3
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4 + 12], xmm1
  add r9, 4
  cmp r9, rcx
  jbe .L_mw_audio_mix_ducked_f32_base_bb12
.L_mw_audio_mix_ducked_f32_base_bb15:
  cmp r9, rbx
  jae .L_mw_audio_mix_ducked_f32_base_bb17
.L_mw_audio_mix_ducked_f32_base_bb16:
  vmovss xmm1, dword ptr [rdi + r9*4]
  vmovss xmm2, dword ptr [rdx + r9*4]
  vmovss xmm3, dword ptr [r8 + r9*4]
  vmulss xmm3, xmm3, xmm0
  vmulss xmm2, xmm2, xmm3
  vaddss xmm1, xmm1, xmm2
  vmovss dword ptr [rdi + r9*4], xmm1
  add r9, 1
  cmp r9, rbx
  jb .L_mw_audio_mix_ducked_f32_base_bb16
.L_mw_audio_mix_ducked_f32_base_bb17:
  pop rbx
  ret
.L_mw_audio_mix_ducked_f32_base_bb8:
  pop rbx
  ret
.size mw_audio_mix_ducked_f32_base, .-mw_audio_mix_ducked_f32_base

.globl mw_audio_clip_u32_base
.type mw_audio_clip_u32_base, @function
mw_audio_clip_u32_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  mov r8d, r8d
  mov r9d, r9d
  mov r13, rsi
  cmp rcx, r13
  jae .L_mw_audio_clip_u32_base_bb2
  mov r13, rcx
.L_mw_audio_clip_u32_base_bb2:
  test r13, r13
  je .L_mw_audio_clip_u32_base_bb5
  cmp r13, rsi
  ja .L_mw_audio_clip_u32_base_bb5
  cmp r13, rcx
  ja .L_mw_audio_clip_u32_base_bb5
  mov rcx, r8
  and ecx, 2147483647
  xor eax, eax
  mov r14d, eax
  cmp rcx, 2139095040
  jbe .L_mw_audio_clip_u32_base_bb8
  mov eax, 1
  mov r14d, eax
.L_mw_audio_clip_u32_base_bb8:
  mov rcx, r8
  mov r10, 2147483648
  xor ecx, r10d
  mov r15, rcx
  mov rcx, r8
  mov r10, 2147483648
  and ecx, r10d
  test rcx, rcx
  je .L_mw_audio_clip_u32_base_bb10
  mov rax, 4294967295
  mov ecx, eax
  sub ecx, r8d
  mov r15, rcx
.L_mw_audio_clip_u32_base_bb10:
  mov r10, 2147483648
  cmp r8, r10
  jne .L_mw_audio_clip_u32_base_bb12
  mov rax, 2147483648
  mov r15d, eax
.L_mw_audio_clip_u32_base_bb12:
  mov rcx, r9
  and ecx, 2147483647
  xor eax, eax
  mov ebp, eax
  cmp rcx, 2139095040
  jbe .L_mw_audio_clip_u32_base_bb14
  mov eax, 1
  mov ebp, eax
.L_mw_audio_clip_u32_base_bb14:
  mov rcx, r9
  mov r10, 2147483648
  xor ecx, r10d
  mov rsi, r9
  mov r10, 2147483648
  and esi, r10d
  test rsi, rsi
  jne .L_mw_audio_clip_u32_base_bb15
  mov qword ptr [rsp], rcx
  jmp .L_mw_audio_clip_u32_base_bb16
.L_mw_audio_clip_u32_base_bb15:
  mov rax, 4294967295
  mov ecx, eax
  sub ecx, r9d
  mov qword ptr [rsp], rcx
.L_mw_audio_clip_u32_base_bb16:
  mov r10, 2147483648
  cmp r9, r10
  jne .L_mw_audio_clip_u32_base_bb18
  mov rax, 2147483648
  mov eax, eax
  mov qword ptr [rsp], rax
.L_mw_audio_clip_u32_base_bb18:
  xor esi, esi
.L_mw_audio_clip_u32_base_bb19:
  cmp rsi, r13
  jae .L_mw_audio_clip_u32_base_bb21
  mov ecx, dword ptr [rdx + rsi*4]
  mov rbx, rcx
  and ebx, 2147483647
  cmp rbx, 2139095040
  ja .L_mw_audio_clip_u32_base_pc83
  test r14, r14
  je .L_mw_audio_clip_u32_base_bb22
.L_mw_audio_clip_u32_base_pc83:
  mov rcx, r8
  jmp .L_mw_audio_clip_u32_base_bb29
.L_mw_audio_clip_u32_base_bb22:
  mov rbx, rcx
  mov r10, 2147483648
  xor ebx, r10d
  mov r12, rcx
  mov r10, 2147483648
  and r12d, r10d
  test r12, r12
  je .L_mw_audio_clip_u32_base_bb24
  mov rax, 4294967295
  mov ebx, eax
  sub ebx, ecx
.L_mw_audio_clip_u32_base_bb24:
  mov r10, 2147483648
  cmp rcx, r10
  jne .L_mw_audio_clip_u32_base_bb26
  mov rax, 2147483648
  mov ebx, eax
.L_mw_audio_clip_u32_base_bb26:
  cmp rbx, r15
  ja .L_mw_audio_clip_u32_base_bb29
  mov rcx, r8
  jmp .L_mw_audio_clip_u32_base_bb29
.L_mw_audio_clip_u32_base_bb29:
  mov rbx, rcx
  and ebx, 2147483647
  cmp rbx, 2139095040
  ja .L_mw_audio_clip_u32_base_pc111
  test rbp, rbp
  je .L_mw_audio_clip_u32_base_bb30
.L_mw_audio_clip_u32_base_pc111:
  mov rcx, r9
  jmp .L_mw_audio_clip_u32_base_bb37
.L_mw_audio_clip_u32_base_bb30:
  mov rbx, rcx
  mov r10, 2147483648
  xor ebx, r10d
  mov r12, rcx
  mov r10, 2147483648
  and r12d, r10d
  test r12, r12
  je .L_mw_audio_clip_u32_base_bb32
  mov rax, 4294967295
  mov ebx, eax
  sub ebx, ecx
.L_mw_audio_clip_u32_base_bb32:
  mov r10, 2147483648
  cmp rcx, r10
  jne .L_mw_audio_clip_u32_base_bb34
  mov rax, 2147483648
  mov ebx, eax
.L_mw_audio_clip_u32_base_bb34:
  mov r10, qword ptr [rsp]
  cmp rbx, r10
  jb .L_mw_audio_clip_u32_base_bb37
  mov rcx, r9
  jmp .L_mw_audio_clip_u32_base_bb37
.L_mw_audio_clip_u32_base_bb37:
  mov dword ptr [rdi + rsi*4], ecx
  add rsi, 1
  jmp .L_mw_audio_clip_u32_base_bb19
.L_mw_audio_clip_u32_base_bb21:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_clip_u32_base_bb5:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_audio_clip_u32_base, .-mw_audio_clip_u32_base

.globl mw_audio_rms_sum_sq_f32_base
.type mw_audio_rms_sum_sq_f32_base, @function
mw_audio_rms_sum_sq_f32_base:
  test rsi, rsi
  je .L_mw_audio_rms_sum_sq_f32_base_bb1
  xor eax, eax
  vmovd xmm0, eax
  xor eax, eax
  vmovd xmm1, eax
  xor eax, eax
  vmovd xmm2, eax
  xor eax, eax
  vmovd xmm3, eax
  xor r9d, r9d
  cmp rsi, 4
  jb .L_mw_audio_rms_sum_sq_f32_base_bb8
  mov r8, rsi
  sub r8, 4
  cmp r9, r8
  ja .L_mw_audio_rms_sum_sq_f32_base_bb8
.L_mw_audio_rms_sum_sq_f32_base_bb5:
  vmovss xmm4, dword ptr [rdi + r9*4]
  vmovss xmm5, dword ptr [rdi + r9*4 + 4]
  vmovss xmm6, dword ptr [rdi + r9*4 + 8]
  vmovss xmm7, dword ptr [rdi + r9*4 + 12]
  vmulss xmm4, xmm4, xmm4
  vaddss xmm0, xmm0, xmm4
  vmulss xmm4, xmm5, xmm5
  vaddss xmm1, xmm1, xmm4
  vmulss xmm4, xmm6, xmm6
  vaddss xmm2, xmm2, xmm4
  vmulss xmm4, xmm7, xmm7
  vaddss xmm3, xmm3, xmm4
  add r9, 4
  cmp r9, r8
  jbe .L_mw_audio_rms_sum_sq_f32_base_bb5
.L_mw_audio_rms_sum_sq_f32_base_bb8:
  cmp r9, rsi
  jae .L_mw_audio_rms_sum_sq_f32_base_bb10
.L_mw_audio_rms_sum_sq_f32_base_bb9:
  vmovss xmm4, dword ptr [rdi + r9*4]
  vmulss xmm4, xmm4, xmm4
  vaddss xmm0, xmm0, xmm4
  add r9, 1
  cmp r9, rsi
  jb .L_mw_audio_rms_sum_sq_f32_base_bb9
.L_mw_audio_rms_sum_sq_f32_base_bb10:
  vaddss xmm0, xmm0, xmm1
  vaddss xmm1, xmm2, xmm3
  vaddss xmm0, xmm0, xmm1
  ret
.L_mw_audio_rms_sum_sq_f32_base_bb1:
  xor eax, eax
  vmovd xmm0, eax
  ret
.size mw_audio_rms_sum_sq_f32_base, .-mw_audio_rms_sum_sq_f32_base

.globl mw_audio_fir_convolve_f32_base
.type mw_audio_fir_convolve_f32_base, @function
mw_audio_fir_convolve_f32_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  test rsi, rsi
  je .L_mw_audio_fir_convolve_f32_base_bb2
  test r9, r9
  je .L_mw_audio_fir_convolve_f32_base_bb2
  cmp rcx, rsi
  jb .L_mw_audio_fir_convolve_f32_base_bb4
  mov rbx, rcx
  sub rbx, rsi
  mov r12, r9
  sub r12, 1
  cmp rbx, r12
  jb .L_mw_audio_fir_convolve_f32_base_bb6
  xor r15d, r15d
.L_mw_audio_fir_convolve_f32_base_bb8:
  cmp r15, rsi
  jae .L_mw_audio_fir_convolve_f32_base_bb10
  xor eax, eax
  vmovd xmm0, eax
  xor eax, eax
  vmovd xmm1, eax
  xor ebx, ebx
  mov r12, r15
  cmp r9, 4
  jb .L_mw_audio_fir_convolve_f32_base_bb17
  cmp rcx, 4
  jb .L_mw_audio_fir_convolve_f32_base_bb17
  mov r13, r9
  sub r13, 4
  mov r14, rcx
  sub r14, 4
.L_mw_audio_fir_convolve_f32_base_bb13:
  cmp rbx, r13
  ja .L_mw_audio_fir_convolve_f32_base_bb17
  cmp r12, r14
  ja .L_mw_audio_fir_convolve_f32_base_bb17
  vmovss xmm2, dword ptr [rdx + r12*4]
  vmovss xmm3, dword ptr [r8 + rbx*4]
  vmulss xmm2, xmm2, xmm3
  vaddss xmm0, xmm0, xmm2
  vmovss xmm2, dword ptr [rdx + r12*4 + 4]
  vmovss xmm3, dword ptr [r8 + rbx*4 + 4]
  vmulss xmm2, xmm2, xmm3
  vaddss xmm1, xmm1, xmm2
  vmovss xmm2, dword ptr [rdx + r12*4 + 8]
  vmovss xmm3, dword ptr [r8 + rbx*4 + 8]
  vmulss xmm2, xmm2, xmm3
  vaddss xmm0, xmm0, xmm2
  vmovss xmm2, dword ptr [rdx + r12*4 + 12]
  vmovss xmm3, dword ptr [r8 + rbx*4 + 12]
  vmulss xmm2, xmm2, xmm3
  vaddss xmm1, xmm1, xmm2
  add rbx, 4
  add r12, 4
  jmp .L_mw_audio_fir_convolve_f32_base_bb13
.L_mw_audio_fir_convolve_f32_base_bb17:
  cmp rbx, r9
  jae .L_mw_audio_fir_convolve_f32_base_bb19
  cmp r12, rcx
  jae .L_mw_audio_fir_convolve_f32_base_bb19
  vmovss xmm2, dword ptr [rdx + r12*4]
  vmovss xmm3, dword ptr [r8 + rbx*4]
  vmulss xmm2, xmm2, xmm3
  vaddss xmm0, xmm0, xmm2
  add rbx, 1
  add r12, 1
  jmp .L_mw_audio_fir_convolve_f32_base_bb17
.L_mw_audio_fir_convolve_f32_base_bb19:
  vaddss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + r15*4], xmm0
  add r15, 1
  jmp .L_mw_audio_fir_convolve_f32_base_bb8
.L_mw_audio_fir_convolve_f32_base_bb10:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_fir_convolve_f32_base_bb6:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_fir_convolve_f32_base_bb4:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_fir_convolve_f32_base_bb2:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_audio_fir_convolve_f32_base, .-mw_audio_fir_convolve_f32_base

.section .note.GNU-stack,"",@progbits
