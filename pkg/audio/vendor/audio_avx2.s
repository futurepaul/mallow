.intel_syntax noprefix
.text

.globl mw_audio_mix_scaled_f32_avx2
.type mw_audio_mix_scaled_f32_avx2, @function
mw_audio_mix_scaled_f32_avx2:
  mov r8, rsi
  cmp rcx, r8
  jae .L_mw_audio_mix_scaled_f32_avx2_bb2
  mov r8, rcx
.L_mw_audio_mix_scaled_f32_avx2_bb2:
  test r8, r8
  je .L_mw_audio_mix_scaled_f32_avx2_bb5
  cmp r8, rsi
  ja .L_mw_audio_mix_scaled_f32_avx2_bb5
  cmp r8, rcx
  ja .L_mw_audio_mix_scaled_f32_avx2_bb5
  xor r9d, r9d
  vbroadcastss ymm1, xmm0
  cmp r8, 32
  jb .L_mw_audio_mix_scaled_f32_avx2_bb11
  mov rcx, r8
  sub rcx, 32
  cmp r9, rcx
  ja .L_mw_audio_mix_scaled_f32_avx2_bb11
.L_mw_audio_mix_scaled_f32_avx2_bb9:
  vmovups ymm2, ymmword ptr [rdi + r9*4]
  vmovups ymm3, ymmword ptr [rdi + r9*4 + 32]
  vmovups ymm4, ymmword ptr [rdi + r9*4 + 64]
  vmovups ymm5, ymmword ptr [rdi + r9*4 + 96]
  vfmadd231ps ymm2, ymm1, ymmword ptr [rdx + r9*4]
  vfmadd231ps ymm3, ymm1, ymmword ptr [rdx + r9*4 + 32]
  vfmadd231ps ymm4, ymm1, ymmword ptr [rdx + r9*4 + 64]
  vfmadd231ps ymm5, ymm1, ymmword ptr [rdx + r9*4 + 96]
  vmovups ymmword ptr [rdi + r9*4], ymm2
  vmovups ymmword ptr [rdi + r9*4 + 32], ymm3
  vmovups ymmword ptr [rdi + r9*4 + 64], ymm4
  vmovups ymmword ptr [rdi + r9*4 + 96], ymm5
  add r9, 32
  cmp r9, rcx
  jbe .L_mw_audio_mix_scaled_f32_avx2_bb9
.L_mw_audio_mix_scaled_f32_avx2_bb11:
  cmp r8, 8
  jb .L_mw_audio_mix_scaled_f32_avx2_bb16
  mov rcx, r8
  sub rcx, 8
  cmp r9, rcx
  ja .L_mw_audio_mix_scaled_f32_avx2_bb16
.L_mw_audio_mix_scaled_f32_avx2_bb14:
  vmovups ymm2, ymmword ptr [rdi + r9*4]
  vfmadd231ps ymm2, ymm1, ymmword ptr [rdx + r9*4]
  vmovups ymmword ptr [rdi + r9*4], ymm2
  add r9, 8
  cmp r9, rcx
  jbe .L_mw_audio_mix_scaled_f32_avx2_bb14
.L_mw_audio_mix_scaled_f32_avx2_bb16:
  cmp r8, 4
  jb .L_mw_audio_mix_scaled_f32_avx2_bb20
  mov rcx, r8
  sub rcx, 4
  cmp r9, rcx
  ja .L_mw_audio_mix_scaled_f32_avx2_bb20
  vmovups xmm2, xmmword ptr [rdi + r9*4]
  vfmadd231ps xmm2, xmm1, xmmword ptr [rdx + r9*4]
  vmovups xmmword ptr [rdi + r9*4], xmm2
  add r9, 4
.L_mw_audio_mix_scaled_f32_avx2_bb20:
  vzeroupper
  cmp r9, r8
  jae .L_mw_audio_mix_scaled_f32_avx2_bb23
.L_mw_audio_mix_scaled_f32_avx2_bb22:
  vmovss xmm6, dword ptr [rdi + r9*4]
  vmovss xmm7, dword ptr [rdx + r9*4]
  vmulss xmm7, xmm7, xmm0
  vaddss xmm6, xmm6, xmm7
  vmovss dword ptr [rdi + r9*4], xmm6
  add r9, 1
  cmp r9, r8
  jb .L_mw_audio_mix_scaled_f32_avx2_bb22
.L_mw_audio_mix_scaled_f32_avx2_bb23:
  ret
.L_mw_audio_mix_scaled_f32_avx2_bb5:
  ret
.size mw_audio_mix_scaled_f32_avx2, .-mw_audio_mix_scaled_f32_avx2

.globl mw_audio_mix_ducked_f32_avx2
.type mw_audio_mix_ducked_f32_avx2, @function
mw_audio_mix_ducked_f32_avx2:
  push rbx
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_audio_mix_ducked_f32_avx2_bb2
  mov rbx, rcx
.L_mw_audio_mix_ducked_f32_avx2_bb2:
  cmp r9, rbx
  jae .L_mw_audio_mix_ducked_f32_avx2_bb4
  mov rbx, r9
.L_mw_audio_mix_ducked_f32_avx2_bb4:
  test rbx, rbx
  je .L_mw_audio_mix_ducked_f32_avx2_bb8
  cmp rbx, rsi
  ja .L_mw_audio_mix_ducked_f32_avx2_bb8
  cmp rbx, rcx
  ja .L_mw_audio_mix_ducked_f32_avx2_bb8
  cmp rbx, r9
  ja .L_mw_audio_mix_ducked_f32_avx2_bb8
  xor r9d, r9d
  vbroadcastss ymm1, xmm0
  cmp rbx, 32
  jb .L_mw_audio_mix_ducked_f32_avx2_bb14
  mov rcx, rbx
  sub rcx, 32
  cmp r9, rcx
  ja .L_mw_audio_mix_ducked_f32_avx2_bb14
.L_mw_audio_mix_ducked_f32_avx2_bb12:
  vmulps ymm2, ymm1, ymmword ptr [r8 + r9*4]
  vmulps ymm3, ymm1, ymmword ptr [r8 + r9*4 + 32]
  vmulps ymm4, ymm1, ymmword ptr [r8 + r9*4 + 64]
  vmulps ymm5, ymm1, ymmword ptr [r8 + r9*4 + 96]
  vmovups ymm6, ymmword ptr [rdi + r9*4]
  vmovups ymm7, ymmword ptr [rdi + r9*4 + 32]
  vmovups ymm8, ymmword ptr [rdi + r9*4 + 64]
  vmovups ymm9, ymmword ptr [rdi + r9*4 + 96]
  vfmadd231ps ymm6, ymm2, ymmword ptr [rdx + r9*4]
  vfmadd231ps ymm7, ymm3, ymmword ptr [rdx + r9*4 + 32]
  vfmadd231ps ymm8, ymm4, ymmword ptr [rdx + r9*4 + 64]
  vfmadd231ps ymm9, ymm5, ymmword ptr [rdx + r9*4 + 96]
  vmovups ymmword ptr [rdi + r9*4], ymm6
  vmovups ymmword ptr [rdi + r9*4 + 32], ymm7
  vmovups ymmword ptr [rdi + r9*4 + 64], ymm8
  vmovups ymmword ptr [rdi + r9*4 + 96], ymm9
  add r9, 32
  cmp r9, rcx
  jbe .L_mw_audio_mix_ducked_f32_avx2_bb12
.L_mw_audio_mix_ducked_f32_avx2_bb14:
  cmp rbx, 8
  jb .L_mw_audio_mix_ducked_f32_avx2_bb19
  mov rcx, rbx
  sub rcx, 8
  cmp r9, rcx
  ja .L_mw_audio_mix_ducked_f32_avx2_bb19
.L_mw_audio_mix_ducked_f32_avx2_bb17:
  vmulps ymm2, ymm1, ymmword ptr [r8 + r9*4]
  vmovups ymm6, ymmword ptr [rdi + r9*4]
  vfmadd231ps ymm6, ymm2, ymmword ptr [rdx + r9*4]
  vmovups ymmword ptr [rdi + r9*4], ymm6
  add r9, 8
  cmp r9, rcx
  jbe .L_mw_audio_mix_ducked_f32_avx2_bb17
.L_mw_audio_mix_ducked_f32_avx2_bb19:
  cmp rbx, 4
  jb .L_mw_audio_mix_ducked_f32_avx2_bb23
  mov rcx, rbx
  sub rcx, 4
  cmp r9, rcx
  ja .L_mw_audio_mix_ducked_f32_avx2_bb23
  vmulps xmm2, xmm1, xmmword ptr [r8 + r9*4]
  vmovups xmm6, xmmword ptr [rdi + r9*4]
  vfmadd231ps xmm6, xmm2, xmmword ptr [rdx + r9*4]
  vmovups xmmword ptr [rdi + r9*4], xmm6
  add r9, 4
.L_mw_audio_mix_ducked_f32_avx2_bb23:
  vzeroupper
  cmp r9, rbx
  jae .L_mw_audio_mix_ducked_f32_avx2_bb26
.L_mw_audio_mix_ducked_f32_avx2_bb25:
  vmovss xmm10, dword ptr [rdi + r9*4]
  vmovss xmm11, dword ptr [rdx + r9*4]
  vmovss xmm12, dword ptr [r8 + r9*4]
  vmulss xmm12, xmm12, xmm0
  vmulss xmm11, xmm11, xmm12
  vaddss xmm10, xmm10, xmm11
  vmovss dword ptr [rdi + r9*4], xmm10
  add r9, 1
  cmp r9, rbx
  jb .L_mw_audio_mix_ducked_f32_avx2_bb25
.L_mw_audio_mix_ducked_f32_avx2_bb26:
  pop rbx
  ret
.L_mw_audio_mix_ducked_f32_avx2_bb8:
  pop rbx
  ret
.size mw_audio_mix_ducked_f32_avx2, .-mw_audio_mix_ducked_f32_avx2

.globl mw_audio_clip_f32_avx2
.type mw_audio_clip_f32_avx2, @function
mw_audio_clip_f32_avx2:
  mov r8, rsi
  cmp rcx, r8
  jae .L_mw_audio_clip_f32_avx2_bb2
  mov r8, rcx
.L_mw_audio_clip_f32_avx2_bb2:
  test r8, r8
  je .L_mw_audio_clip_f32_avx2_bb5
  cmp r8, rsi
  ja .L_mw_audio_clip_f32_avx2_bb5
  cmp r8, rcx
  ja .L_mw_audio_clip_f32_avx2_bb5
  xor r9d, r9d
  vbroadcastss ymm2, xmm0
  vbroadcastss ymm3, xmm1
  cmp r8, 32
  jb .L_mw_audio_clip_f32_avx2_bb11
  mov rcx, r8
  sub rcx, 32
  cmp r9, rcx
  ja .L_mw_audio_clip_f32_avx2_bb11
.L_mw_audio_clip_f32_avx2_bb9:
  vmovups ymm4, ymmword ptr [rdx + r9*4]
  vmovups ymm5, ymmword ptr [rdx + r9*4 + 32]
  vmovups ymm6, ymmword ptr [rdx + r9*4 + 64]
  vmovups ymm7, ymmword ptr [rdx + r9*4 + 96]
  vmaxps ymm4, ymm4, ymm2
  vmaxps ymm5, ymm5, ymm2
  vmaxps ymm6, ymm6, ymm2
  vmaxps ymm7, ymm7, ymm2
  vminps ymm4, ymm4, ymm3
  vminps ymm5, ymm5, ymm3
  vminps ymm6, ymm6, ymm3
  vminps ymm7, ymm7, ymm3
  vmovups ymmword ptr [rdi + r9*4], ymm4
  vmovups ymmword ptr [rdi + r9*4 + 32], ymm5
  vmovups ymmword ptr [rdi + r9*4 + 64], ymm6
  vmovups ymmword ptr [rdi + r9*4 + 96], ymm7
  add r9, 32
  cmp r9, rcx
  jbe .L_mw_audio_clip_f32_avx2_bb9
.L_mw_audio_clip_f32_avx2_bb11:
  cmp r8, 8
  jb .L_mw_audio_clip_f32_avx2_bb16
  mov rcx, r8
  sub rcx, 8
  cmp r9, rcx
  ja .L_mw_audio_clip_f32_avx2_bb16
.L_mw_audio_clip_f32_avx2_bb14:
  vmovups ymm4, ymmword ptr [rdx + r9*4]
  vmaxps ymm4, ymm4, ymm2
  vminps ymm4, ymm4, ymm3
  vmovups ymmword ptr [rdi + r9*4], ymm4
  add r9, 8
  cmp r9, rcx
  jbe .L_mw_audio_clip_f32_avx2_bb14
.L_mw_audio_clip_f32_avx2_bb16:
  cmp r8, 4
  jb .L_mw_audio_clip_f32_avx2_bb21
  mov rcx, r8
  sub rcx, 4
  cmp r9, rcx
  ja .L_mw_audio_clip_f32_avx2_bb21
  vmovups xmm4, xmmword ptr [rdx + r9*4]
  vmaxps xmm4, xmm4, xmm2
  vminps xmm4, xmm4, xmm3
  vmovups xmmword ptr [rdi + r9*4], xmm4
  add r9, 4
.L_mw_audio_clip_f32_avx2_bb21:
  cmp r9, r8
  jae .L_mw_audio_clip_f32_avx2_bb23
.L_mw_audio_clip_f32_avx2_bb22:
  vmovss xmm4, dword ptr [rdx + r9*4]
  vmaxss xmm4, xmm4, xmm2
  vminss xmm4, xmm4, xmm3
  vmovss dword ptr [rdi + r9*4], xmm4
  add r9, 1
  cmp r9, r8
  jb .L_mw_audio_clip_f32_avx2_bb22
.L_mw_audio_clip_f32_avx2_bb23:
  vzeroupper
  ret
.L_mw_audio_clip_f32_avx2_bb5:
  ret
.size mw_audio_clip_f32_avx2, .-mw_audio_clip_f32_avx2

.globl mw_audio_rms_sum_sq_f32_avx2
.type mw_audio_rms_sum_sq_f32_avx2, @function
mw_audio_rms_sum_sq_f32_avx2:
  test rsi, rsi
  je .L_mw_audio_rms_sum_sq_f32_avx2_bb1
  xor r9d, r9d
  xor eax, eax
  movq xmm8, rax
  vpxor ymm0, ymm0, ymm0
  vpxor ymm1, ymm1, ymm1
  vpxor ymm2, ymm2, ymm2
  vpxor ymm3, ymm3, ymm3
  cmp rsi, 32
  jb .L_mw_audio_rms_sum_sq_f32_avx2_bb7
  mov r8, rsi
  sub r8, 32
  cmp r9, r8
  ja .L_mw_audio_rms_sum_sq_f32_avx2_bb7
.L_mw_audio_rms_sum_sq_f32_avx2_bb5:
  vmovups ymm4, ymmword ptr [rdi + r9*4]
  vmovups ymm5, ymmword ptr [rdi + r9*4 + 32]
  vmovups ymm6, ymmword ptr [rdi + r9*4 + 64]
  vmovups ymm7, ymmword ptr [rdi + r9*4 + 96]
  vfmadd231ps ymm0, ymm4, ymm4
  vfmadd231ps ymm1, ymm5, ymm5
  vfmadd231ps ymm2, ymm6, ymm6
  vfmadd231ps ymm3, ymm7, ymm7
  add r9, 32
  cmp r9, r8
  jbe .L_mw_audio_rms_sum_sq_f32_avx2_bb5
.L_mw_audio_rms_sum_sq_f32_avx2_bb7:
  cmp rsi, 8
  jb .L_mw_audio_rms_sum_sq_f32_avx2_bb12
  mov r8, rsi
  sub r8, 8
  cmp r9, r8
  ja .L_mw_audio_rms_sum_sq_f32_avx2_bb12
.L_mw_audio_rms_sum_sq_f32_avx2_bb10:
  vmovups ymm4, ymmword ptr [rdi + r9*4]
  vfmadd231ps ymm0, ymm4, ymm4
  add r9, 8
  cmp r9, r8
  jbe .L_mw_audio_rms_sum_sq_f32_avx2_bb10
.L_mw_audio_rms_sum_sq_f32_avx2_bb12:
  vaddps ymm0, ymm0, ymm1
  vaddps ymm2, ymm2, ymm3
  vaddps ymm0, ymm0, ymm2
  vextracti128 xmm4, ymm0, 1
  vaddps xmm0, xmm0, xmm4
  cmp rsi, 4
  jb .L_mw_audio_rms_sum_sq_f32_avx2_bb16
  mov r8, rsi
  sub r8, 4
  cmp r9, r8
  ja .L_mw_audio_rms_sum_sq_f32_avx2_bb16
  vmovups xmm4, xmmword ptr [rdi + r9*4]
  vfmadd231ps xmm0, xmm4, xmm4
  add r9, 4
.L_mw_audio_rms_sum_sq_f32_avx2_bb16:
  vpshufd xmm4, xmm0, 238
  vaddps xmm0, xmm0, xmm4
  vpshufd xmm4, xmm0, 85
  vaddss xmm0, xmm0, xmm4
  vmovd eax, xmm0
  movq xmm8, rax
  vzeroupper
  cmp r9, rsi
  jae .L_mw_audio_rms_sum_sq_f32_avx2_bb19
.L_mw_audio_rms_sum_sq_f32_avx2_bb18:
  vmovss xmm9, dword ptr [rdi + r9*4]
  vmulss xmm9, xmm9, xmm9
  vaddss xmm8, xmm8, xmm9
  add r9, 1
  cmp r9, rsi
  jb .L_mw_audio_rms_sum_sq_f32_avx2_bb18
.L_mw_audio_rms_sum_sq_f32_avx2_bb19:
  vmovsd xmm0, xmm0, xmm8
  ret
.L_mw_audio_rms_sum_sq_f32_avx2_bb1:
  xor eax, eax
  movq xmm8, rax
  vmovsd xmm0, xmm0, xmm8
  ret
.size mw_audio_rms_sum_sq_f32_avx2, .-mw_audio_rms_sum_sq_f32_avx2

.globl mw_audio_fir_convolve_f32_avx2
.type mw_audio_fir_convolve_f32_avx2, @function
mw_audio_fir_convolve_f32_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  test rsi, rsi
  je .L_mw_audio_fir_convolve_f32_avx2_bb2
  test r9, r9
  je .L_mw_audio_fir_convolve_f32_avx2_bb2
  cmp rcx, rsi
  jb .L_mw_audio_fir_convolve_f32_avx2_bb4
  mov rbx, rcx
  sub rbx, rsi
  mov r12, r9
  sub r12, 1
  cmp rbx, r12
  jb .L_mw_audio_fir_convolve_f32_avx2_bb6
  xor r14d, r14d
  cmp rsi, 32
  jb .L_mw_audio_fir_convolve_f32_avx2_bb23
  cmp rcx, 32
  jb .L_mw_audio_fir_convolve_f32_avx2_bb23
  mov rax, rsi
  sub rax, 32
  mov qword ptr [rsp], rax
  mov r15, rcx
  sub r15, 32
  mov rbp, r14
.L_mw_audio_fir_convolve_f32_avx2_bb10:
  mov r10, qword ptr [rsp]
  cmp rbp, r10
  ja .L_mw_audio_fir_convolve_f32_avx2_bb12
  vpxor ymm0, ymm0, ymm0
  vpxor ymm1, ymm1, ymm1
  vpxor ymm2, ymm2, ymm2
  vpxor ymm3, ymm3, ymm3
  xor r12d, r12d
  mov rbx, rbp
  cmp r9, 4
  jb .L_mw_audio_fir_convolve_f32_avx2_bb19
  cmp rcx, 35
  jb .L_mw_audio_fir_convolve_f32_avx2_bb19
  mov r13, r9
  sub r13, 4
  mov r14, rcx
  sub r14, 35
.L_mw_audio_fir_convolve_f32_avx2_bb15:
  cmp r12, r13
  ja .L_mw_audio_fir_convolve_f32_avx2_bb19
  cmp rbx, r14
  ja .L_mw_audio_fir_convolve_f32_avx2_bb19
  vbroadcastss ymm4, dword ptr [r8 + r12*4]
  vbroadcastss ymm5, dword ptr [r8 + r12*4 + 4]
  vbroadcastss ymm6, dword ptr [r8 + r12*4 + 8]
  vbroadcastss ymm7, dword ptr [r8 + r12*4 + 12]
  vfmadd231ps ymm0, ymm4, ymmword ptr [rdx + rbx*4]
  vfmadd231ps ymm1, ymm4, ymmword ptr [rdx + rbx*4 + 32]
  vfmadd231ps ymm2, ymm4, ymmword ptr [rdx + rbx*4 + 64]
  vfmadd231ps ymm3, ymm4, ymmword ptr [rdx + rbx*4 + 96]
  vfmadd231ps ymm0, ymm5, ymmword ptr [rdx + rbx*4 + 4]
  vfmadd231ps ymm1, ymm5, ymmword ptr [rdx + rbx*4 + 36]
  vfmadd231ps ymm2, ymm5, ymmword ptr [rdx + rbx*4 + 68]
  vfmadd231ps ymm3, ymm5, ymmword ptr [rdx + rbx*4 + 100]
  vfmadd231ps ymm0, ymm6, ymmword ptr [rdx + rbx*4 + 8]
  vfmadd231ps ymm1, ymm6, ymmword ptr [rdx + rbx*4 + 40]
  vfmadd231ps ymm2, ymm6, ymmword ptr [rdx + rbx*4 + 72]
  vfmadd231ps ymm3, ymm6, ymmword ptr [rdx + rbx*4 + 104]
  vfmadd231ps ymm0, ymm7, ymmword ptr [rdx + rbx*4 + 12]
  vfmadd231ps ymm1, ymm7, ymmword ptr [rdx + rbx*4 + 44]
  vfmadd231ps ymm2, ymm7, ymmword ptr [rdx + rbx*4 + 76]
  vfmadd231ps ymm3, ymm7, ymmword ptr [rdx + rbx*4 + 108]
  add r12, 4
  add rbx, 4
  jmp .L_mw_audio_fir_convolve_f32_avx2_bb15
.L_mw_audio_fir_convolve_f32_avx2_bb19:
  cmp r12, r9
  jae .L_mw_audio_fir_convolve_f32_avx2_bb21
  cmp rbx, r15
  ja .L_mw_audio_fir_convolve_f32_avx2_bb21
  vbroadcastss ymm4, dword ptr [r8 + r12*4]
  vfmadd231ps ymm0, ymm4, ymmword ptr [rdx + rbx*4]
  vfmadd231ps ymm1, ymm4, ymmword ptr [rdx + rbx*4 + 32]
  vfmadd231ps ymm2, ymm4, ymmword ptr [rdx + rbx*4 + 64]
  vfmadd231ps ymm3, ymm4, ymmword ptr [rdx + rbx*4 + 96]
  add r12, 1
  add rbx, 1
  jmp .L_mw_audio_fir_convolve_f32_avx2_bb19
.L_mw_audio_fir_convolve_f32_avx2_bb21:
  vmovups ymmword ptr [rdi + rbp*4], ymm0
  vmovups ymmword ptr [rdi + rbp*4 + 32], ymm1
  vmovups ymmword ptr [rdi + rbp*4 + 64], ymm2
  vmovups ymmword ptr [rdi + rbp*4 + 96], ymm3
  add rbp, 32
  jmp .L_mw_audio_fir_convolve_f32_avx2_bb10
.L_mw_audio_fir_convolve_f32_avx2_bb12:
  mov r14, rbp
.L_mw_audio_fir_convolve_f32_avx2_bb23:
  cmp rsi, 8
  jb .L_mw_audio_fir_convolve_f32_avx2_bb33
  cmp rcx, 8
  jb .L_mw_audio_fir_convolve_f32_avx2_bb33
  mov r15, rsi
  sub r15, 8
  mov r13, rcx
  sub r13, 8
.L_mw_audio_fir_convolve_f32_avx2_bb26:
  cmp r14, r15
  ja .L_mw_audio_fir_convolve_f32_avx2_bb33
  vpxor ymm0, ymm0, ymm0
  xor ebx, ebx
  mov r12, r14
.L_mw_audio_fir_convolve_f32_avx2_bb29:
  cmp rbx, r9
  jae .L_mw_audio_fir_convolve_f32_avx2_bb31
  cmp r12, r13
  ja .L_mw_audio_fir_convolve_f32_avx2_bb31
  vbroadcastss ymm4, dword ptr [r8 + rbx*4]
  vfmadd231ps ymm0, ymm4, ymmword ptr [rdx + r12*4]
  add rbx, 1
  add r12, 1
  jmp .L_mw_audio_fir_convolve_f32_avx2_bb29
.L_mw_audio_fir_convolve_f32_avx2_bb31:
  vmovups ymmword ptr [rdi + r14*4], ymm0
  add r14, 8
  jmp .L_mw_audio_fir_convolve_f32_avx2_bb26
.L_mw_audio_fir_convolve_f32_avx2_bb33:
  cmp rsi, 4
  jb .L_mw_audio_fir_convolve_f32_avx2_bb43
  cmp rcx, 4
  jb .L_mw_audio_fir_convolve_f32_avx2_bb43
  mov r15, rsi
  sub r15, 4
  mov r13, rcx
  sub r13, 4
.L_mw_audio_fir_convolve_f32_avx2_bb36:
  cmp r14, r15
  ja .L_mw_audio_fir_convolve_f32_avx2_bb43
  vpxor xmm0, xmm0, xmm0
  xor ebx, ebx
  mov r12, r14
.L_mw_audio_fir_convolve_f32_avx2_bb39:
  cmp rbx, r9
  jae .L_mw_audio_fir_convolve_f32_avx2_bb41
  cmp r12, r13
  ja .L_mw_audio_fir_convolve_f32_avx2_bb41
  vbroadcastss xmm4, dword ptr [r8 + rbx*4]
  vfmadd231ps xmm0, xmm4, xmmword ptr [rdx + r12*4]
  add rbx, 1
  add r12, 1
  jmp .L_mw_audio_fir_convolve_f32_avx2_bb39
.L_mw_audio_fir_convolve_f32_avx2_bb41:
  vmovups xmmword ptr [rdi + r14*4], xmm0
  add r14, 4
  jmp .L_mw_audio_fir_convolve_f32_avx2_bb36
.L_mw_audio_fir_convolve_f32_avx2_bb43:
  vzeroupper
  mov r13, r14
.L_mw_audio_fir_convolve_f32_avx2_bb44:
  cmp r13, rsi
  jae .L_mw_audio_fir_convolve_f32_avx2_bb46
  xor eax, eax
  movq xmm8, rax
  xor ebx, ebx
  mov r12, r13
.L_mw_audio_fir_convolve_f32_avx2_bb47:
  cmp rbx, r9
  jae .L_mw_audio_fir_convolve_f32_avx2_bb49
  cmp r12, rcx
  jae .L_mw_audio_fir_convolve_f32_avx2_bb49
  vmovss xmm9, dword ptr [rdx + r12*4]
  vmovss xmm10, dword ptr [r8 + rbx*4]
  vmulss xmm9, xmm9, xmm10
  vaddss xmm8, xmm8, xmm9
  add rbx, 1
  add r12, 1
  jmp .L_mw_audio_fir_convolve_f32_avx2_bb47
.L_mw_audio_fir_convolve_f32_avx2_bb49:
  vmovss dword ptr [rdi + r13*4], xmm8
  add r13, 1
  jmp .L_mw_audio_fir_convolve_f32_avx2_bb44
.L_mw_audio_fir_convolve_f32_avx2_bb46:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_fir_convolve_f32_avx2_bb6:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_fir_convolve_f32_avx2_bb4:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_fir_convolve_f32_avx2_bb2:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_audio_fir_convolve_f32_avx2, .-mw_audio_fir_convolve_f32_avx2

.section .note.GNU-stack,"",@progbits
