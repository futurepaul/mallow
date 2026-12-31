.intel_syntax noprefix
.text

.globl mw_audio_mix_scaled_f32_avx512
.type mw_audio_mix_scaled_f32_avx512, @function
mw_audio_mix_scaled_f32_avx512:
  push rbx
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_audio_mix_scaled_f32_avx512_bb2
  mov rbx, rcx
.L_mw_audio_mix_scaled_f32_avx512_bb2:
  test rbx, rbx
  je .L_mw_audio_mix_scaled_f32_avx512_bb5
  cmp rbx, rsi
  ja .L_mw_audio_mix_scaled_f32_avx512_bb5
  cmp rbx, rcx
  ja .L_mw_audio_mix_scaled_f32_avx512_bb5
  xor r9d, r9d
  vbroadcastss zmm1, xmm0
  cmp rbx, 64
  jb .L_mw_audio_mix_scaled_f32_avx512_bb11
  mov r8, rbx
  sub r8, 64
  cmp r9, r8
  ja .L_mw_audio_mix_scaled_f32_avx512_bb11
.L_mw_audio_mix_scaled_f32_avx512_bb9:
  vmovups zmm2, zmmword ptr [rdi + r9*4]
  vmovups zmm3, zmmword ptr [rdi + r9*4 + 64]
  vmovups zmm4, zmmword ptr [rdi + r9*4 + 128]
  vmovups zmm5, zmmword ptr [rdi + r9*4 + 192]
  vfmadd231ps zmm2, zmm1, zmmword ptr [rdx + r9*4]
  vfmadd231ps zmm3, zmm1, zmmword ptr [rdx + r9*4 + 64]
  vfmadd231ps zmm4, zmm1, zmmword ptr [rdx + r9*4 + 128]
  vfmadd231ps zmm5, zmm1, zmmword ptr [rdx + r9*4 + 192]
  vmovups zmmword ptr [rdi + r9*4], zmm2
  vmovups zmmword ptr [rdi + r9*4 + 64], zmm3
  vmovups zmmword ptr [rdi + r9*4 + 128], zmm4
  vmovups zmmword ptr [rdi + r9*4 + 192], zmm5
  add r9, 64
  cmp r9, r8
  jbe .L_mw_audio_mix_scaled_f32_avx512_bb9
.L_mw_audio_mix_scaled_f32_avx512_bb11:
  cmp rbx, 16
  jb .L_mw_audio_mix_scaled_f32_avx512_bb16
  mov r8, rbx
  sub r8, 16
  cmp r9, r8
  ja .L_mw_audio_mix_scaled_f32_avx512_bb16
.L_mw_audio_mix_scaled_f32_avx512_bb14:
  vmovups zmm2, zmmword ptr [rdi + r9*4]
  vfmadd231ps zmm2, zmm1, zmmword ptr [rdx + r9*4]
  vmovups zmmword ptr [rdi + r9*4], zmm2
  add r9, 16
  cmp r9, r8
  jbe .L_mw_audio_mix_scaled_f32_avx512_bb14
.L_mw_audio_mix_scaled_f32_avx512_bb16:
  cmp r9, rbx
  jae .L_mw_audio_mix_scaled_f32_avx512_bb20
  sub rbx, r9
  cmp rbx, 16
  jae .L_mw_audio_mix_scaled_f32_avx512_bb20
  mov r11, -1
  bzhi r11, r11, rbx
  kmovw k1, r11d
  vmovups zmm2{k1}{z}, zmmword ptr [rdi + r9*4]
  vmovups zmm6{k1}{z}, zmmword ptr [rdx + r9*4]
  vfmadd231ps zmm2, zmm1, zmm6
  vmovups zmmword ptr [rdi + r9*4]{k1}, zmm2
.L_mw_audio_mix_scaled_f32_avx512_bb20:
  vzeroupper
  pop rbx
  ret
.L_mw_audio_mix_scaled_f32_avx512_bb5:
  pop rbx
  ret
.size mw_audio_mix_scaled_f32_avx512, .-mw_audio_mix_scaled_f32_avx512

.globl mw_audio_mix_ducked_f32_avx512
.type mw_audio_mix_ducked_f32_avx512, @function
mw_audio_mix_ducked_f32_avx512:
  push rbx
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_audio_mix_ducked_f32_avx512_bb2
  mov rbx, rcx
.L_mw_audio_mix_ducked_f32_avx512_bb2:
  cmp r9, rbx
  jae .L_mw_audio_mix_ducked_f32_avx512_bb4
  mov rbx, r9
.L_mw_audio_mix_ducked_f32_avx512_bb4:
  test rbx, rbx
  je .L_mw_audio_mix_ducked_f32_avx512_bb8
  cmp rbx, rsi
  ja .L_mw_audio_mix_ducked_f32_avx512_bb8
  cmp rbx, rcx
  ja .L_mw_audio_mix_ducked_f32_avx512_bb8
  cmp rbx, r9
  ja .L_mw_audio_mix_ducked_f32_avx512_bb8
  xor r9d, r9d
  vbroadcastss zmm1, xmm0
  cmp rbx, 64
  jb .L_mw_audio_mix_ducked_f32_avx512_bb14
  mov rcx, rbx
  sub rcx, 64
  cmp r9, rcx
  ja .L_mw_audio_mix_ducked_f32_avx512_bb14
.L_mw_audio_mix_ducked_f32_avx512_bb12:
  vmulps zmm2, zmm1, zmmword ptr [r8 + r9*4]
  vmulps zmm3, zmm1, zmmword ptr [r8 + r9*4 + 64]
  vmulps zmm4, zmm1, zmmword ptr [r8 + r9*4 + 128]
  vmulps zmm5, zmm1, zmmword ptr [r8 + r9*4 + 192]
  vmovups zmm6, zmmword ptr [rdi + r9*4]
  vmovups zmm7, zmmword ptr [rdi + r9*4 + 64]
  vmovups zmm8, zmmword ptr [rdi + r9*4 + 128]
  vmovups zmm9, zmmword ptr [rdi + r9*4 + 192]
  vfmadd231ps zmm6, zmm2, zmmword ptr [rdx + r9*4]
  vfmadd231ps zmm7, zmm3, zmmword ptr [rdx + r9*4 + 64]
  vfmadd231ps zmm8, zmm4, zmmword ptr [rdx + r9*4 + 128]
  vfmadd231ps zmm9, zmm5, zmmword ptr [rdx + r9*4 + 192]
  vmovups zmmword ptr [rdi + r9*4], zmm6
  vmovups zmmword ptr [rdi + r9*4 + 64], zmm7
  vmovups zmmword ptr [rdi + r9*4 + 128], zmm8
  vmovups zmmword ptr [rdi + r9*4 + 192], zmm9
  add r9, 64
  cmp r9, rcx
  jbe .L_mw_audio_mix_ducked_f32_avx512_bb12
.L_mw_audio_mix_ducked_f32_avx512_bb14:
  cmp rbx, 16
  jb .L_mw_audio_mix_ducked_f32_avx512_bb19
  mov rcx, rbx
  sub rcx, 16
  cmp r9, rcx
  ja .L_mw_audio_mix_ducked_f32_avx512_bb19
.L_mw_audio_mix_ducked_f32_avx512_bb17:
  vmulps zmm2, zmm1, zmmword ptr [r8 + r9*4]
  vmovups zmm6, zmmword ptr [rdi + r9*4]
  vfmadd231ps zmm6, zmm2, zmmword ptr [rdx + r9*4]
  vmovups zmmword ptr [rdi + r9*4], zmm6
  add r9, 16
  cmp r9, rcx
  jbe .L_mw_audio_mix_ducked_f32_avx512_bb17
.L_mw_audio_mix_ducked_f32_avx512_bb19:
  cmp r9, rbx
  jae .L_mw_audio_mix_ducked_f32_avx512_bb23
  sub rbx, r9
  cmp rbx, 16
  jae .L_mw_audio_mix_ducked_f32_avx512_bb23
  mov r11, -1
  bzhi r11, r11, rbx
  kmovw k1, r11d
  vmovups zmm2{k1}{z}, zmmword ptr [r8 + r9*4]
  vmulps zmm2, zmm2, zmm1
  vmovups zmm6{k1}{z}, zmmword ptr [rdi + r9*4]
  vmovups zmm10{k1}{z}, zmmword ptr [rdx + r9*4]
  vfmadd231ps zmm6, zmm2, zmm10
  vmovups zmmword ptr [rdi + r9*4]{k1}, zmm6
.L_mw_audio_mix_ducked_f32_avx512_bb23:
  vzeroupper
  pop rbx
  ret
.L_mw_audio_mix_ducked_f32_avx512_bb8:
  pop rbx
  ret
.size mw_audio_mix_ducked_f32_avx512, .-mw_audio_mix_ducked_f32_avx512

.globl mw_audio_clip_f32_avx512
.type mw_audio_clip_f32_avx512, @function
mw_audio_clip_f32_avx512:
  push rbx
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_audio_clip_f32_avx512_bb2
  mov rbx, rcx
.L_mw_audio_clip_f32_avx512_bb2:
  test rbx, rbx
  je .L_mw_audio_clip_f32_avx512_bb5
  cmp rbx, rsi
  ja .L_mw_audio_clip_f32_avx512_bb5
  cmp rbx, rcx
  ja .L_mw_audio_clip_f32_avx512_bb5
  xor r9d, r9d
  vbroadcastss zmm2, xmm0
  vbroadcastss zmm3, xmm1
  cmp rbx, 64
  jb .L_mw_audio_clip_f32_avx512_bb11
  mov r8, rbx
  sub r8, 64
  cmp r9, r8
  ja .L_mw_audio_clip_f32_avx512_bb11
.L_mw_audio_clip_f32_avx512_bb9:
  vmovups zmm4, zmmword ptr [rdx + r9*4]
  vmovups zmm5, zmmword ptr [rdx + r9*4 + 64]
  vmovups zmm6, zmmword ptr [rdx + r9*4 + 128]
  vmovups zmm7, zmmword ptr [rdx + r9*4 + 192]
  vmaxps zmm4, zmm4, zmm2
  vmaxps zmm5, zmm5, zmm2
  vmaxps zmm6, zmm6, zmm2
  vmaxps zmm7, zmm7, zmm2
  vminps zmm4, zmm4, zmm3
  vminps zmm5, zmm5, zmm3
  vminps zmm6, zmm6, zmm3
  vminps zmm7, zmm7, zmm3
  vmovups zmmword ptr [rdi + r9*4], zmm4
  vmovups zmmword ptr [rdi + r9*4 + 64], zmm5
  vmovups zmmword ptr [rdi + r9*4 + 128], zmm6
  vmovups zmmword ptr [rdi + r9*4 + 192], zmm7
  add r9, 64
  cmp r9, r8
  jbe .L_mw_audio_clip_f32_avx512_bb9
.L_mw_audio_clip_f32_avx512_bb11:
  cmp rbx, 16
  jb .L_mw_audio_clip_f32_avx512_bb16
  mov r8, rbx
  sub r8, 16
  cmp r9, r8
  ja .L_mw_audio_clip_f32_avx512_bb16
.L_mw_audio_clip_f32_avx512_bb14:
  vmovups zmm4, zmmword ptr [rdx + r9*4]
  vmaxps zmm4, zmm4, zmm2
  vminps zmm4, zmm4, zmm3
  vmovups zmmword ptr [rdi + r9*4], zmm4
  add r9, 16
  cmp r9, r8
  jbe .L_mw_audio_clip_f32_avx512_bb14
.L_mw_audio_clip_f32_avx512_bb16:
  cmp r9, rbx
  jae .L_mw_audio_clip_f32_avx512_bb20
  sub rbx, r9
  cmp rbx, 16
  jae .L_mw_audio_clip_f32_avx512_bb20
  mov r11, -1
  bzhi r11, r11, rbx
  kmovw k1, r11d
  vmovups zmm4{k1}{z}, zmmword ptr [rdx + r9*4]
  vmaxps zmm4, zmm4, zmm2
  vminps zmm4, zmm4, zmm3
  vmovups zmmword ptr [rdi + r9*4]{k1}, zmm4
.L_mw_audio_clip_f32_avx512_bb20:
  vzeroupper
  pop rbx
  ret
.L_mw_audio_clip_f32_avx512_bb5:
  pop rbx
  ret
.size mw_audio_clip_f32_avx512, .-mw_audio_clip_f32_avx512

.globl mw_audio_rms_sum_sq_f32_avx512
.type mw_audio_rms_sum_sq_f32_avx512, @function
mw_audio_rms_sum_sq_f32_avx512:
  test rsi, rsi
  je .L_mw_audio_rms_sum_sq_f32_avx512_bb1
  xor r9d, r9d
  xor eax, eax
  movq xmm8, rax
  vpxord zmm0, zmm0, zmm0
  vpxord zmm2, zmm2, zmm2
  vpxord zmm3, zmm3, zmm3
  vpxord zmm4, zmm4, zmm4
  cmp rsi, 64
  jb .L_mw_audio_rms_sum_sq_f32_avx512_bb7
  mov r8, rsi
  sub r8, 64
  cmp r9, r8
  ja .L_mw_audio_rms_sum_sq_f32_avx512_bb7
.L_mw_audio_rms_sum_sq_f32_avx512_bb5:
  vmovups zmm1, zmmword ptr [rdi + r9*4]
  vmovups zmm5, zmmword ptr [rdi + r9*4 + 64]
  vmovups zmm6, zmmword ptr [rdi + r9*4 + 128]
  vmovups zmm7, zmmword ptr [rdi + r9*4 + 192]
  vfmadd231ps zmm0, zmm1, zmm1
  vfmadd231ps zmm2, zmm5, zmm5
  vfmadd231ps zmm3, zmm6, zmm6
  vfmadd231ps zmm4, zmm7, zmm7
  add r9, 64
  cmp r9, r8
  jbe .L_mw_audio_rms_sum_sq_f32_avx512_bb5
.L_mw_audio_rms_sum_sq_f32_avx512_bb7:
  cmp rsi, 16
  jb .L_mw_audio_rms_sum_sq_f32_avx512_bb12
  mov r8, rsi
  sub r8, 16
  cmp r9, r8
  ja .L_mw_audio_rms_sum_sq_f32_avx512_bb12
.L_mw_audio_rms_sum_sq_f32_avx512_bb10:
  vmovups zmm1, zmmword ptr [rdi + r9*4]
  vfmadd231ps zmm0, zmm1, zmm1
  add r9, 16
  cmp r9, r8
  jbe .L_mw_audio_rms_sum_sq_f32_avx512_bb10
.L_mw_audio_rms_sum_sq_f32_avx512_bb12:
  cmp r9, rsi
  jae .L_mw_audio_rms_sum_sq_f32_avx512_bb16
  mov r8, rsi
  sub r8, r9
  cmp r8, 16
  jae .L_mw_audio_rms_sum_sq_f32_avx512_bb16
  mov r11, -1
  bzhi r11, r11, r8
  kmovw k1, r11d
  vmovups zmm1{k1}{z}, zmmword ptr [rdi + r9*4]
  vfmadd231ps zmm0, zmm1, zmm1
.L_mw_audio_rms_sum_sq_f32_avx512_bb16:
  vaddps zmm0, zmm0, zmm2
  vaddps zmm3, zmm3, zmm4
  vaddps zmm0, zmm0, zmm3
  vextracti64x4 ymm1, zmm0, 1
  vaddps ymm0, ymm0, ymm1
  vextracti128 xmm1, ymm0, 1
  vaddps xmm0, xmm0, xmm1
  vpshufd xmm1, xmm0, 238
  vaddps xmm0, xmm0, xmm1
  vpshufd xmm1, xmm0, 85
  vaddss xmm0, xmm0, xmm1
  vmovd eax, xmm0
  movq xmm8, rax
  vzeroupper
  vmovsd xmm0, xmm0, xmm8
  ret
.L_mw_audio_rms_sum_sq_f32_avx512_bb1:
  xor eax, eax
  movq xmm8, rax
  vmovsd xmm0, xmm0, xmm8
  ret
.size mw_audio_rms_sum_sq_f32_avx512, .-mw_audio_rms_sum_sq_f32_avx512

.globl mw_audio_fir_convolve_f32_avx512
.type mw_audio_fir_convolve_f32_avx512, @function
mw_audio_fir_convolve_f32_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  test rsi, rsi
  je .L_mw_audio_fir_convolve_f32_avx512_bb2
  test r9, r9
  je .L_mw_audio_fir_convolve_f32_avx512_bb2
  cmp rcx, rsi
  jb .L_mw_audio_fir_convolve_f32_avx512_bb4
  mov rbx, rcx
  sub rbx, rsi
  mov r12, r9
  sub r12, 1
  cmp rbx, r12
  jb .L_mw_audio_fir_convolve_f32_avx512_bb6
  xor r14d, r14d
  cmp rsi, 64
  jb .L_mw_audio_fir_convolve_f32_avx512_bb23
  cmp rcx, 64
  jb .L_mw_audio_fir_convolve_f32_avx512_bb23
  mov rax, rsi
  sub rax, 64
  mov qword ptr [rsp], rax
  mov r15, rcx
  sub r15, 64
  mov rbp, r14
.L_mw_audio_fir_convolve_f32_avx512_bb10:
  mov r10, qword ptr [rsp]
  cmp rbp, r10
  ja .L_mw_audio_fir_convolve_f32_avx512_bb12
  vpxord zmm0, zmm0, zmm0
  vpxord zmm1, zmm1, zmm1
  vpxord zmm2, zmm2, zmm2
  vpxord zmm3, zmm3, zmm3
  xor r12d, r12d
  mov rbx, rbp
  cmp r9, 4
  jb .L_mw_audio_fir_convolve_f32_avx512_bb19
  cmp rcx, 67
  jb .L_mw_audio_fir_convolve_f32_avx512_bb19
  mov r13, r9
  sub r13, 4
  mov r14, rcx
  sub r14, 67
.L_mw_audio_fir_convolve_f32_avx512_bb15:
  cmp r12, r13
  ja .L_mw_audio_fir_convolve_f32_avx512_bb19
  cmp rbx, r14
  ja .L_mw_audio_fir_convolve_f32_avx512_bb19
  vbroadcastss zmm4, dword ptr [r8 + r12*4]
  vbroadcastss zmm5, dword ptr [r8 + r12*4 + 4]
  vbroadcastss zmm6, dword ptr [r8 + r12*4 + 8]
  vbroadcastss zmm7, dword ptr [r8 + r12*4 + 12]
  vfmadd231ps zmm0, zmm4, zmmword ptr [rdx + rbx*4]
  vfmadd231ps zmm1, zmm4, zmmword ptr [rdx + rbx*4 + 64]
  vfmadd231ps zmm2, zmm4, zmmword ptr [rdx + rbx*4 + 128]
  vfmadd231ps zmm3, zmm4, zmmword ptr [rdx + rbx*4 + 192]
  vfmadd231ps zmm0, zmm5, zmmword ptr [rdx + rbx*4 + 4]
  vfmadd231ps zmm1, zmm5, zmmword ptr [rdx + rbx*4 + 68]
  vfmadd231ps zmm2, zmm5, zmmword ptr [rdx + rbx*4 + 132]
  vfmadd231ps zmm3, zmm5, zmmword ptr [rdx + rbx*4 + 196]
  vfmadd231ps zmm0, zmm6, zmmword ptr [rdx + rbx*4 + 8]
  vfmadd231ps zmm1, zmm6, zmmword ptr [rdx + rbx*4 + 72]
  vfmadd231ps zmm2, zmm6, zmmword ptr [rdx + rbx*4 + 136]
  vfmadd231ps zmm3, zmm6, zmmword ptr [rdx + rbx*4 + 200]
  vfmadd231ps zmm0, zmm7, zmmword ptr [rdx + rbx*4 + 12]
  vfmadd231ps zmm1, zmm7, zmmword ptr [rdx + rbx*4 + 76]
  vfmadd231ps zmm2, zmm7, zmmword ptr [rdx + rbx*4 + 140]
  vfmadd231ps zmm3, zmm7, zmmword ptr [rdx + rbx*4 + 204]
  add r12, 4
  add rbx, 4
  jmp .L_mw_audio_fir_convolve_f32_avx512_bb15
.L_mw_audio_fir_convolve_f32_avx512_bb19:
  cmp r12, r9
  jae .L_mw_audio_fir_convolve_f32_avx512_bb21
  cmp rbx, r15
  ja .L_mw_audio_fir_convolve_f32_avx512_bb21
  vbroadcastss zmm4, dword ptr [r8 + r12*4]
  vfmadd231ps zmm0, zmm4, zmmword ptr [rdx + rbx*4]
  vfmadd231ps zmm1, zmm4, zmmword ptr [rdx + rbx*4 + 64]
  vfmadd231ps zmm2, zmm4, zmmword ptr [rdx + rbx*4 + 128]
  vfmadd231ps zmm3, zmm4, zmmword ptr [rdx + rbx*4 + 192]
  add r12, 1
  add rbx, 1
  jmp .L_mw_audio_fir_convolve_f32_avx512_bb19
.L_mw_audio_fir_convolve_f32_avx512_bb21:
  vmovups zmmword ptr [rdi + rbp*4], zmm0
  vmovups zmmword ptr [rdi + rbp*4 + 64], zmm1
  vmovups zmmword ptr [rdi + rbp*4 + 128], zmm2
  vmovups zmmword ptr [rdi + rbp*4 + 192], zmm3
  add rbp, 64
  jmp .L_mw_audio_fir_convolve_f32_avx512_bb10
.L_mw_audio_fir_convolve_f32_avx512_bb12:
  mov r14, rbp
.L_mw_audio_fir_convolve_f32_avx512_bb23:
  cmp rsi, 16
  jae .L_mw_audio_fir_convolve_f32_avx512_bb24
  mov r15, r14
  jmp .L_mw_audio_fir_convolve_f32_avx512_bb33
.L_mw_audio_fir_convolve_f32_avx512_bb24:
  cmp rcx, 16
  jae .L_mw_audio_fir_convolve_f32_avx512_bb25
  mov r15, r14
  jmp .L_mw_audio_fir_convolve_f32_avx512_bb33
.L_mw_audio_fir_convolve_f32_avx512_bb25:
  mov r15, rsi
  sub r15, 16
  mov r13, rcx
  sub r13, 16
.L_mw_audio_fir_convolve_f32_avx512_bb26:
  cmp r14, r15
  ja .L_mw_audio_fir_convolve_f32_avx512_bb28
  vpxord zmm0, zmm0, zmm0
  xor ebx, ebx
  mov r12, r14
.L_mw_audio_fir_convolve_f32_avx512_bb29:
  cmp rbx, r9
  jae .L_mw_audio_fir_convolve_f32_avx512_bb31
  cmp r12, r13
  ja .L_mw_audio_fir_convolve_f32_avx512_bb31
  vbroadcastss zmm4, dword ptr [r8 + rbx*4]
  vfmadd231ps zmm0, zmm4, zmmword ptr [rdx + r12*4]
  add rbx, 1
  add r12, 1
  jmp .L_mw_audio_fir_convolve_f32_avx512_bb29
.L_mw_audio_fir_convolve_f32_avx512_bb31:
  vmovups zmmword ptr [rdi + r14*4], zmm0
  add r14, 16
  jmp .L_mw_audio_fir_convolve_f32_avx512_bb26
.L_mw_audio_fir_convolve_f32_avx512_bb28:
  mov r15, r14
.L_mw_audio_fir_convolve_f32_avx512_bb33:
  cmp r15, rsi
  jae .L_mw_audio_fir_convolve_f32_avx512_bb47
  mov r14, rsi
  sub r14, r15
  cmp r14, 16
  jae .L_mw_audio_fir_convolve_f32_avx512_bb47
  vpxord zmm0, zmm0, zmm0
  xor r12d, r12d
  mov rbx, r15
.L_mw_audio_fir_convolve_f32_avx512_bb36:
  cmp r12, r9
  jae .L_mw_audio_fir_convolve_f32_avx512_bb38
  cmp rbx, rcx
  ja .L_mw_audio_fir_convolve_f32_avx512_bb38
  mov r13, rcx
  sub r13, rbx
  cmp r14, r13
  ja .L_mw_audio_fir_convolve_f32_avx512_bb41
  cmp r14, 16
  jae .L_mw_audio_fir_convolve_f32_avx512_bb41
  mov r11, -1
  bzhi r11, r11, r14
  kmovw k1, r11d
  vbroadcastss zmm4, dword ptr [r8 + r12*4]
  vmovups zmm8{k1}{z}, zmmword ptr [rdx + rbx*4]
  vfmadd231ps zmm0, zmm4, zmm8
.L_mw_audio_fir_convolve_f32_avx512_bb41:
  add r12, 1
  add rbx, 1
  jmp .L_mw_audio_fir_convolve_f32_avx512_bb36
.L_mw_audio_fir_convolve_f32_avx512_bb38:
  cmp r15, rsi
  jae .L_mw_audio_fir_convolve_f32_avx512_bb47
  mov r9, rsi
  sub r9, r15
  cmp r9, 16
  jae .L_mw_audio_fir_convolve_f32_avx512_bb47
  mov r11, -1
  bzhi r11, r11, r9
  kmovw k2, r11d
  vmovups zmmword ptr [rdi + r15*4]{k2}, zmm0
.L_mw_audio_fir_convolve_f32_avx512_bb47:
  vzeroupper
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_fir_convolve_f32_avx512_bb6:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_fir_convolve_f32_avx512_bb4:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_audio_fir_convolve_f32_avx512_bb2:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_audio_fir_convolve_f32_avx512, .-mw_audio_fir_convolve_f32_avx512

.section .note.GNU-stack,"",@progbits
