.intel_syntax noprefix
.text

.type blur_h_tail, @function
blur_h_tail:
  push rbx
  push r12
  push r13
  push r14
  mov r14, qword ptr [rsp + 56]
  mov rax, qword ptr [rsp + 40]
  mov r10, qword ptr [rsp + 48]
  cmp rax, r10
  jae .L_blur_h_tail_bb1
  mov rax, qword ptr [rsp + 48]
  cmp rax, rsi
  ja .L_blur_h_tail_bb3
  mov rax, qword ptr [rsp + 48]
  cmp rax, rcx
  ja .L_blur_h_tail_bb5
  cmp r9, 1
  jb .L_blur_h_tail_bb7
  cmp r14, r9
  jae .L_blur_h_tail_bb9
  mov r12, qword ptr [rsp + 48]
  mov r10, qword ptr [rsp + 40]
  sub r12, r10
  cmp r12, 16
  jae .L_blur_h_tail_bb11
  mov r11, -1
  bzhi r11, r11, r12
  kmovw k1, r11d
  vbroadcastss zmm0, dword ptr [r8]
  mov r11, qword ptr [rsp + 40]
  vmovups zmm1{k1}{z}, zmmword ptr [rdx + r11*4]
  vmulps zmm1, zmm1, zmm0
  mov esi, 1
  mov r9, qword ptr [rsp + 40]
  mov rbx, qword ptr [rsp + 40]
.L_blur_h_tail_bb13:
  cmp rsi, r14
  ja .L_blur_h_tail_bb15
  sub r9, 4
  cmp r9, rcx
  ja .L_blur_h_tail_bb15
  mov r13, rcx
  sub r13, r9
  cmp r13, r12
  jb .L_blur_h_tail_bb15
  add rbx, 4
  cmp rbx, rcx
  ja .L_blur_h_tail_bb15
  mov r13, rcx
  sub r13, rbx
  cmp r13, r12
  jb .L_blur_h_tail_bb15
  vbroadcastss zmm2, dword ptr [r8 + rsi*4]
  vmovups zmm3{k1}{z}, zmmword ptr [rdx + r9*4]
  vmovups zmm4{k1}{z}, zmmword ptr [rdx + rbx*4]
  vaddps zmm3, zmm3, zmm4
  vmulps zmm3, zmm3, zmm2
  vaddps zmm1, zmm1, zmm3
  add rsi, 1
  jmp .L_blur_h_tail_bb13
.L_blur_h_tail_bb15:
  mov r11, qword ptr [rsp + 40]
  vmovups zmmword ptr [rdi + r11*4]{k1}, zmm1
  vzeroupper
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_bb11:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_bb9:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_bb7:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_bb5:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_bb3:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_bb1:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size blur_h_tail, .-blur_h_tail

.type blur_h_tail_fma, @function
blur_h_tail_fma:
  push rbx
  push r12
  push r13
  push r14
  mov r14, qword ptr [rsp + 56]
  mov rax, qword ptr [rsp + 40]
  mov r10, qword ptr [rsp + 48]
  cmp rax, r10
  jae .L_blur_h_tail_fma_bb1
  mov rax, qword ptr [rsp + 48]
  cmp rax, rsi
  ja .L_blur_h_tail_fma_bb3
  mov rax, qword ptr [rsp + 48]
  cmp rax, rcx
  ja .L_blur_h_tail_fma_bb5
  cmp r9, 1
  jb .L_blur_h_tail_fma_bb7
  cmp r14, r9
  jae .L_blur_h_tail_fma_bb9
  mov r12, qword ptr [rsp + 48]
  mov r10, qword ptr [rsp + 40]
  sub r12, r10
  cmp r12, 16
  jae .L_blur_h_tail_fma_bb11
  mov r11, -1
  bzhi r11, r11, r12
  kmovw k1, r11d
  vbroadcastss zmm0, dword ptr [r8]
  mov r11, qword ptr [rsp + 40]
  vmovups zmm1{k1}{z}, zmmword ptr [rdx + r11*4]
  vmulps zmm1, zmm1, zmm0
  mov esi, 1
  mov r9, qword ptr [rsp + 40]
  mov rbx, qword ptr [rsp + 40]
.L_blur_h_tail_fma_bb13:
  cmp rsi, r14
  ja .L_blur_h_tail_fma_bb15
  sub r9, 4
  cmp r9, rcx
  ja .L_blur_h_tail_fma_bb15
  mov r13, rcx
  sub r13, r9
  cmp r13, r12
  jb .L_blur_h_tail_fma_bb15
  add rbx, 4
  cmp rbx, rcx
  ja .L_blur_h_tail_fma_bb15
  mov r13, rcx
  sub r13, rbx
  cmp r13, r12
  jb .L_blur_h_tail_fma_bb15
  vbroadcastss zmm2, dword ptr [r8 + rsi*4]
  vmovups zmm3{k1}{z}, zmmword ptr [rdx + r9*4]
  vmovups zmm4{k1}{z}, zmmword ptr [rdx + rbx*4]
  vaddps zmm3, zmm3, zmm4
  vfmadd231ps zmm1, zmm3, zmm2
  add rsi, 1
  jmp .L_blur_h_tail_fma_bb13
.L_blur_h_tail_fma_bb15:
  mov r11, qword ptr [rsp + 40]
  vmovups zmmword ptr [rdi + r11*4]{k1}, zmm1
  vzeroupper
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_fma_bb11:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_fma_bb9:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_fma_bb7:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_fma_bb5:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_fma_bb3:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_h_tail_fma_bb1:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size blur_h_tail_fma, .-blur_h_tail_fma

.type blur_v_tail, @function
blur_v_tail:
  push rbx
  push r12
  push r13
  push r14
  push r15
  mov r14, qword ptr [rsp + 64]
  mov r15, qword ptr [rsp + 72]
  mov rax, qword ptr [rsp + 48]
  mov r10, qword ptr [rsp + 56]
  cmp rax, r10
  jae .L_blur_v_tail_bb1
  mov rax, qword ptr [rsp + 56]
  cmp rax, rsi
  ja .L_blur_v_tail_bb3
  mov rax, qword ptr [rsp + 56]
  cmp rax, rcx
  ja .L_blur_v_tail_bb5
  cmp r9, 1
  jb .L_blur_v_tail_bb7
  cmp r15, r9
  jae .L_blur_v_tail_bb9
  mov r13, qword ptr [rsp + 56]
  mov r10, qword ptr [rsp + 48]
  sub r13, r10
  cmp r13, 16
  jae .L_blur_v_tail_bb11
  mov r11, -1
  bzhi r11, r11, r13
  kmovw k1, r11d
  vbroadcastss zmm0, dword ptr [r8]
  mov r11, qword ptr [rsp + 48]
  vmovups zmm1{k1}{z}, zmmword ptr [rdx + r11*4]
  vmulps zmm1, zmm1, zmm0
  mov ebx, 1
  mov r9, qword ptr [rsp + 48]
  mov rsi, qword ptr [rsp + 48]
.L_blur_v_tail_bb13:
  cmp rbx, r15
  ja .L_blur_v_tail_bb15
  sub r9, r14
  cmp r9, rcx
  ja .L_blur_v_tail_bb15
  mov r12, rcx
  sub r12, r9
  cmp r12, r13
  jb .L_blur_v_tail_bb15
  add rsi, r14
  cmp rsi, rcx
  ja .L_blur_v_tail_bb15
  mov r12, rcx
  sub r12, rsi
  cmp r12, r13
  jb .L_blur_v_tail_bb15
  vbroadcastss zmm2, dword ptr [r8 + rbx*4]
  vmovups zmm3{k1}{z}, zmmword ptr [rdx + r9*4]
  vmovups zmm4{k1}{z}, zmmword ptr [rdx + rsi*4]
  vaddps zmm3, zmm3, zmm4
  vmulps zmm3, zmm3, zmm2
  vaddps zmm1, zmm1, zmm3
  add rbx, 1
  jmp .L_blur_v_tail_bb13
.L_blur_v_tail_bb15:
  mov r11, qword ptr [rsp + 48]
  vmovups zmmword ptr [rdi + r11*4]{k1}, zmm1
  vzeroupper
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_bb11:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_bb9:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_bb7:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_bb5:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_bb3:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_bb1:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size blur_v_tail, .-blur_v_tail

.type blur_v_tail_fma, @function
blur_v_tail_fma:
  push rbx
  push r12
  push r13
  push r14
  push r15
  mov r14, qword ptr [rsp + 64]
  mov r15, qword ptr [rsp + 72]
  mov rax, qword ptr [rsp + 48]
  mov r10, qword ptr [rsp + 56]
  cmp rax, r10
  jae .L_blur_v_tail_fma_bb1
  mov rax, qword ptr [rsp + 56]
  cmp rax, rsi
  ja .L_blur_v_tail_fma_bb3
  mov rax, qword ptr [rsp + 56]
  cmp rax, rcx
  ja .L_blur_v_tail_fma_bb5
  cmp r9, 1
  jb .L_blur_v_tail_fma_bb7
  cmp r15, r9
  jae .L_blur_v_tail_fma_bb9
  mov r13, qword ptr [rsp + 56]
  mov r10, qword ptr [rsp + 48]
  sub r13, r10
  cmp r13, 16
  jae .L_blur_v_tail_fma_bb11
  mov r11, -1
  bzhi r11, r11, r13
  kmovw k1, r11d
  vbroadcastss zmm0, dword ptr [r8]
  mov r11, qword ptr [rsp + 48]
  vmovups zmm1{k1}{z}, zmmword ptr [rdx + r11*4]
  vmulps zmm1, zmm1, zmm0
  mov ebx, 1
  mov r9, qword ptr [rsp + 48]
  mov rsi, qword ptr [rsp + 48]
.L_blur_v_tail_fma_bb13:
  cmp rbx, r15
  ja .L_blur_v_tail_fma_bb15
  sub r9, r14
  cmp r9, rcx
  ja .L_blur_v_tail_fma_bb15
  mov r12, rcx
  sub r12, r9
  cmp r12, r13
  jb .L_blur_v_tail_fma_bb15
  add rsi, r14
  cmp rsi, rcx
  ja .L_blur_v_tail_fma_bb15
  mov r12, rcx
  sub r12, rsi
  cmp r12, r13
  jb .L_blur_v_tail_fma_bb15
  vbroadcastss zmm2, dword ptr [r8 + rbx*4]
  vmovups zmm3{k1}{z}, zmmword ptr [rdx + r9*4]
  vmovups zmm4{k1}{z}, zmmword ptr [rdx + rsi*4]
  vaddps zmm3, zmm3, zmm4
  vfmadd231ps zmm1, zmm3, zmm2
  add rbx, 1
  jmp .L_blur_v_tail_fma_bb13
.L_blur_v_tail_fma_bb15:
  mov r11, qword ptr [rsp + 48]
  vmovups zmmword ptr [rdi + r11*4]{k1}, zmm1
  vzeroupper
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_fma_bb11:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_fma_bb9:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_fma_bb7:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_fma_bb5:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_fma_bb3:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_blur_v_tail_fma_bb1:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size blur_v_tail_fma, .-blur_v_tail_fma

.globl mw_blur_h_mid_rgba_f32_avx512
.type mw_blur_h_mid_rgba_f32_avx512, @function
mw_blur_h_mid_rgba_f32_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 40
  mov r15, qword ptr [rsp + 112]
  mov rax, qword ptr [rsp + 96]
  mov r10, qword ptr [rsp + 104]
  cmp rax, r10
  jae .L_mw_blur_h_mid_rgba_f32_avx512_bb1
  cmp r9, 1
  jb .L_mw_blur_h_mid_rgba_f32_avx512_bb3
  cmp r15, r9
  jae .L_mw_blur_h_mid_rgba_f32_avx512_bb5
  mov rax, qword ptr [rsp + 96]
  cmp rax, r15
  jb .L_mw_blur_h_mid_rgba_f32_avx512_bb7
  mov rax, qword ptr [rsp + 104]
  cmp rax, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb9
  cmp r15, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb11
  mov rax, qword ptr [rsp + 96]
  imul r14, rax, 4
  mov rax, qword ptr [rsp + 104]
  imul rax, rax, 4
  mov qword ptr [rsp + 32], rax
  imul rbx, r15, 4
  cmp r14, rbx
  jb .L_mw_blur_h_mid_rgba_f32_avx512_bb13
  mov rax, qword ptr [rsp + 32]
  cmp rax, rsi
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb15
  cmp rcx, rbx
  jb .L_mw_blur_h_mid_rgba_f32_avx512_bb17
  mov rax, rcx
  sub rax, rbx
  mov rbx, rax
  mov rax, qword ptr [rsp + 32]
  cmp rax, rbx
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb19
  vbroadcastss zmm0, dword ptr [r8]
  mov rax, qword ptr [rsp + 32]
  cmp rax, 128
  jae .L_mw_blur_h_mid_rgba_f32_avx512_bb21
  mov rbp, r14
  jmp .L_mw_blur_h_mid_rgba_f32_avx512_bb34
.L_mw_blur_h_mid_rgba_f32_avx512_bb21:
  mov rax, qword ptr [rsp + 32]
  sub rax, 128
  mov qword ptr [rsp + 24], rax
  cmp rcx, 128
  jb .L_mw_blur_h_mid_rgba_f32_avx512_bb33
  mov rbp, rcx
  sub rbp, 128
.L_mw_blur_h_mid_rgba_f32_avx512_bb23:
  mov r10, qword ptr [rsp + 24]
  cmp r14, r10
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb33
  vmulps zmm1, zmm0, zmmword ptr [rdx + r14*4]
  vmulps zmm2, zmm0, zmmword ptr [rdx + r14*4 + 64]
  vmulps zmm3, zmm0, zmmword ptr [rdx + r14*4 + 128]
  vmulps zmm4, zmm0, zmmword ptr [rdx + r14*4 + 192]
  vmulps zmm5, zmm0, zmmword ptr [rdx + r14*4 + 256]
  vmulps zmm6, zmm0, zmmword ptr [rdx + r14*4 + 320]
  vmulps zmm7, zmm0, zmmword ptr [rdx + r14*4 + 384]
  vmulps zmm8, zmm0, zmmword ptr [rdx + r14*4 + 448]
  mov r13d, 1
  mov rbx, r14
  mov r12, r14
.L_mw_blur_h_mid_rgba_f32_avx512_bb26:
  cmp r13, r15
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb28
  sub rbx, 4
  cmp rbx, rbp
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb28
  add r12, 4
  cmp r12, rbp
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb28
  vbroadcastss zmm9, dword ptr [r8 + r13*4]
  vmovups zmm10, zmmword ptr [rdx + rbx*4]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 64]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 128]
  vmovups zmm13, zmmword ptr [rdx + rbx*4 + 192]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r12*4]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r12*4 + 64]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r12*4 + 128]
  vaddps zmm13, zmm13, zmmword ptr [rdx + r12*4 + 192]
  vmulps zmm10, zmm10, zmm9
  vmulps zmm11, zmm11, zmm9
  vmulps zmm12, zmm12, zmm9
  vmulps zmm13, zmm13, zmm9
  vaddps zmm1, zmm1, zmm10
  vaddps zmm2, zmm2, zmm11
  vaddps zmm3, zmm3, zmm12
  vaddps zmm4, zmm4, zmm13
  vmovups zmm10, zmmword ptr [rdx + rbx*4 + 256]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 320]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 384]
  vmovups zmm13, zmmword ptr [rdx + rbx*4 + 448]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r12*4 + 256]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r12*4 + 320]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r12*4 + 384]
  vaddps zmm13, zmm13, zmmword ptr [rdx + r12*4 + 448]
  vmulps zmm10, zmm10, zmm9
  vmulps zmm11, zmm11, zmm9
  vmulps zmm12, zmm12, zmm9
  vmulps zmm13, zmm13, zmm9
  vaddps zmm5, zmm5, zmm10
  vaddps zmm6, zmm6, zmm11
  vaddps zmm7, zmm7, zmm12
  vaddps zmm8, zmm8, zmm13
  add r13, 1
  jmp .L_mw_blur_h_mid_rgba_f32_avx512_bb26
.L_mw_blur_h_mid_rgba_f32_avx512_bb28:
  vmovups zmmword ptr [rdi + r14*4], zmm1
  vmovups zmmword ptr [rdi + r14*4 + 64], zmm2
  vmovups zmmword ptr [rdi + r14*4 + 128], zmm3
  vmovups zmmword ptr [rdi + r14*4 + 192], zmm4
  vmovups zmmword ptr [rdi + r14*4 + 256], zmm5
  vmovups zmmword ptr [rdi + r14*4 + 320], zmm6
  vmovups zmmword ptr [rdi + r14*4 + 384], zmm7
  vmovups zmmword ptr [rdi + r14*4 + 448], zmm8
  add r14, 128
  jmp .L_mw_blur_h_mid_rgba_f32_avx512_bb23
.L_mw_blur_h_mid_rgba_f32_avx512_bb33:
  mov rbp, r14
.L_mw_blur_h_mid_rgba_f32_avx512_bb34:
  mov rax, qword ptr [rsp + 32]
  cmp rax, 16
  jb .L_mw_blur_h_mid_rgba_f32_avx512_bb48
  mov rax, qword ptr [rsp + 32]
  sub rax, 16
  mov qword ptr [rsp + 24], rax
  cmp rcx, 16
  jb .L_mw_blur_h_mid_rgba_f32_avx512_bb48
  mov r14, rcx
  sub r14, 16
.L_mw_blur_h_mid_rgba_f32_avx512_bb37:
  mov r10, qword ptr [rsp + 24]
  cmp rbp, r10
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb48
  vmulps zmm1, zmm0, zmmword ptr [rdx + rbp*4]
  mov ebx, 1
  mov r12, rbp
  mov r13, rbp
.L_mw_blur_h_mid_rgba_f32_avx512_bb40:
  cmp rbx, r15
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb42
  sub r12, 4
  cmp r12, r14
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb42
  add r13, 4
  cmp r13, r14
  ja .L_mw_blur_h_mid_rgba_f32_avx512_bb42
  vbroadcastss zmm9, dword ptr [r8 + rbx*4]
  vmovups zmm10, zmmword ptr [rdx + r12*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r13*4]
  vmulps zmm10, zmm10, zmm9
  vaddps zmm1, zmm1, zmm10
  add rbx, 1
  jmp .L_mw_blur_h_mid_rgba_f32_avx512_bb40
.L_mw_blur_h_mid_rgba_f32_avx512_bb42:
  vmovups zmmword ptr [rdi + rbp*4], zmm1
  add rbp, 16
  jmp .L_mw_blur_h_mid_rgba_f32_avx512_bb37
.L_mw_blur_h_mid_rgba_f32_avx512_bb48:
  vzeroupper
  mov r10, qword ptr [rsp + 32]
  cmp rbp, r10
  jae .L_mw_blur_h_mid_rgba_f32_avx512_bb50
  mov qword ptr [rsp], rbp
  mov rax, qword ptr [rsp + 32]
  mov qword ptr [rsp + 8], rax
  mov qword ptr [rsp + 16], r15
  call blur_h_tail
.L_mw_blur_h_mid_rgba_f32_avx512_bb50:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb19:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb17:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb15:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb13:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb11:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb9:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb7:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb5:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb3:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx512_bb1:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_h_mid_rgba_f32_avx512, .-mw_blur_h_mid_rgba_f32_avx512

.globl mw_blur_h_mid_rgba_f32_fma_avx512
.type mw_blur_h_mid_rgba_f32_fma_avx512, @function
mw_blur_h_mid_rgba_f32_fma_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 40
  mov r15, qword ptr [rsp + 112]
  mov rax, qword ptr [rsp + 96]
  mov r10, qword ptr [rsp + 104]
  cmp rax, r10
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb1
  cmp r9, 1
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb3
  cmp r15, r9
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb5
  mov rax, qword ptr [rsp + 96]
  cmp rax, r15
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb7
  mov rax, qword ptr [rsp + 104]
  cmp rax, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb9
  cmp r15, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb11
  mov rax, qword ptr [rsp + 96]
  imul r14, rax, 4
  mov rax, qword ptr [rsp + 104]
  imul rax, rax, 4
  mov qword ptr [rsp + 32], rax
  imul rbx, r15, 4
  cmp r14, rbx
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb13
  mov rax, qword ptr [rsp + 32]
  cmp rax, rsi
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb15
  cmp rcx, rbx
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb17
  mov rax, rcx
  sub rax, rbx
  mov rbx, rax
  mov rax, qword ptr [rsp + 32]
  cmp rax, rbx
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb19
  vbroadcastss zmm0, dword ptr [r8]
  mov rax, qword ptr [rsp + 32]
  cmp rax, 128
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb21
  mov rbp, r14
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb34
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb21:
  mov rax, qword ptr [rsp + 32]
  sub rax, 128
  mov qword ptr [rsp + 24], rax
  cmp rcx, 128
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb33
  mov rbp, rcx
  sub rbp, 128
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb23:
  mov r10, qword ptr [rsp + 24]
  cmp r14, r10
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb33
  vmulps zmm1, zmm0, zmmword ptr [rdx + r14*4]
  vmulps zmm2, zmm0, zmmword ptr [rdx + r14*4 + 64]
  vmulps zmm3, zmm0, zmmword ptr [rdx + r14*4 + 128]
  vmulps zmm4, zmm0, zmmword ptr [rdx + r14*4 + 192]
  vmulps zmm5, zmm0, zmmword ptr [rdx + r14*4 + 256]
  vmulps zmm6, zmm0, zmmword ptr [rdx + r14*4 + 320]
  vmulps zmm7, zmm0, zmmword ptr [rdx + r14*4 + 384]
  vmulps zmm8, zmm0, zmmword ptr [rdx + r14*4 + 448]
  mov r13d, 1
  mov rbx, r14
  mov r12, r14
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb26:
  cmp r13, r15
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb28
  sub rbx, 4
  cmp rbx, rbp
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb28
  add r12, 4
  cmp r12, rbp
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb28
  vbroadcastss zmm9, dword ptr [r8 + r13*4]
  vmovups zmm10, zmmword ptr [rdx + rbx*4]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 64]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 128]
  vmovups zmm13, zmmword ptr [rdx + rbx*4 + 192]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r12*4]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r12*4 + 64]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r12*4 + 128]
  vaddps zmm13, zmm13, zmmword ptr [rdx + r12*4 + 192]
  vfmadd231ps zmm1, zmm10, zmm9
  vfmadd231ps zmm2, zmm11, zmm9
  vfmadd231ps zmm3, zmm12, zmm9
  vfmadd231ps zmm4, zmm13, zmm9
  vmovups zmm10, zmmword ptr [rdx + rbx*4 + 256]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 320]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 384]
  vmovups zmm13, zmmword ptr [rdx + rbx*4 + 448]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r12*4 + 256]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r12*4 + 320]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r12*4 + 384]
  vaddps zmm13, zmm13, zmmword ptr [rdx + r12*4 + 448]
  vfmadd231ps zmm5, zmm10, zmm9
  vfmadd231ps zmm6, zmm11, zmm9
  vfmadd231ps zmm7, zmm12, zmm9
  vfmadd231ps zmm8, zmm13, zmm9
  add r13, 1
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb26
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb28:
  vmovups zmmword ptr [rdi + r14*4], zmm1
  vmovups zmmword ptr [rdi + r14*4 + 64], zmm2
  vmovups zmmword ptr [rdi + r14*4 + 128], zmm3
  vmovups zmmword ptr [rdi + r14*4 + 192], zmm4
  vmovups zmmword ptr [rdi + r14*4 + 256], zmm5
  vmovups zmmword ptr [rdi + r14*4 + 320], zmm6
  vmovups zmmword ptr [rdi + r14*4 + 384], zmm7
  vmovups zmmword ptr [rdi + r14*4 + 448], zmm8
  add r14, 128
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb23
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb33:
  mov rbp, r14
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb34:
  mov rax, qword ptr [rsp + 32]
  cmp rax, 16
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb48
  mov rax, qword ptr [rsp + 32]
  sub rax, 16
  mov qword ptr [rsp + 24], rax
  cmp rcx, 16
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb48
  mov r14, rcx
  sub r14, 16
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb37:
  mov r10, qword ptr [rsp + 24]
  cmp rbp, r10
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb48
  vmulps zmm1, zmm0, zmmword ptr [rdx + rbp*4]
  mov ebx, 1
  mov r12, rbp
  mov r13, rbp
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb40:
  cmp rbx, r15
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb42
  sub r12, 4
  cmp r12, r14
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb42
  add r13, 4
  cmp r13, r14
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb42
  vbroadcastss zmm9, dword ptr [r8 + rbx*4]
  vmovups zmm10, zmmword ptr [rdx + r12*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r13*4]
  vfmadd231ps zmm1, zmm10, zmm9
  add rbx, 1
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb40
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb42:
  vmovups zmmword ptr [rdi + rbp*4], zmm1
  add rbp, 16
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb37
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb48:
  vzeroupper
  mov r10, qword ptr [rsp + 32]
  cmp rbp, r10
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx512_bb50
  mov qword ptr [rsp], rbp
  mov rax, qword ptr [rsp + 32]
  mov qword ptr [rsp + 8], rax
  mov qword ptr [rsp + 16], r15
  call blur_h_tail_fma
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb50:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb19:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb17:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb15:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb13:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb11:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb9:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb7:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb5:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb3:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx512_bb1:
  add rsp, 40
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_h_mid_rgba_f32_fma_avx512, .-mw_blur_h_mid_rgba_f32_fma_avx512

.globl mw_blur_v_mid_rgba_f32_avx512
.type mw_blur_v_mid_rgba_f32_avx512, @function
mw_blur_v_mid_rgba_f32_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 56
  mov r14, qword ptr [rsp + 112]
  mov rbp, qword ptr [rsp + 144]
  mov rax, qword ptr [rsp + 128]
  mov r10, qword ptr [rsp + 136]
  cmp rax, r10
  jae .L_mw_blur_v_mid_rgba_f32_avx512_bb1
  cmp r9, 1
  jb .L_mw_blur_v_mid_rgba_f32_avx512_bb3
  cmp rbp, r9
  jae .L_mw_blur_v_mid_rgba_f32_avx512_bb5
  mov rax, qword ptr [rsp + 120]
  cmp rax, rbp
  jb .L_mw_blur_v_mid_rgba_f32_avx512_bb7
  test r14, r14
  je .L_mw_blur_v_mid_rgba_f32_avx512_bb9
  cmp r14, 1073741824
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb11
  mov rax, qword ptr [rsp + 136]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb13
  mov rax, qword ptr [rsp + 120]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb15
  cmp rbp, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb17
  mov rax, qword ptr [rsp + 128]
  imul rbx, rax, 4
  mov r15, rbx
  mov rax, qword ptr [rsp + 136]
  imul rbx, rax, 4
  cmp rbx, r14
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb19
  mov r12, qword ptr [rsp + 120]
  imul r12, r14
  mov r13, qword ptr [rsp + 120]
  add r13, rbp
  imul r13, r14
  add r15, r12
  mov rax, r12
  add rax, rbx
  mov qword ptr [rsp + 48], rax
  mov r10, qword ptr [rsp + 48]
  cmp r15, r10
  jae .L_mw_blur_v_mid_rgba_f32_avx512_bb21
  mov rax, qword ptr [rsp + 48]
  cmp rax, rsi
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb23
  mov rax, qword ptr [rsp + 48]
  cmp rax, rcx
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb25
  cmp r13, rcx
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb27
  mov r12, rcx
  sub r12, r13
  cmp r12, rbx
  jb .L_mw_blur_v_mid_rgba_f32_avx512_bb29
  vbroadcastss zmm0, dword ptr [r8]
  mov rbx, r15
  mov rax, qword ptr [rsp + 48]
  cmp rax, 128
  jb .L_mw_blur_v_mid_rgba_f32_avx512_bb44
  mov rax, qword ptr [rsp + 48]
  sub rax, 128
  mov qword ptr [rsp + 40], rax
  cmp rcx, 128
  jb .L_mw_blur_v_mid_rgba_f32_avx512_bb44
  mov rax, rcx
  sub rax, 128
  mov qword ptr [rsp + 32], rax
  mov r15, rbx
.L_mw_blur_v_mid_rgba_f32_avx512_bb33:
  mov r10, qword ptr [rsp + 40]
  cmp r15, r10
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb35
  vmulps zmm1, zmm0, zmmword ptr [rdx + r15*4]
  vmulps zmm2, zmm0, zmmword ptr [rdx + r15*4 + 64]
  vmulps zmm3, zmm0, zmmword ptr [rdx + r15*4 + 128]
  vmulps zmm4, zmm0, zmmword ptr [rdx + r15*4 + 192]
  vmulps zmm5, zmm0, zmmword ptr [rdx + r15*4 + 256]
  vmulps zmm6, zmm0, zmmword ptr [rdx + r15*4 + 320]
  vmulps zmm7, zmm0, zmmword ptr [rdx + r15*4 + 384]
  vmulps zmm8, zmm0, zmmword ptr [rdx + r15*4 + 448]
  mov r13d, 1
  mov rbx, r15
  mov r12, r15
.L_mw_blur_v_mid_rgba_f32_avx512_bb36:
  cmp r13, rbp
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb38
  sub rbx, r14
  mov r10, qword ptr [rsp + 32]
  cmp rbx, r10
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb38
  add r12, r14
  mov r10, qword ptr [rsp + 32]
  cmp r12, r10
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb38
  vbroadcastss zmm9, dword ptr [r8 + r13*4]
  vmovups zmm10, zmmword ptr [rdx + rbx*4]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 64]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 128]
  vmovups zmm13, zmmword ptr [rdx + rbx*4 + 192]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r12*4]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r12*4 + 64]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r12*4 + 128]
  vaddps zmm13, zmm13, zmmword ptr [rdx + r12*4 + 192]
  vmulps zmm10, zmm10, zmm9
  vmulps zmm11, zmm11, zmm9
  vmulps zmm12, zmm12, zmm9
  vmulps zmm13, zmm13, zmm9
  vaddps zmm1, zmm1, zmm10
  vaddps zmm2, zmm2, zmm11
  vaddps zmm3, zmm3, zmm12
  vaddps zmm4, zmm4, zmm13
  vmovups zmm10, zmmword ptr [rdx + rbx*4 + 256]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 320]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 384]
  vmovups zmm13, zmmword ptr [rdx + rbx*4 + 448]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r12*4 + 256]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r12*4 + 320]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r12*4 + 384]
  vaddps zmm13, zmm13, zmmword ptr [rdx + r12*4 + 448]
  vmulps zmm10, zmm10, zmm9
  vmulps zmm11, zmm11, zmm9
  vmulps zmm12, zmm12, zmm9
  vmulps zmm13, zmm13, zmm9
  vaddps zmm5, zmm5, zmm10
  vaddps zmm6, zmm6, zmm11
  vaddps zmm7, zmm7, zmm12
  vaddps zmm8, zmm8, zmm13
  add r13, 1
  jmp .L_mw_blur_v_mid_rgba_f32_avx512_bb36
.L_mw_blur_v_mid_rgba_f32_avx512_bb38:
  vmovups zmmword ptr [rdi + r15*4], zmm1
  vmovups zmmword ptr [rdi + r15*4 + 64], zmm2
  vmovups zmmword ptr [rdi + r15*4 + 128], zmm3
  vmovups zmmword ptr [rdi + r15*4 + 192], zmm4
  vmovups zmmword ptr [rdi + r15*4 + 256], zmm5
  vmovups zmmword ptr [rdi + r15*4 + 320], zmm6
  vmovups zmmword ptr [rdi + r15*4 + 384], zmm7
  vmovups zmmword ptr [rdi + r15*4 + 448], zmm8
  add r15, 128
  jmp .L_mw_blur_v_mid_rgba_f32_avx512_bb33
.L_mw_blur_v_mid_rgba_f32_avx512_bb35:
  mov rbx, r15
.L_mw_blur_v_mid_rgba_f32_avx512_bb44:
  mov rax, qword ptr [rsp + 48]
  cmp rax, 16
  jb .L_mw_blur_v_mid_rgba_f32_avx512_bb58
  mov rax, qword ptr [rsp + 48]
  sub rax, 16
  mov qword ptr [rsp + 40], rax
  cmp rcx, 16
  jb .L_mw_blur_v_mid_rgba_f32_avx512_bb58
  mov r15, rcx
  sub r15, 16
  mov qword ptr [rsp + 32], rbx
.L_mw_blur_v_mid_rgba_f32_avx512_bb47:
  mov rax, qword ptr [rsp + 32]
  mov r10, qword ptr [rsp + 40]
  cmp rax, r10
  jbe .L_mw_blur_v_mid_rgba_f32_avx512_bb48
  mov rbx, qword ptr [rsp + 32]
  jmp .L_mw_blur_v_mid_rgba_f32_avx512_bb58
.L_mw_blur_v_mid_rgba_f32_avx512_bb48:
  mov r11, qword ptr [rsp + 32]
  vmulps zmm1, zmm0, zmmword ptr [rdx + r11*4]
  mov ebx, 1
  mov r12, qword ptr [rsp + 32]
  mov r13, qword ptr [rsp + 32]
.L_mw_blur_v_mid_rgba_f32_avx512_bb50:
  cmp rbx, rbp
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb52
  sub r12, r14
  cmp r12, r15
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb52
  add r13, r14
  cmp r13, r15
  ja .L_mw_blur_v_mid_rgba_f32_avx512_bb52
  vbroadcastss zmm9, dword ptr [r8 + rbx*4]
  vmovups zmm10, zmmword ptr [rdx + r12*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r13*4]
  vmulps zmm10, zmm10, zmm9
  vaddps zmm1, zmm1, zmm10
  add rbx, 1
  jmp .L_mw_blur_v_mid_rgba_f32_avx512_bb50
.L_mw_blur_v_mid_rgba_f32_avx512_bb52:
  mov r11, qword ptr [rsp + 32]
  vmovups zmmword ptr [rdi + r11*4], zmm1
  mov rax, qword ptr [rsp + 32]
  add rax, 16
  mov qword ptr [rsp + 32], rax
  jmp .L_mw_blur_v_mid_rgba_f32_avx512_bb47
.L_mw_blur_v_mid_rgba_f32_avx512_bb58:
  vzeroupper
  mov r10, qword ptr [rsp + 48]
  cmp rbx, r10
  jae .L_mw_blur_v_mid_rgba_f32_avx512_bb60
  mov qword ptr [rsp], rbx
  mov rax, qword ptr [rsp + 48]
  mov qword ptr [rsp + 8], rax
  mov qword ptr [rsp + 16], r14
  mov qword ptr [rsp + 24], rbp
  call blur_v_tail
.L_mw_blur_v_mid_rgba_f32_avx512_bb60:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb29:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb27:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb25:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb23:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb21:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb19:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb17:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb15:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb13:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb11:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb9:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb7:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb5:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb3:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx512_bb1:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_v_mid_rgba_f32_avx512, .-mw_blur_v_mid_rgba_f32_avx512

.globl mw_blur_v_mid_rgba_f32_fma_avx512
.type mw_blur_v_mid_rgba_f32_fma_avx512, @function
mw_blur_v_mid_rgba_f32_fma_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 56
  mov r14, qword ptr [rsp + 112]
  mov rbp, qword ptr [rsp + 144]
  mov rax, qword ptr [rsp + 128]
  mov r10, qword ptr [rsp + 136]
  cmp rax, r10
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb1
  cmp r9, 1
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb3
  cmp rbp, r9
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb5
  mov rax, qword ptr [rsp + 120]
  cmp rax, rbp
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb7
  test r14, r14
  je .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb9
  cmp r14, 1073741824
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb11
  mov rax, qword ptr [rsp + 136]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb13
  mov rax, qword ptr [rsp + 120]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb15
  cmp rbp, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb17
  mov rax, qword ptr [rsp + 128]
  imul rbx, rax, 4
  mov r15, rbx
  mov rax, qword ptr [rsp + 136]
  imul rbx, rax, 4
  cmp rbx, r14
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb19
  mov r12, qword ptr [rsp + 120]
  imul r12, r14
  mov r13, qword ptr [rsp + 120]
  add r13, rbp
  imul r13, r14
  add r15, r12
  mov rax, r12
  add rax, rbx
  mov qword ptr [rsp + 48], rax
  mov r10, qword ptr [rsp + 48]
  cmp r15, r10
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb21
  mov rax, qword ptr [rsp + 48]
  cmp rax, rsi
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb23
  mov rax, qword ptr [rsp + 48]
  cmp rax, rcx
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb25
  cmp r13, rcx
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb27
  mov r12, rcx
  sub r12, r13
  cmp r12, rbx
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb29
  vbroadcastss zmm0, dword ptr [r8]
  mov rbx, r15
  mov rax, qword ptr [rsp + 48]
  cmp rax, 128
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb44
  mov rax, qword ptr [rsp + 48]
  sub rax, 128
  mov qword ptr [rsp + 40], rax
  cmp rcx, 128
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb44
  mov rax, rcx
  sub rax, 128
  mov qword ptr [rsp + 32], rax
  mov r15, rbx
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb33:
  mov r10, qword ptr [rsp + 40]
  cmp r15, r10
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb35
  vmulps zmm1, zmm0, zmmword ptr [rdx + r15*4]
  vmulps zmm2, zmm0, zmmword ptr [rdx + r15*4 + 64]
  vmulps zmm3, zmm0, zmmword ptr [rdx + r15*4 + 128]
  vmulps zmm4, zmm0, zmmword ptr [rdx + r15*4 + 192]
  vmulps zmm5, zmm0, zmmword ptr [rdx + r15*4 + 256]
  vmulps zmm6, zmm0, zmmword ptr [rdx + r15*4 + 320]
  vmulps zmm7, zmm0, zmmword ptr [rdx + r15*4 + 384]
  vmulps zmm8, zmm0, zmmword ptr [rdx + r15*4 + 448]
  mov r13d, 1
  mov rbx, r15
  mov r12, r15
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb36:
  cmp r13, rbp
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb38
  sub rbx, r14
  mov r10, qword ptr [rsp + 32]
  cmp rbx, r10
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb38
  add r12, r14
  mov r10, qword ptr [rsp + 32]
  cmp r12, r10
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb38
  vbroadcastss zmm9, dword ptr [r8 + r13*4]
  vmovups zmm10, zmmword ptr [rdx + rbx*4]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 64]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 128]
  vmovups zmm13, zmmword ptr [rdx + rbx*4 + 192]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r12*4]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r12*4 + 64]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r12*4 + 128]
  vaddps zmm13, zmm13, zmmword ptr [rdx + r12*4 + 192]
  vfmadd231ps zmm1, zmm10, zmm9
  vfmadd231ps zmm2, zmm11, zmm9
  vfmadd231ps zmm3, zmm12, zmm9
  vfmadd231ps zmm4, zmm13, zmm9
  vmovups zmm10, zmmword ptr [rdx + rbx*4 + 256]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 320]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 384]
  vmovups zmm13, zmmword ptr [rdx + rbx*4 + 448]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r12*4 + 256]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r12*4 + 320]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r12*4 + 384]
  vaddps zmm13, zmm13, zmmword ptr [rdx + r12*4 + 448]
  vfmadd231ps zmm5, zmm10, zmm9
  vfmadd231ps zmm6, zmm11, zmm9
  vfmadd231ps zmm7, zmm12, zmm9
  vfmadd231ps zmm8, zmm13, zmm9
  add r13, 1
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb36
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb38:
  vmovups zmmword ptr [rdi + r15*4], zmm1
  vmovups zmmword ptr [rdi + r15*4 + 64], zmm2
  vmovups zmmword ptr [rdi + r15*4 + 128], zmm3
  vmovups zmmword ptr [rdi + r15*4 + 192], zmm4
  vmovups zmmword ptr [rdi + r15*4 + 256], zmm5
  vmovups zmmword ptr [rdi + r15*4 + 320], zmm6
  vmovups zmmword ptr [rdi + r15*4 + 384], zmm7
  vmovups zmmword ptr [rdi + r15*4 + 448], zmm8
  add r15, 128
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb33
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb35:
  mov rbx, r15
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb44:
  mov rax, qword ptr [rsp + 48]
  cmp rax, 16
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb58
  mov rax, qword ptr [rsp + 48]
  sub rax, 16
  mov qword ptr [rsp + 40], rax
  cmp rcx, 16
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb58
  mov r15, rcx
  sub r15, 16
  mov qword ptr [rsp + 32], rbx
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb47:
  mov rax, qword ptr [rsp + 32]
  mov r10, qword ptr [rsp + 40]
  cmp rax, r10
  jbe .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb48
  mov rbx, qword ptr [rsp + 32]
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb58
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb48:
  mov r11, qword ptr [rsp + 32]
  vmulps zmm1, zmm0, zmmword ptr [rdx + r11*4]
  mov ebx, 1
  mov r12, qword ptr [rsp + 32]
  mov r13, qword ptr [rsp + 32]
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb50:
  cmp rbx, rbp
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb52
  sub r12, r14
  cmp r12, r15
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb52
  add r13, r14
  cmp r13, r15
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb52
  vbroadcastss zmm9, dword ptr [r8 + rbx*4]
  vmovups zmm10, zmmword ptr [rdx + r12*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r13*4]
  vfmadd231ps zmm1, zmm10, zmm9
  add rbx, 1
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb50
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb52:
  mov r11, qword ptr [rsp + 32]
  vmovups zmmword ptr [rdi + r11*4], zmm1
  mov rax, qword ptr [rsp + 32]
  add rax, 16
  mov qword ptr [rsp + 32], rax
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb47
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb58:
  vzeroupper
  mov r10, qword ptr [rsp + 48]
  cmp rbx, r10
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx512_bb60
  mov qword ptr [rsp], rbx
  mov rax, qword ptr [rsp + 48]
  mov qword ptr [rsp + 8], rax
  mov qword ptr [rsp + 16], r14
  mov qword ptr [rsp + 24], rbp
  call blur_v_tail_fma
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb60:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb29:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb27:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb25:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb23:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb21:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb19:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb17:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb15:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb13:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb11:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb9:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb7:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb5:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb3:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx512_bb1:
  add rsp, 56
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_v_mid_rgba_f32_fma_avx512, .-mw_blur_v_mid_rgba_f32_fma_avx512

.section .note.GNU-stack,"",@progbits
