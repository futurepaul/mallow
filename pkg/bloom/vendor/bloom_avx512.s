.intel_syntax noprefix
.section .rodata
.balign 64
bloom_avx512_rgb_mask:
  .byte 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0
  .byte 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0
  .byte 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0
  .byte 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0
.balign 64
bloom_avx512_alpha_mask:
  .byte 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255
  .byte 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255
  .byte 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255
  .byte 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255
.balign 64
bloom_avx512_weights:
  .byte 0, 0, 0, 64, 0, 0, 64, 64, 0, 0, 0, 65, 0, 0, 16, 65
  .byte 0, 0, 136, 65, 0, 0, 192, 65, 0, 0, 224, 65, 0, 0, 8, 66
  .byte 0, 0, 16, 66, 0, 0, 24, 66, 0, 0, 96, 66, 0, 0, 140, 66
  .byte 0, 0, 168, 66, 0, 0, 252, 66, 0, 0, 128, 59, 0, 0, 0, 59
  .byte 171, 170, 170, 59
.text

.globl mw_bloom_psf_h_b8_row_f32_avx512
.type mw_bloom_psf_h_b8_row_f32_avx512, @function
mw_bloom_psf_h_b8_row_f32_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 96
  cmp r8, 4
  jb .L_mw_bloom_psf_h_b8_row_f32_avx512_bb1
  cmp r9, r8
  jbe .L_mw_bloom_psf_h_b8_row_f32_avx512_bb1
  cmp r9, 268435456
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb1
  imul r8, r8, 4
  imul r13, r9, 4
  cmp r8, 16
  jb .L_mw_bloom_psf_h_b8_row_f32_avx512_bb4
  cmp r13, r8
  jbe .L_mw_bloom_psf_h_b8_row_f32_avx512_bb4
  cmp r13, rsi
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb4
  cmp rcx, 32
  jb .L_mw_bloom_psf_h_b8_row_f32_avx512_bb6
  mov r9, rcx
  sub r9, 16
  cmp r13, r9
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb8
  lea r9, [rip + bloom_avx512_weights]
  vbroadcastss zmm0, dword ptr [r9 + 8]
  vbroadcastss zmm1, dword ptr [r9 + 24]
  vbroadcastss zmm2, dword ptr [r9 + 40]
  vbroadcastss zmm3, dword ptr [r9 + 44]
  vbroadcastss zmm4, dword ptr [r9 + 56]
  mov r9, r8
  sub r9, 16
  cmp r13, 32
  jb .L_mw_bloom_psf_h_b8_row_f32_avx512_bb17
  cmp rcx, 64
  jb .L_mw_bloom_psf_h_b8_row_f32_avx512_bb17
  mov rbx, r13
  sub rbx, 32
  mov r12, rcx
  sub r12, 64
  cmp r8, rbx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb17
  cmp r9, r12
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb17
  vmovups zmm5, zmmword ptr [rdx + r9*4]
  vmovups zmm6, zmmword ptr [rdx + r9*4 + 16]
  vmovups zmm7, zmmword ptr [rdx + r9*4 + 32]
  vmovups zmm8, zmmword ptr [rdx + r9*4 + 48]
  vmovups zmm9, zmmword ptr [rdx + r9*4 + 64]
.L_mw_bloom_psf_h_b8_row_f32_avx512_bb13:
  cmp r8, rbx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb17
  cmp r9, r12
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb17
  vmovups zmm10, zmmword ptr [rdx + r9*4 + 80]
  vmovups zmm11, zmmword ptr [rdx + r9*4 + 96]
  vmovups zmm12, zmmword ptr [rdx + r9*4 + 112]
  vmovups zmm13, zmmword ptr [rdx + r9*4 + 128]
  vaddps zmm14, zmm5, zmm13
  vaddps zmm15, zmm6, zmm12
  vfmadd231ps zmm14, zmm15, zmm0
  vaddps zmm16, zmm7, zmm11
  vfmadd231ps zmm14, zmm16, zmm1
  vaddps zmm15, zmm8, zmm10
  vfmadd231ps zmm14, zmm15, zmm2
  vfmadd231ps zmm14, zmm9, zmm3
  vmulps zmm14, zmm14, zmm4
  vmovups zmmword ptr [rdi + r8*4], zmm14
  vmovups zmm5, zmmword ptr [rdx + r9*4 + 144]
  vmovups zmm6, zmmword ptr [rdx + r9*4 + 160]
  vmovups zmm7, zmmword ptr [rdx + r9*4 + 176]
  vmovups zmm8, zmmword ptr [rdx + r9*4 + 192]
  vaddps zmm17, zmm9, zmm8
  vaddps zmm15, zmm10, zmm7
  vfmadd231ps zmm17, zmm15, zmm0
  vaddps zmm16, zmm11, zmm6
  vfmadd231ps zmm17, zmm16, zmm1
  vaddps zmm15, zmm12, zmm5
  vfmadd231ps zmm17, zmm15, zmm2
  vfmadd231ps zmm17, zmm13, zmm3
  vmulps zmm17, zmm17, zmm4
  vmovups zmmword ptr [rdi + r8*4 + 64], zmm17
  vmovaps zmm9, zmm8
  vmovaps zmm8, zmm7
  vmovaps zmm7, zmm6
  vmovaps zmm6, zmm5
  vmovaps zmm5, zmm13
  add r8, 32
  add r9, 32
  jmp .L_mw_bloom_psf_h_b8_row_f32_avx512_bb13
.L_mw_bloom_psf_h_b8_row_f32_avx512_bb17:
  cmp r13, 16
  jb .L_mw_bloom_psf_h_b8_row_f32_avx512_bb22
  cmp rcx, 48
  jb .L_mw_bloom_psf_h_b8_row_f32_avx512_bb22
  mov rbx, r13
  sub rbx, 16
  mov r12, rcx
  sub r12, 48
  cmp r8, rbx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb22
  cmp r9, r12
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb22
  vmovups zmm5, zmmword ptr [rdx + r9*4]
  vaddps zmm14, zmm5, zmmword ptr [rdx + r9*4 + 128]
  vmovups zmm15, zmmword ptr [rdx + r9*4 + 16]
  vaddps zmm15, zmm15, zmmword ptr [rdx + r9*4 + 112]
  vfmadd231ps zmm14, zmm15, zmm0
  vmovups zmm16, zmmword ptr [rdx + r9*4 + 32]
  vaddps zmm16, zmm16, zmmword ptr [rdx + r9*4 + 96]
  vfmadd231ps zmm14, zmm16, zmm1
  vmovups zmm15, zmmword ptr [rdx + r9*4 + 48]
  vaddps zmm15, zmm15, zmmword ptr [rdx + r9*4 + 80]
  vfmadd231ps zmm14, zmm15, zmm2
  vfmadd231ps zmm14, zmm3, zmmword ptr [rdx + r9*4 + 64]
  vmulps zmm14, zmm14, zmm4
  vmovups zmmword ptr [rdi + r8*4], zmm14
  add r8, 16
  add r9, 16
.L_mw_bloom_psf_h_b8_row_f32_avx512_bb22:
  cmp r8, r13
  jae .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov rbx, r13
  sub rbx, r8
  cmp rbx, 16
  jae .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r11, -1
  bzhi r11, r11, rbx
  kmovw k1, r11d
  cmp r8, rsi
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r12, rcx
  sub r12, 32
  cmp r9, r12
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  sub rsi, r8
  mov qword ptr [rsp + 16], rsi
  mov rsi, r9
  add rsi, 4
  mov r12, r9
  add r12, 8
  mov r13, r9
  add r13, 12
  mov r14, r9
  add r14, 16
  mov r15, r9
  add r15, 20
  mov rbp, r9
  add rbp, 24
  mov rax, r9
  add rax, 28
  mov qword ptr [rsp], rax
  mov rax, r9
  add rax, 32
  mov qword ptr [rsp + 8], rax
  cmp r9, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  cmp rsi, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  cmp r12, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  cmp r13, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  cmp r14, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  cmp r15, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  cmp rbp, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov rax, qword ptr [rsp]
  cmp rax, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov rax, qword ptr [rsp + 8]
  cmp rax, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov rax, rcx
  sub rax, r9
  mov qword ptr [rsp + 24], rax
  mov rax, rcx
  sub rax, rsi
  mov qword ptr [rsp + 32], rax
  mov rax, rcx
  sub rax, r12
  mov qword ptr [rsp + 40], rax
  mov rax, rcx
  sub rax, r13
  mov qword ptr [rsp + 48], rax
  mov rax, rcx
  sub rax, r14
  mov qword ptr [rsp + 56], rax
  mov rax, rcx
  sub rax, r15
  mov qword ptr [rsp + 64], rax
  mov rax, rcx
  sub rax, rbp
  mov qword ptr [rsp + 72], rax
  mov rax, rcx
  mov r10, qword ptr [rsp]
  sub rax, r10
  mov qword ptr [rsp + 80], rax
  mov r10, qword ptr [rsp + 8]
  sub rcx, r10
  mov r10, qword ptr [rsp + 16]
  cmp rbx, r10
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r10, qword ptr [rsp + 24]
  cmp rbx, r10
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r10, qword ptr [rsp + 32]
  cmp rbx, r10
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r10, qword ptr [rsp + 40]
  cmp rbx, r10
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r10, qword ptr [rsp + 48]
  cmp rbx, r10
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r10, qword ptr [rsp + 56]
  cmp rbx, r10
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r10, qword ptr [rsp + 64]
  cmp rbx, r10
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r10, qword ptr [rsp + 72]
  cmp rbx, r10
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  mov r10, qword ptr [rsp + 80]
  cmp rbx, r10
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  cmp rbx, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx512_bb33
  vmovups zmm5{k1}{z}, zmmword ptr [rdx + r9*4]
  mov r11, qword ptr [rsp + 8]
  vmovups zmm13{k1}{z}, zmmword ptr [rdx + r11*4]
  vaddps zmm14, zmm5, zmm13
  vmovups zmm6{k1}{z}, zmmword ptr [rdx + rsi*4]
  mov r11, qword ptr [rsp]
  vmovups zmm12{k1}{z}, zmmword ptr [rdx + r11*4]
  vaddps zmm15, zmm6, zmm12
  vfmadd231ps zmm14, zmm15, zmm0
  vmovups zmm7{k1}{z}, zmmword ptr [rdx + r12*4]
  vmovups zmm11{k1}{z}, zmmword ptr [rdx + rbp*4]
  vaddps zmm16, zmm7, zmm11
  vfmadd231ps zmm14, zmm16, zmm1
  vmovups zmm8{k1}{z}, zmmword ptr [rdx + r13*4]
  vmovups zmm10{k1}{z}, zmmword ptr [rdx + r15*4]
  vaddps zmm15, zmm8, zmm10
  vfmadd231ps zmm14, zmm15, zmm2
  vmovups zmm9{k1}{z}, zmmword ptr [rdx + r14*4]
  vfmadd231ps zmm14, zmm9, zmm3
  vmulps zmm14, zmm14, zmm4
  vmovups zmmword ptr [rdi + r8*4]{k1}, zmm14
.L_mw_bloom_psf_h_b8_row_f32_avx512_bb33:
  vzeroupper
  add rsp, 96
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_avx512_bb8:
  add rsp, 96
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_avx512_bb6:
  add rsp, 96
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_avx512_bb4:
  add rsp, 96
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_avx512_bb1:
  add rsp, 96
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_psf_h_b8_row_f32_avx512, .-mw_bloom_psf_h_b8_row_f32_avx512

.globl mw_bloom_psf_v_b8_row_f32_avx512
.type mw_bloom_psf_v_b8_row_f32_avx512, @function
mw_bloom_psf_v_b8_row_f32_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 96
  mov qword ptr [rsp], r8
  mov qword ptr [rsp + 8], rcx
  mov qword ptr [rsp + 32], rsi
  cmp r9, 4
  jb .L_mw_bloom_psf_v_b8_row_f32_avx512_bb1
  mov rax, qword ptr [rsp]
  test rax, rax
  je .L_mw_bloom_psf_v_b8_row_f32_avx512_bb1
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 32]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb1
  cmp r9, 65536
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb1
  mov rax, qword ptr [rsp]
  cmp rax, 65536
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb1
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
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 8]
  cmp rcx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 8]
  cmp rsi, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 8]
  cmp rbx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 8]
  cmp r12, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 8]
  cmp r13, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 8]
  cmp r14, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 8]
  cmp r15, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 8]
  cmp rbp, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb3
  lea r9, [rip + bloom_avx512_weights]
  vbroadcastss zmm0, dword ptr [r9 + 8]
  vbroadcastss zmm1, dword ptr [r9 + 24]
  vbroadcastss zmm2, dword ptr [r9 + 40]
  vbroadcastss zmm3, dword ptr [r9 + 44]
  vbroadcastss zmm4, dword ptr [r9 + 56]
  xor r9d, r9d
  mov rax, qword ptr [rsp]
  cmp rax, 64
  jb .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov rax, qword ptr [rsp + 8]
  cmp rax, 64
  jb .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov rax, qword ptr [rsp]
  sub rax, 64
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, 64
  mov qword ptr [rsp + 24], rax
.L_mw_bloom_psf_v_b8_row_f32_avx512_bb6:
  mov r10, qword ptr [rsp + 16]
  cmp r9, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 24]
  cmp r8, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 24]
  cmp rcx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 24]
  cmp rsi, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 24]
  cmp rbx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 24]
  cmp r12, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 24]
  cmp r13, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 24]
  cmp r14, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 24]
  cmp r15, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 24]
  cmp rbp, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb9
  vmovups zmm5, zmmword ptr [rdx + r8*4]
  vmovups zmm6, zmmword ptr [rdx + r8*4 + 64]
  vmovups zmm7, zmmword ptr [rdx + r8*4 + 128]
  vmovups zmm8, zmmword ptr [rdx + r8*4 + 192]
  vaddps zmm5, zmm5, zmmword ptr [rdx + rbp*4]
  vaddps zmm6, zmm6, zmmword ptr [rdx + rbp*4 + 64]
  vaddps zmm7, zmm7, zmmword ptr [rdx + rbp*4 + 128]
  vaddps zmm8, zmm8, zmmword ptr [rdx + rbp*4 + 192]
  vmovups zmm9, zmmword ptr [rdx + rcx*4]
  vmovups zmm10, zmmword ptr [rdx + rcx*4 + 64]
  vmovups zmm11, zmmword ptr [rdx + rcx*4 + 128]
  vmovups zmm12, zmmword ptr [rdx + rcx*4 + 192]
  vaddps zmm9, zmm9, zmmword ptr [rdx + r15*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r15*4 + 64]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r15*4 + 128]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r15*4 + 192]
  vfmadd231ps zmm5, zmm9, zmm0
  vfmadd231ps zmm6, zmm10, zmm0
  vfmadd231ps zmm7, zmm11, zmm0
  vfmadd231ps zmm8, zmm12, zmm0
  vmovups zmm9, zmmword ptr [rdx + rsi*4]
  vmovups zmm10, zmmword ptr [rdx + rsi*4 + 64]
  vmovups zmm11, zmmword ptr [rdx + rsi*4 + 128]
  vmovups zmm12, zmmword ptr [rdx + rsi*4 + 192]
  vaddps zmm9, zmm9, zmmword ptr [rdx + r14*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r14*4 + 64]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r14*4 + 128]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r14*4 + 192]
  vfmadd231ps zmm5, zmm9, zmm1
  vfmadd231ps zmm6, zmm10, zmm1
  vfmadd231ps zmm7, zmm11, zmm1
  vfmadd231ps zmm8, zmm12, zmm1
  vmovups zmm9, zmmword ptr [rdx + rbx*4]
  vmovups zmm10, zmmword ptr [rdx + rbx*4 + 64]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 128]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 192]
  vaddps zmm9, zmm9, zmmword ptr [rdx + r13*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r13*4 + 64]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r13*4 + 128]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r13*4 + 192]
  vfmadd231ps zmm5, zmm9, zmm2
  vfmadd231ps zmm6, zmm10, zmm2
  vfmadd231ps zmm7, zmm11, zmm2
  vfmadd231ps zmm8, zmm12, zmm2
  vfmadd231ps zmm5, zmm3, zmmword ptr [rdx + r12*4]
  vfmadd231ps zmm6, zmm3, zmmword ptr [rdx + r12*4 + 64]
  vfmadd231ps zmm7, zmm3, zmmword ptr [rdx + r12*4 + 128]
  vfmadd231ps zmm8, zmm3, zmmword ptr [rdx + r12*4 + 192]
  vmulps zmm5, zmm5, zmm4
  vmulps zmm6, zmm6, zmm4
  vmulps zmm7, zmm7, zmm4
  vmulps zmm8, zmm8, zmm4
  vmovups zmmword ptr [rdi + r9*4], zmm5
  vmovups zmmword ptr [rdi + r9*4 + 64], zmm6
  vmovups zmmword ptr [rdi + r9*4 + 128], zmm7
  vmovups zmmword ptr [rdi + r9*4 + 192], zmm8
  add r9, 64
  add r8, 64
  add rcx, 64
  add rsi, 64
  add rbx, 64
  add r12, 64
  add r13, 64
  add r14, 64
  add r15, 64
  add rbp, 64
  jmp .L_mw_bloom_psf_v_b8_row_f32_avx512_bb6
.L_mw_bloom_psf_v_b8_row_f32_avx512_bb9:
  mov rax, qword ptr [rsp]
  cmp rax, 16
  jb .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov rax, qword ptr [rsp + 8]
  cmp rax, 16
  jb .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov rax, qword ptr [rsp]
  sub rax, 16
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, 16
  mov qword ptr [rsp + 24], rax
.L_mw_bloom_psf_v_b8_row_f32_avx512_bb11:
  mov r10, qword ptr [rsp + 16]
  cmp r9, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 24]
  cmp r8, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 24]
  cmp rcx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 24]
  cmp rsi, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 24]
  cmp rbx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 24]
  cmp r12, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 24]
  cmp r13, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 24]
  cmp r14, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 24]
  cmp r15, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 24]
  cmp rbp, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb14
  vmovups zmm5, zmmword ptr [rdx + r8*4]
  vaddps zmm5, zmm5, zmmword ptr [rdx + rbp*4]
  vmovups zmm9, zmmword ptr [rdx + rcx*4]
  vaddps zmm9, zmm9, zmmword ptr [rdx + r15*4]
  vfmadd231ps zmm5, zmm9, zmm0
  vmovups zmm10, zmmword ptr [rdx + rsi*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r14*4]
  vfmadd231ps zmm5, zmm10, zmm1
  vmovups zmm9, zmmword ptr [rdx + rbx*4]
  vaddps zmm9, zmm9, zmmword ptr [rdx + r13*4]
  vfmadd231ps zmm5, zmm9, zmm2
  vfmadd231ps zmm5, zmm3, zmmword ptr [rdx + r12*4]
  vmulps zmm5, zmm5, zmm4
  vmovups zmmword ptr [rdi + r9*4], zmm5
  add r9, 16
  add r8, 16
  add rcx, 16
  add rsi, 16
  add rbx, 16
  add r12, 16
  add r13, 16
  add r14, 16
  add r15, 16
  add rbp, 16
  jmp .L_mw_bloom_psf_v_b8_row_f32_avx512_bb11
.L_mw_bloom_psf_v_b8_row_f32_avx512_bb14:
  mov r10, qword ptr [rsp]
  cmp r9, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  sub rax, r9
  mov qword ptr [rsp], rax
  mov rax, qword ptr [rsp]
  cmp rax, 16
  jae .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp]
  mov r11, -1
  bzhi r11, r11, r10
  kmovw k1, r11d
  mov r10, qword ptr [rsp + 32]
  cmp r9, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  cmp r8, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  cmp rcx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  cmp rsi, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  cmp rbx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  cmp r12, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  cmp r13, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  cmp r14, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  cmp r15, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  cmp rbp, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 32]
  sub rax, r9
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, r8
  mov qword ptr [rsp + 24], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, rcx
  mov qword ptr [rsp + 32], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, rsi
  mov qword ptr [rsp + 40], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, rbx
  mov qword ptr [rsp + 48], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, r12
  mov qword ptr [rsp + 56], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, r13
  mov qword ptr [rsp + 64], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, r14
  mov qword ptr [rsp + 72], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, r15
  mov qword ptr [rsp + 80], rax
  mov rax, qword ptr [rsp + 8]
  sub rax, rbp
  mov qword ptr [rsp + 8], rax
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 16]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 24]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 32]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 40]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 48]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 56]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 64]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 72]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 80]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 8]
  cmp rax, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx512_bb22
  vmovups zmm5{k1}{z}, zmmword ptr [rdx + r8*4]
  vmovups zmm9{k1}{z}, zmmword ptr [rdx + rbp*4]
  vaddps zmm5, zmm5, zmm9
  vmovups zmm9{k1}{z}, zmmword ptr [rdx + rcx*4]
  vmovups zmm10{k1}{z}, zmmword ptr [rdx + r15*4]
  vaddps zmm9, zmm9, zmm10
  vfmadd231ps zmm5, zmm9, zmm0
  vmovups zmm11{k1}{z}, zmmword ptr [rdx + rsi*4]
  vmovups zmm12{k1}{z}, zmmword ptr [rdx + r14*4]
  vaddps zmm11, zmm11, zmm12
  vfmadd231ps zmm5, zmm11, zmm1
  vmovups zmm9{k1}{z}, zmmword ptr [rdx + rbx*4]
  vmovups zmm10{k1}{z}, zmmword ptr [rdx + r13*4]
  vaddps zmm9, zmm9, zmm10
  vfmadd231ps zmm5, zmm9, zmm2
  vmovups zmm11{k1}{z}, zmmword ptr [rdx + r12*4]
  vfmadd231ps zmm5, zmm11, zmm3
  vmulps zmm5, zmm5, zmm4
  vmovups zmmword ptr [rdi + r9*4]{k1}, zmm5
.L_mw_bloom_psf_v_b8_row_f32_avx512_bb22:
  vzeroupper
  add rsp, 96
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_v_b8_row_f32_avx512_bb3:
  add rsp, 96
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_v_b8_row_f32_avx512_bb1:
  add rsp, 96
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_psf_v_b8_row_f32_avx512, .-mw_bloom_psf_v_b8_row_f32_avx512

.globl mw_bloom_psf_reduce_v_b9_row_f32_avx512
.type mw_bloom_psf_reduce_v_b9_row_f32_avx512, @function
mw_bloom_psf_reduce_v_b9_row_f32_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 112
  mov qword ptr [rsp + 8], r8
  mov qword ptr [rsp + 16], rcx
  mov qword ptr [rsp + 40], rsi
  cmp r9, 2
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb1
  mov rax, qword ptr [rsp + 8]
  test rax, rax
  je .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb1
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 40]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb1
  cmp r9, 32768
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb1
  mov rax, qword ptr [rsp + 8]
  cmp rax, 65536
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb1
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
  mov rax, rbp
  mov r10, qword ptr [rsp + 8]
  add rax, r10
  mov qword ptr [rsp], rax
  mov r10, qword ptr [rsp + 16]
  cmp r8, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 16]
  cmp rcx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 16]
  cmp rsi, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 16]
  cmp rbx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 16]
  cmp r12, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 16]
  cmp r13, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 16]
  cmp r14, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 16]
  cmp r15, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  mov r10, qword ptr [rsp + 16]
  cmp rbp, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 16]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3
  lea r9, [rip + bloom_avx512_weights]
  vbroadcastss zmm0, dword ptr [r9 + 12]
  vbroadcastss zmm1, dword ptr [r9 + 32]
  vbroadcastss zmm2, dword ptr [r9 + 48]
  vbroadcastss zmm3, dword ptr [r9 + 52]
  vbroadcastss zmm4, dword ptr [r9 + 60]
  xor r9d, r9d
  mov rax, qword ptr [rsp + 8]
  cmp rax, 64
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov rax, qword ptr [rsp + 16]
  cmp rax, 64
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov rax, qword ptr [rsp + 8]
  sub rax, 64
  mov qword ptr [rsp + 24], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, 64
  mov qword ptr [rsp + 32], rax
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb6:
  mov r10, qword ptr [rsp + 24]
  cmp r9, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 32]
  cmp r8, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 32]
  cmp rcx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 32]
  cmp rsi, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 32]
  cmp rbx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 32]
  cmp r12, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 32]
  cmp r13, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 32]
  cmp r14, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 32]
  cmp r15, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 32]
  cmp rbp, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 32]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9
  vmovups zmm5, zmmword ptr [rdx + r8*4]
  vmovups zmm6, zmmword ptr [rdx + r8*4 + 64]
  vmovups zmm7, zmmword ptr [rdx + r8*4 + 128]
  vmovups zmm8, zmmword ptr [rdx + r8*4 + 192]
  mov r11, qword ptr [rsp]
  vaddps zmm5, zmm5, zmmword ptr [rdx + r11*4]
  mov r11, qword ptr [rsp]
  vaddps zmm6, zmm6, zmmword ptr [rdx + r11*4 + 64]
  mov r11, qword ptr [rsp]
  vaddps zmm7, zmm7, zmmword ptr [rdx + r11*4 + 128]
  mov r11, qword ptr [rsp]
  vaddps zmm8, zmm8, zmmword ptr [rdx + r11*4 + 192]
  vmovups zmm9, zmmword ptr [rdx + rcx*4]
  vmovups zmm10, zmmword ptr [rdx + rcx*4 + 64]
  vmovups zmm11, zmmword ptr [rdx + rcx*4 + 128]
  vmovups zmm12, zmmword ptr [rdx + rcx*4 + 192]
  vaddps zmm9, zmm9, zmmword ptr [rdx + rbp*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + rbp*4 + 64]
  vaddps zmm11, zmm11, zmmword ptr [rdx + rbp*4 + 128]
  vaddps zmm12, zmm12, zmmword ptr [rdx + rbp*4 + 192]
  vfmadd231ps zmm5, zmm9, zmm0
  vfmadd231ps zmm6, zmm10, zmm0
  vfmadd231ps zmm7, zmm11, zmm0
  vfmadd231ps zmm8, zmm12, zmm0
  vmovups zmm9, zmmword ptr [rdx + rsi*4]
  vmovups zmm10, zmmword ptr [rdx + rsi*4 + 64]
  vmovups zmm11, zmmword ptr [rdx + rsi*4 + 128]
  vmovups zmm12, zmmword ptr [rdx + rsi*4 + 192]
  vaddps zmm9, zmm9, zmmword ptr [rdx + r15*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r15*4 + 64]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r15*4 + 128]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r15*4 + 192]
  vfmadd231ps zmm5, zmm9, zmm1
  vfmadd231ps zmm6, zmm10, zmm1
  vfmadd231ps zmm7, zmm11, zmm1
  vfmadd231ps zmm8, zmm12, zmm1
  vmovups zmm9, zmmword ptr [rdx + rbx*4]
  vmovups zmm10, zmmword ptr [rdx + rbx*4 + 64]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 128]
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 192]
  vaddps zmm9, zmm9, zmmword ptr [rdx + r14*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r14*4 + 64]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r14*4 + 128]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r14*4 + 192]
  vfmadd231ps zmm5, zmm9, zmm2
  vfmadd231ps zmm6, zmm10, zmm2
  vfmadd231ps zmm7, zmm11, zmm2
  vfmadd231ps zmm8, zmm12, zmm2
  vmovups zmm9, zmmword ptr [rdx + r12*4]
  vmovups zmm10, zmmword ptr [rdx + r12*4 + 64]
  vmovups zmm11, zmmword ptr [rdx + r12*4 + 128]
  vmovups zmm12, zmmword ptr [rdx + r12*4 + 192]
  vaddps zmm9, zmm9, zmmword ptr [rdx + r13*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r13*4 + 64]
  vaddps zmm11, zmm11, zmmword ptr [rdx + r13*4 + 128]
  vaddps zmm12, zmm12, zmmword ptr [rdx + r13*4 + 192]
  vfmadd231ps zmm5, zmm9, zmm3
  vfmadd231ps zmm6, zmm10, zmm3
  vfmadd231ps zmm7, zmm11, zmm3
  vfmadd231ps zmm8, zmm12, zmm3
  vmulps zmm5, zmm5, zmm4
  vmulps zmm6, zmm6, zmm4
  vmulps zmm7, zmm7, zmm4
  vmulps zmm8, zmm8, zmm4
  vmovups zmmword ptr [rdi + r9*4], zmm5
  vmovups zmmword ptr [rdi + r9*4 + 64], zmm6
  vmovups zmmword ptr [rdi + r9*4 + 128], zmm7
  vmovups zmmword ptr [rdi + r9*4 + 192], zmm8
  add r9, 64
  add r8, 64
  add rcx, 64
  add rsi, 64
  add rbx, 64
  add r12, 64
  add r13, 64
  add r14, 64
  add r15, 64
  add rbp, 64
  mov rax, qword ptr [rsp]
  add rax, 64
  mov qword ptr [rsp], rax
  jmp .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb6
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb9:
  mov rax, qword ptr [rsp + 8]
  cmp rax, 16
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov rax, qword ptr [rsp + 16]
  cmp rax, 16
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov rax, qword ptr [rsp + 8]
  sub rax, 16
  mov qword ptr [rsp + 24], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, 16
  mov qword ptr [rsp + 32], rax
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb11:
  mov r10, qword ptr [rsp + 24]
  cmp r9, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 32]
  cmp r8, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 32]
  cmp rcx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 32]
  cmp rsi, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 32]
  cmp rbx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 32]
  cmp r12, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 32]
  cmp r13, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 32]
  cmp r14, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 32]
  cmp r15, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov r10, qword ptr [rsp + 32]
  cmp rbp, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 32]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14
  vmovups zmm5, zmmword ptr [rdx + r8*4]
  mov r11, qword ptr [rsp]
  vaddps zmm5, zmm5, zmmword ptr [rdx + r11*4]
  vmovups zmm9, zmmword ptr [rdx + rcx*4]
  vaddps zmm9, zmm9, zmmword ptr [rdx + rbp*4]
  vfmadd231ps zmm5, zmm9, zmm0
  vmovups zmm10, zmmword ptr [rdx + rsi*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r15*4]
  vfmadd231ps zmm5, zmm10, zmm1
  vmovups zmm9, zmmword ptr [rdx + rbx*4]
  vaddps zmm9, zmm9, zmmword ptr [rdx + r14*4]
  vfmadd231ps zmm5, zmm9, zmm2
  vmovups zmm10, zmmword ptr [rdx + r12*4]
  vaddps zmm10, zmm10, zmmword ptr [rdx + r13*4]
  vfmadd231ps zmm5, zmm10, zmm3
  vmulps zmm5, zmm5, zmm4
  vmovups zmmword ptr [rdi + r9*4], zmm5
  add r9, 16
  add r8, 16
  add rcx, 16
  add rsi, 16
  add rbx, 16
  add r12, 16
  add r13, 16
  add r14, 16
  add r15, 16
  add rbp, 16
  mov rax, qword ptr [rsp]
  add rax, 16
  mov qword ptr [rsp], rax
  jmp .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb11
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb14:
  mov r10, qword ptr [rsp + 8]
  cmp r9, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  sub rax, r9
  mov qword ptr [rsp + 8], rax
  mov rax, qword ptr [rsp + 8]
  cmp rax, 16
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 8]
  mov r11, -1
  bzhi r11, r11, r10
  kmovw k1, r11d
  mov r10, qword ptr [rsp + 40]
  cmp r9, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 16]
  cmp r8, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 16]
  cmp rcx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 16]
  cmp rsi, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 16]
  cmp rbx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 16]
  cmp r12, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 16]
  cmp r13, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 16]
  cmp r14, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 16]
  cmp r15, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov r10, qword ptr [rsp + 16]
  cmp rbp, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp]
  mov r10, qword ptr [rsp + 16]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 40]
  sub rax, r9
  mov qword ptr [rsp + 24], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, r8
  mov qword ptr [rsp + 32], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, rcx
  mov qword ptr [rsp + 40], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, rsi
  mov qword ptr [rsp + 48], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, rbx
  mov qword ptr [rsp + 56], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, r12
  mov qword ptr [rsp + 64], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, r13
  mov qword ptr [rsp + 72], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, r14
  mov qword ptr [rsp + 80], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, r15
  mov qword ptr [rsp + 88], rax
  mov rax, qword ptr [rsp + 16]
  sub rax, rbp
  mov qword ptr [rsp + 96], rax
  mov rax, qword ptr [rsp + 16]
  mov r10, qword ptr [rsp]
  sub rax, r10
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 24]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 32]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 40]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 48]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 56]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 64]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 72]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 80]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 88]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 96]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  mov rax, qword ptr [rsp + 8]
  mov r10, qword ptr [rsp + 16]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22
  vmovups zmm5{k1}{z}, zmmword ptr [rdx + r8*4]
  mov r11, qword ptr [rsp]
  vmovups zmm9{k1}{z}, zmmword ptr [rdx + r11*4]
  vaddps zmm5, zmm5, zmm9
  vmovups zmm9{k1}{z}, zmmword ptr [rdx + rcx*4]
  vmovups zmm10{k1}{z}, zmmword ptr [rdx + rbp*4]
  vaddps zmm9, zmm9, zmm10
  vfmadd231ps zmm5, zmm9, zmm0
  vmovups zmm11{k1}{z}, zmmword ptr [rdx + rsi*4]
  vmovups zmm12{k1}{z}, zmmword ptr [rdx + r15*4]
  vaddps zmm11, zmm11, zmm12
  vfmadd231ps zmm5, zmm11, zmm1
  vmovups zmm9{k1}{z}, zmmword ptr [rdx + rbx*4]
  vmovups zmm10{k1}{z}, zmmword ptr [rdx + r14*4]
  vaddps zmm9, zmm9, zmm10
  vfmadd231ps zmm5, zmm9, zmm2
  vmovups zmm11{k1}{z}, zmmword ptr [rdx + r12*4]
  vmovups zmm12{k1}{z}, zmmword ptr [rdx + r13*4]
  vaddps zmm11, zmm11, zmm12
  vfmadd231ps zmm5, zmm11, zmm3
  vmulps zmm5, zmm5, zmm4
  vmovups zmmword ptr [rdi + r9*4]{k1}, zmm5
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb22:
  vzeroupper
  add rsp, 112
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb3:
  add rsp, 112
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx512_bb1:
  add rsp, 112
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_psf_reduce_v_b9_row_f32_avx512, .-mw_bloom_psf_reduce_v_b9_row_f32_avx512

.globl mw_bloom_blend_lerp_rgba_f32_avx512
.type mw_bloom_blend_lerp_rgba_f32_avx512, @function
mw_bloom_blend_lerp_rgba_f32_avx512:
  cmp rsi, rcx
  ja .L_mw_bloom_blend_lerp_rgba_f32_avx512_bb1
  vbroadcastss zmm2, xmm0
  vbroadcastss zmm3, xmm1
  lea r9, [rip + bloom_avx512_rgb_mask]
  vpandd zmm2, zmm2, zmmword ptr [r9]
  lea r9, [rip + bloom_avx512_alpha_mask]
  vpandd zmm3, zmm3, zmmword ptr [r9]
  vpord zmm2, zmm2, zmm3
  xor r9d, r9d
  cmp rsi, 64
  jb .L_mw_bloom_blend_lerp_rgba_f32_avx512_bb7
  mov r8, rsi
  sub r8, 64
  cmp r9, r8
  ja .L_mw_bloom_blend_lerp_rgba_f32_avx512_bb7
.L_mw_bloom_blend_lerp_rgba_f32_avx512_bb5:
  vmovups zmm4, zmmword ptr [rdi + r9*4]
  vmovups zmm5, zmmword ptr [rdi + r9*4 + 64]
  vmovups zmm6, zmmword ptr [rdi + r9*4 + 128]
  vmovups zmm7, zmmword ptr [rdi + r9*4 + 192]
  vmovups zmm8, zmmword ptr [rdx + r9*4]
  vmovups zmm9, zmmword ptr [rdx + r9*4 + 64]
  vmovups zmm10, zmmword ptr [rdx + r9*4 + 128]
  vmovups zmm11, zmmword ptr [rdx + r9*4 + 192]
  vsubps zmm8, zmm8, zmm4
  vsubps zmm9, zmm9, zmm5
  vsubps zmm10, zmm10, zmm6
  vsubps zmm11, zmm11, zmm7
  vfmadd231ps zmm4, zmm8, zmm2
  vfmadd231ps zmm5, zmm9, zmm2
  vfmadd231ps zmm6, zmm10, zmm2
  vfmadd231ps zmm7, zmm11, zmm2
  vmovups zmmword ptr [rdi + r9*4], zmm4
  vmovups zmmword ptr [rdi + r9*4 + 64], zmm5
  vmovups zmmword ptr [rdi + r9*4 + 128], zmm6
  vmovups zmmword ptr [rdi + r9*4 + 192], zmm7
  add r9, 64
  cmp r9, r8
  jbe .L_mw_bloom_blend_lerp_rgba_f32_avx512_bb5
.L_mw_bloom_blend_lerp_rgba_f32_avx512_bb7:
  cmp rsi, 16
  jb .L_mw_bloom_blend_lerp_rgba_f32_avx512_bb12
  mov r8, rsi
  sub r8, 16
  cmp r9, r8
  ja .L_mw_bloom_blend_lerp_rgba_f32_avx512_bb12
.L_mw_bloom_blend_lerp_rgba_f32_avx512_bb10:
  vmovups zmm4, zmmword ptr [rdi + r9*4]
  vmovups zmm8, zmmword ptr [rdx + r9*4]
  vsubps zmm8, zmm8, zmm4
  vfmadd231ps zmm4, zmm8, zmm2
  vmovups zmmword ptr [rdi + r9*4], zmm4
  add r9, 16
  cmp r9, r8
  jbe .L_mw_bloom_blend_lerp_rgba_f32_avx512_bb10
.L_mw_bloom_blend_lerp_rgba_f32_avx512_bb12:
  cmp r9, rsi
  jae .L_mw_bloom_blend_lerp_rgba_f32_avx512_bb16
  mov r8, rsi
  sub r8, r9
  cmp r8, 16
  jae .L_mw_bloom_blend_lerp_rgba_f32_avx512_bb16
  mov r11, -1
  bzhi r11, r11, r8
  kmovw k1, r11d
  vmovups zmm4{k1}{z}, zmmword ptr [rdi + r9*4]
  vmovups zmm8{k1}{z}, zmmword ptr [rdx + r9*4]
  vsubps zmm8, zmm8, zmm4
  vfmadd231ps zmm4, zmm8, zmm2
  vmovups zmmword ptr [rdi + r9*4]{k1}, zmm4
.L_mw_bloom_blend_lerp_rgba_f32_avx512_bb16:
  vzeroupper
  ret
.L_mw_bloom_blend_lerp_rgba_f32_avx512_bb1:
  ret
.size mw_bloom_blend_lerp_rgba_f32_avx512, .-mw_bloom_blend_lerp_rgba_f32_avx512

.globl mw_bloom_expand_tap13_row_f32_avx512
.type mw_bloom_expand_tap13_row_f32_avx512, @function
mw_bloom_expand_tap13_row_f32_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 32
  mov r14, r8
  mov qword ptr [rsp + 8], rcx
  mov qword ptr [rsp + 16], rsi
  cmp r9, 4
  jb .L_mw_bloom_expand_tap13_row_f32_avx512_bb3
  cmp r14, 20
  jb .L_mw_bloom_expand_tap13_row_f32_avx512_bb3
  cmp r14, 65536
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb3
  mov r8, r14
  and r8, 3
  test r8, r8
  jne .L_mw_bloom_expand_tap13_row_f32_avx512_bb3
  mov rax, qword ptr [rsp + 16]
  cmp rax, 32
  jb .L_mw_bloom_expand_tap13_row_f32_avx512_bb3
  mov r8, r9
  shr r8, 1
  cmp r8, 2
  jb .L_mw_bloom_expand_tap13_row_f32_avx512_bb5
  cmp r8, 32768
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb5
  mov rcx, r8
  sub rcx, 2
  imul rcx, r14
  mov rbx, rcx
  mov rcx, r8
  sub rcx, 1
  imul rcx, r14
  mov rsi, r8
  imul rsi, r14
  mov r12, r8
  add r12, 1
  imul r12, r14
  and r9, 1
  test r9, r9
  je .L_mw_bloom_expand_tap13_row_f32_avx512_bb8
  mov r9, r8
  add r9, 2
  imul r9, r14
  mov rbx, r9
  mov r9, r8
  add r9, 1
  imul r9, r14
  mov rcx, r9
  mov r9, r8
  imul r9, r14
  mov rsi, r9
  sub r8, 1
  imul r8, r14
  mov r12, r8
.L_mw_bloom_expand_tap13_row_f32_avx512_bb8:
  mov r10, qword ptr [rsp + 8]
  cmp rbx, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 8]
  cmp rcx, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 8]
  cmp rsi, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb9
  mov r10, qword ptr [rsp + 8]
  cmp r12, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb9
  vbroadcastss zmm2, xmm0
  vbroadcastss zmm3, xmm1
  lea r9, [rip + bloom_avx512_rgb_mask]
  vpandd zmm2, zmm2, zmmword ptr [r9]
  lea r9, [rip + bloom_avx512_alpha_mask]
  vpandd zmm3, zmm3, zmmword ptr [r9]
  vpord zmm2, zmm2, zmm3
  lea r9, [rip + bloom_avx512_weights]
  xor r13d, r13d
  mov r8d, 16
  cmp r14, 32
  jb .L_mw_bloom_expand_tap13_row_f32_avx512_bb15
  mov rax, qword ptr [rsp + 8]
  cmp rax, 32
  jb .L_mw_bloom_expand_tap13_row_f32_avx512_bb15
  mov rax, qword ptr [rsp + 16]
  cmp rax, 32
  jb .L_mw_bloom_expand_tap13_row_f32_avx512_bb15
  mov r15, r14
  sub r15, 32
  mov rbp, qword ptr [rsp + 8]
  sub rbp, 32
  mov rax, qword ptr [rsp + 16]
  sub rax, 32
  mov qword ptr [rsp], rax
.L_mw_bloom_expand_tap13_row_f32_avx512_bb12:
  cmp r13, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb15
  cmp rbx, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb15
  cmp rcx, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb15
  cmp rsi, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb15
  cmp r12, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb15
  mov r10, qword ptr [rsp]
  cmp r8, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb15
  vbroadcastss zmm3, dword ptr [r9 + 4]
  vmulps zmm4, zmm3, zmmword ptr [rdx + rbx*4 + 32]
  vbroadcastss zmm3, dword ptr [r9 + 28]
  vfmadd231ps zmm4, zmm3, zmmword ptr [rdx + rcx*4 + 32]
  vbroadcastss zmm3, dword ptr [r9 + 36]
  vfmadd231ps zmm4, zmm3, zmmword ptr [rdx + rsi*4 + 32]
  vbroadcastss zmm3, dword ptr [r9 + 16]
  vfmadd231ps zmm4, zmm3, zmmword ptr [rdx + r12*4 + 32]
  vmovups zmm5, zmmword ptr [rdx + rcx*4 + 16]
  vmovups zmm6, zmmword ptr [rdx + rsi*4 + 16]
  vmovups zmm7, zmmword ptr [rdx + r12*4 + 16]
  vmovups zmm8, zmmword ptr [rdx + rcx*4 + 48]
  vmovups zmm9, zmmword ptr [rdx + rsi*4 + 48]
  vmovups zmm10, zmmword ptr [rdx + r12*4 + 48]
  vmovups zmm11, zmmword ptr [rdx + rbx*4 + 16]
  vaddps zmm11, zmm11, zmmword ptr [rdx + rcx*4]
  vbroadcastss zmm3, dword ptr [r9 + 4]
  vfmadd231ps zmm11, zmm3, zmmword ptr [rdx + rsi*4]
  vbroadcastss zmm3, dword ptr [r9 + 20]
  vfmadd231ps zmm11, zmm3, zmm5
  vbroadcastss zmm3, dword ptr [r9 + 28]
  vfmadd231ps zmm11, zmm3, zmm6
  vaddps zmm12, zmm7, zmm8
  vbroadcastss zmm3, dword ptr [r9 + 12]
  vfmadd231ps zmm11, zmm3, zmm12
  vbroadcastss zmm3, dword ptr [r9 + 16]
  vfmadd231ps zmm11, zmm3, zmm9
  vbroadcastss zmm3, dword ptr [r9]
  vfmadd231ps zmm11, zmm3, zmm10
  vaddps zmm11, zmm11, zmm4
  vbroadcastss zmm3, dword ptr [r9 + 64]
  vmulps zmm11, zmm11, zmm3
  vmovups zmm12, zmmword ptr [rdx + rbx*4 + 48]
  vaddps zmm12, zmm12, zmmword ptr [rdx + rcx*4 + 64]
  vbroadcastss zmm3, dword ptr [r9 + 4]
  vfmadd231ps zmm12, zmm3, zmmword ptr [rdx + rsi*4 + 64]
  vbroadcastss zmm3, dword ptr [r9 + 20]
  vfmadd231ps zmm12, zmm3, zmm8
  vbroadcastss zmm3, dword ptr [r9 + 28]
  vfmadd231ps zmm12, zmm3, zmm9
  vaddps zmm4, zmm4, zmm12
  vaddps zmm12, zmm10, zmm5
  vbroadcastss zmm3, dword ptr [r9 + 12]
  vfmadd231ps zmm4, zmm3, zmm12
  vbroadcastss zmm3, dword ptr [r9 + 16]
  vfmadd231ps zmm4, zmm3, zmm6
  vbroadcastss zmm3, dword ptr [r9]
  vfmadd231ps zmm4, zmm3, zmm7
  vbroadcastss zmm3, dword ptr [r9 + 64]
  vmulps zmm12, zmm4, zmm3
  vmovups xmm9, xmmword ptr [rdi + r8*4]
  vsubps xmm7, xmm11, xmm9
  vfmadd231ps xmm9, xmm7, xmm2
  vmovups xmmword ptr [rdi + r8*4], xmm9
  vmovups xmm9, xmmword ptr [rdi + r8*4 + 16]
  vsubps xmm8, xmm12, xmm9
  vfmadd231ps xmm9, xmm8, xmm2
  vmovups xmmword ptr [rdi + r8*4 + 16], xmm9
  vextracti128 xmm7, ymm11, 1
  vextracti128 xmm8, ymm12, 1
  vmovups xmm9, xmmword ptr [rdi + r8*4 + 32]
  vsubps xmm7, xmm7, xmm9
  vfmadd231ps xmm9, xmm7, xmm2
  vmovups xmmword ptr [rdi + r8*4 + 32], xmm9
  vmovups xmm9, xmmword ptr [rdi + r8*4 + 48]
  vsubps xmm8, xmm8, xmm9
  vfmadd231ps xmm9, xmm8, xmm2
  vmovups xmmword ptr [rdi + r8*4 + 48], xmm9
  vextracti64x4 ymm5, zmm11, 1
  vextracti64x4 ymm6, zmm12, 1
  vmovups xmm9, xmmword ptr [rdi + r8*4 + 64]
  vsubps xmm7, xmm5, xmm9
  vfmadd231ps xmm9, xmm7, xmm2
  vmovups xmmword ptr [rdi + r8*4 + 64], xmm9
  vmovups xmm9, xmmword ptr [rdi + r8*4 + 80]
  vsubps xmm8, xmm6, xmm9
  vfmadd231ps xmm9, xmm8, xmm2
  vmovups xmmword ptr [rdi + r8*4 + 80], xmm9
  vextracti128 xmm7, ymm5, 1
  vextracti128 xmm8, ymm6, 1
  vmovups xmm9, xmmword ptr [rdi + r8*4 + 96]
  vsubps xmm7, xmm7, xmm9
  vfmadd231ps xmm9, xmm7, xmm2
  vmovups xmmword ptr [rdi + r8*4 + 96], xmm9
  vmovups xmm9, xmmword ptr [rdi + r8*4 + 112]
  vsubps xmm8, xmm8, xmm9
  vfmadd231ps xmm9, xmm8, xmm2
  vmovups xmmword ptr [rdi + r8*4 + 112], xmm9
  add r13, 16
  add rbx, 16
  add rcx, 16
  add rsi, 16
  add r12, 16
  add r8, 32
  jmp .L_mw_bloom_expand_tap13_row_f32_avx512_bb12
.L_mw_bloom_expand_tap13_row_f32_avx512_bb15:
  mov rax, qword ptr [rsp + 8]
  cmp rax, 20
  jb .L_mw_bloom_expand_tap13_row_f32_avx512_pc209
  mov rax, qword ptr [rsp + 16]
  cmp rax, 8
  jae .L_mw_bloom_expand_tap13_row_f32_avx512_bb16
.L_mw_bloom_expand_tap13_row_f32_avx512_pc209:
  mov r10, r8
  mov r8, rcx
  mov rcx, rsi
  mov rsi, r10
  jmp .L_mw_bloom_expand_tap13_row_f32_avx512_bb20
.L_mw_bloom_expand_tap13_row_f32_avx512_bb16:
  sub r14, 20
  mov r15, qword ptr [rsp + 8]
  sub r15, 20
  mov rbp, qword ptr [rsp + 16]
  sub rbp, 8
  mov r10, r8
  mov r8, rcx
  mov rcx, rsi
  mov rsi, r10
.L_mw_bloom_expand_tap13_row_f32_avx512_bb17:
  cmp r13, r14
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb20
  cmp rbx, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb20
  cmp r8, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb20
  cmp rcx, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb20
  cmp r12, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb20
  cmp rsi, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx512_bb20
  vbroadcastss xmm3, dword ptr [r9 + 4]
  vmulps xmm4, xmm3, xmmword ptr [rdx + rbx*4 + 32]
  vbroadcastss xmm3, dword ptr [r9 + 28]
  vfmadd231ps xmm4, xmm3, xmmword ptr [rdx + r8*4 + 32]
  vbroadcastss xmm3, dword ptr [r9 + 36]
  vfmadd231ps xmm4, xmm3, xmmword ptr [rdx + rcx*4 + 32]
  vbroadcastss xmm3, dword ptr [r9 + 16]
  vfmadd231ps xmm4, xmm3, xmmword ptr [rdx + r12*4 + 32]
  vmovups xmm5, xmmword ptr [rdx + r8*4 + 16]
  vmovups xmm6, xmmword ptr [rdx + rcx*4 + 16]
  vmovups xmm7, xmmword ptr [rdx + r12*4 + 16]
  vmovups xmm8, xmmword ptr [rdx + r8*4 + 48]
  vmovups xmm9, xmmword ptr [rdx + rcx*4 + 48]
  vmovups xmm10, xmmword ptr [rdx + r12*4 + 48]
  vmovups xmm11, xmmword ptr [rdx + rbx*4 + 16]
  vaddps xmm11, xmm11, xmmword ptr [rdx + r8*4]
  vbroadcastss xmm3, dword ptr [r9 + 4]
  vfmadd231ps xmm11, xmm3, xmmword ptr [rdx + rcx*4]
  vbroadcastss xmm3, dword ptr [r9 + 20]
  vfmadd231ps xmm11, xmm3, xmm5
  vbroadcastss xmm3, dword ptr [r9 + 28]
  vfmadd231ps xmm11, xmm3, xmm6
  vaddps xmm12, xmm7, xmm8
  vbroadcastss xmm3, dword ptr [r9 + 12]
  vfmadd231ps xmm11, xmm3, xmm12
  vbroadcastss xmm3, dword ptr [r9 + 16]
  vfmadd231ps xmm11, xmm3, xmm9
  vbroadcastss xmm3, dword ptr [r9]
  vfmadd231ps xmm11, xmm3, xmm10
  vaddps xmm11, xmm11, xmm4
  vbroadcastss xmm3, dword ptr [r9 + 64]
  vmulps xmm11, xmm11, xmm3
  vmovups xmm12, xmmword ptr [rdx + rbx*4 + 48]
  vaddps xmm12, xmm12, xmmword ptr [rdx + r8*4 + 64]
  vbroadcastss xmm3, dword ptr [r9 + 4]
  vfmadd231ps xmm12, xmm3, xmmword ptr [rdx + rcx*4 + 64]
  vbroadcastss xmm3, dword ptr [r9 + 20]
  vfmadd231ps xmm12, xmm3, xmm8
  vbroadcastss xmm3, dword ptr [r9 + 28]
  vfmadd231ps xmm12, xmm3, xmm9
  vaddps xmm4, xmm4, xmm12
  vaddps xmm12, xmm10, xmm5
  vbroadcastss xmm3, dword ptr [r9 + 12]
  vfmadd231ps xmm4, xmm3, xmm12
  vbroadcastss xmm3, dword ptr [r9 + 16]
  vfmadd231ps xmm4, xmm3, xmm6
  vbroadcastss xmm3, dword ptr [r9]
  vfmadd231ps xmm4, xmm3, xmm7
  vbroadcastss xmm3, dword ptr [r9 + 64]
  vmulps xmm12, xmm4, xmm3
  vmovups xmm9, xmmword ptr [rdi + rsi*4]
  vsubps xmm7, xmm11, xmm9
  vfmadd231ps xmm9, xmm7, xmm2
  vmovups xmmword ptr [rdi + rsi*4], xmm9
  vmovups xmm9, xmmword ptr [rdi + rsi*4 + 16]
  vsubps xmm8, xmm12, xmm9
  vfmadd231ps xmm9, xmm8, xmm2
  vmovups xmmword ptr [rdi + rsi*4 + 16], xmm9
  add r13, 4
  add rbx, 4
  add r8, 4
  add rcx, 4
  add r12, 4
  add rsi, 8
  jmp .L_mw_bloom_expand_tap13_row_f32_avx512_bb17
.L_mw_bloom_expand_tap13_row_f32_avx512_bb20:
  vzeroupper
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_expand_tap13_row_f32_avx512_bb9:
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_expand_tap13_row_f32_avx512_bb5:
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_expand_tap13_row_f32_avx512_bb3:
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_expand_tap13_row_f32_avx512, .-mw_bloom_expand_tap13_row_f32_avx512

.section .note.GNU-stack,"",@progbits
