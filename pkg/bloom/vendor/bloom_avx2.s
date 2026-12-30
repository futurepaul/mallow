.intel_syntax noprefix
.section .rodata
.balign 32
bloom_avx2_rgb_mask:
  .byte 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0
  .byte 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0
.balign 32
bloom_avx2_alpha_mask:
  .byte 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255
  .byte 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255
.balign 32
bloom_avx2_weights:
  .byte 0, 0, 0, 64, 0, 0, 64, 64, 0, 0, 0, 65, 0, 0, 16, 65
  .byte 0, 0, 136, 65, 0, 0, 192, 65, 0, 0, 224, 65, 0, 0, 8, 66
  .byte 0, 0, 16, 66, 0, 0, 24, 66, 0, 0, 96, 66, 0, 0, 140, 66
  .byte 0, 0, 168, 66, 0, 0, 252, 66, 0, 0, 128, 59, 0, 0, 0, 59
  .byte 171, 170, 170, 59
.text

.globl mw_bloom_psf_h_b8_row_f32_avx2
.type mw_bloom_psf_h_b8_row_f32_avx2, @function
mw_bloom_psf_h_b8_row_f32_avx2:
  push rbx
  push r12
  cmp r8, 4
  jb .L_mw_bloom_psf_h_b8_row_f32_avx2_bb1
  cmp r9, r8
  jbe .L_mw_bloom_psf_h_b8_row_f32_avx2_bb1
  cmp r9, 268435456
  ja .L_mw_bloom_psf_h_b8_row_f32_avx2_bb1
  imul r8, r8, 4
  imul r12, r9, 4
  cmp r8, 16
  jb .L_mw_bloom_psf_h_b8_row_f32_avx2_bb5
  cmp r12, r8
  jbe .L_mw_bloom_psf_h_b8_row_f32_avx2_bb5
  cmp r12, rsi
  ja .L_mw_bloom_psf_h_b8_row_f32_avx2_bb5
  cmp rcx, 32
  jb .L_mw_bloom_psf_h_b8_row_f32_avx2_bb5
  mov r9, rcx
  sub r9, 16
  cmp r12, r9
  ja .L_mw_bloom_psf_h_b8_row_f32_avx2_bb7
  lea r9, [rip + bloom_avx2_weights]
  vbroadcastss ymm0, dword ptr [r9 + 8]
  vbroadcastss ymm1, dword ptr [r9 + 24]
  vbroadcastss ymm2, dword ptr [r9 + 40]
  vbroadcastss ymm3, dword ptr [r9 + 44]
  vbroadcastss ymm4, dword ptr [r9 + 56]
  mov r9, r8
  sub r9, 16
  cmp r12, 16
  jb .L_mw_bloom_psf_h_b8_row_f32_avx2_bb14
  cmp rcx, 48
  jb .L_mw_bloom_psf_h_b8_row_f32_avx2_bb14
  mov rsi, r12
  sub rsi, 16
  mov rbx, rcx
  sub rbx, 48
.L_mw_bloom_psf_h_b8_row_f32_avx2_bb11:
  cmp r8, rsi
  ja .L_mw_bloom_psf_h_b8_row_f32_avx2_bb14
  cmp r9, rbx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx2_bb14
  vmovups ymm5, ymmword ptr [rdx + r9*4]
  vaddps ymm5, ymm5, ymmword ptr [rdx + r9*4 + 128]
  vmovups ymm6, ymmword ptr [rdx + r9*4 + 16]
  vaddps ymm6, ymm6, ymmword ptr [rdx + r9*4 + 112]
  vfmadd231ps ymm5, ymm6, ymm0
  vmovups ymm7, ymmword ptr [rdx + r9*4 + 32]
  vaddps ymm7, ymm7, ymmword ptr [rdx + r9*4 + 96]
  vfmadd231ps ymm5, ymm7, ymm1
  vmovups ymm6, ymmword ptr [rdx + r9*4 + 48]
  vaddps ymm6, ymm6, ymmword ptr [rdx + r9*4 + 80]
  vfmadd231ps ymm5, ymm6, ymm2
  vfmadd231ps ymm5, ymm3, ymmword ptr [rdx + r9*4 + 64]
  vmulps ymm5, ymm5, ymm4
  vmovups ymmword ptr [rdi + r8*4], ymm5
  vmovups ymm8, ymmword ptr [rdx + r9*4 + 32]
  vaddps ymm8, ymm8, ymmword ptr [rdx + r9*4 + 160]
  vmovups ymm6, ymmword ptr [rdx + r9*4 + 48]
  vaddps ymm6, ymm6, ymmword ptr [rdx + r9*4 + 144]
  vfmadd231ps ymm8, ymm6, ymm0
  vmovups ymm7, ymmword ptr [rdx + r9*4 + 64]
  vaddps ymm7, ymm7, ymmword ptr [rdx + r9*4 + 128]
  vfmadd231ps ymm8, ymm7, ymm1
  vmovups ymm6, ymmword ptr [rdx + r9*4 + 80]
  vaddps ymm6, ymm6, ymmword ptr [rdx + r9*4 + 112]
  vfmadd231ps ymm8, ymm6, ymm2
  vfmadd231ps ymm8, ymm3, ymmword ptr [rdx + r9*4 + 96]
  vmulps ymm8, ymm8, ymm4
  vmovups ymmword ptr [rdi + r8*4 + 32], ymm8
  add r8, 16
  add r9, 16
  jmp .L_mw_bloom_psf_h_b8_row_f32_avx2_bb11
.L_mw_bloom_psf_h_b8_row_f32_avx2_bb14:
  cmp r12, 8
  jb .L_mw_bloom_psf_h_b8_row_f32_avx2_bb20
  cmp rcx, 40
  jb .L_mw_bloom_psf_h_b8_row_f32_avx2_bb20
  mov rsi, r12
  sub rsi, 8
  mov rbx, rcx
  sub rbx, 40
.L_mw_bloom_psf_h_b8_row_f32_avx2_bb17:
  cmp r8, rsi
  ja .L_mw_bloom_psf_h_b8_row_f32_avx2_bb20
  cmp r9, rbx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx2_bb20
  vmovups ymm5, ymmword ptr [rdx + r9*4]
  vaddps ymm5, ymm5, ymmword ptr [rdx + r9*4 + 128]
  vmovups ymm6, ymmword ptr [rdx + r9*4 + 16]
  vaddps ymm6, ymm6, ymmword ptr [rdx + r9*4 + 112]
  vfmadd231ps ymm5, ymm6, ymm0
  vmovups ymm7, ymmword ptr [rdx + r9*4 + 32]
  vaddps ymm7, ymm7, ymmword ptr [rdx + r9*4 + 96]
  vfmadd231ps ymm5, ymm7, ymm1
  vmovups ymm6, ymmword ptr [rdx + r9*4 + 48]
  vaddps ymm6, ymm6, ymmword ptr [rdx + r9*4 + 80]
  vfmadd231ps ymm5, ymm6, ymm2
  vfmadd231ps ymm5, ymm3, ymmword ptr [rdx + r9*4 + 64]
  vmulps ymm5, ymm5, ymm4
  vmovups ymmword ptr [rdi + r8*4], ymm5
  add r8, 8
  add r9, 8
  jmp .L_mw_bloom_psf_h_b8_row_f32_avx2_bb17
.L_mw_bloom_psf_h_b8_row_f32_avx2_bb20:
  cmp r12, 4
  jb .L_mw_bloom_psf_h_b8_row_f32_avx2_bb26
  cmp rcx, 36
  jb .L_mw_bloom_psf_h_b8_row_f32_avx2_bb26
  mov rsi, r12
  sub rsi, 4
  sub rcx, 36
.L_mw_bloom_psf_h_b8_row_f32_avx2_bb23:
  cmp r8, rsi
  ja .L_mw_bloom_psf_h_b8_row_f32_avx2_bb26
  cmp r9, rcx
  ja .L_mw_bloom_psf_h_b8_row_f32_avx2_bb26
  vmovups xmm5, xmmword ptr [rdx + r9*4]
  vaddps xmm5, xmm5, xmmword ptr [rdx + r9*4 + 128]
  vmovups xmm6, xmmword ptr [rdx + r9*4 + 16]
  vaddps xmm6, xmm6, xmmword ptr [rdx + r9*4 + 112]
  vfmadd231ps xmm5, xmm6, xmm0
  vmovups xmm7, xmmword ptr [rdx + r9*4 + 32]
  vaddps xmm7, xmm7, xmmword ptr [rdx + r9*4 + 96]
  vfmadd231ps xmm5, xmm7, xmm1
  vmovups xmm6, xmmword ptr [rdx + r9*4 + 48]
  vaddps xmm6, xmm6, xmmword ptr [rdx + r9*4 + 80]
  vfmadd231ps xmm5, xmm6, xmm2
  vfmadd231ps xmm5, xmm3, xmmword ptr [rdx + r9*4 + 64]
  vmulps xmm5, xmm5, xmm4
  vmovups xmmword ptr [rdi + r8*4], xmm5
  add r8, 4
  add r9, 4
  jmp .L_mw_bloom_psf_h_b8_row_f32_avx2_bb23
.L_mw_bloom_psf_h_b8_row_f32_avx2_bb26:
  vzeroupper
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_avx2_bb7:
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_avx2_bb5:
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_h_b8_row_f32_avx2_bb1:
  pop r12
  pop rbx
  ret
.size mw_bloom_psf_h_b8_row_f32_avx2, .-mw_bloom_psf_h_b8_row_f32_avx2

.globl mw_bloom_psf_v_b8_row_f32_avx2
.type mw_bloom_psf_v_b8_row_f32_avx2, @function
mw_bloom_psf_v_b8_row_f32_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 288
  mov qword ptr [rsp + 256], r8
  mov qword ptr [rsp + 264], rcx
  cmp r9, 4
  jb .L_mw_bloom_psf_v_b8_row_f32_avx2_bb1
  mov rax, qword ptr [rsp + 256]
  test rax, rax
  je .L_mw_bloom_psf_v_b8_row_f32_avx2_bb1
  mov rax, qword ptr [rsp + 256]
  cmp rax, rsi
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb1
  cmp r9, 65536
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb1
  mov rax, qword ptr [rsp + 256]
  cmp rax, 65536
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb1
  sub r9, 4
  mov r8, r9
  mov r10, qword ptr [rsp + 256]
  imul r8, r10
  mov rcx, r8
  mov r10, qword ptr [rsp + 256]
  add rcx, r10
  mov rsi, rcx
  mov r10, qword ptr [rsp + 256]
  add rsi, r10
  mov rbx, rsi
  mov r10, qword ptr [rsp + 256]
  add rbx, r10
  mov r12, rbx
  mov r10, qword ptr [rsp + 256]
  add r12, r10
  mov r13, r12
  mov r10, qword ptr [rsp + 256]
  add r13, r10
  mov r14, r13
  mov r10, qword ptr [rsp + 256]
  add r14, r10
  mov r15, r14
  mov r10, qword ptr [rsp + 256]
  add r15, r10
  mov rbp, r15
  mov r10, qword ptr [rsp + 256]
  add rbp, r10
  mov r10, qword ptr [rsp + 264]
  cmp r8, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 264]
  cmp rcx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 264]
  cmp rsi, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 264]
  cmp rbx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 264]
  cmp r12, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 264]
  cmp r13, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 264]
  cmp r14, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 264]
  cmp r15, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 264]
  cmp rbp, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb3
  lea r9, [rip + bloom_avx2_weights]
  vbroadcastss ymm0, dword ptr [r9 + 8]
  vbroadcastss ymm1, dword ptr [r9 + 24]
  vbroadcastss ymm2, dword ptr [r9 + 40]
  vbroadcastss ymm3, dword ptr [r9 + 44]
  vbroadcastss ymm4, dword ptr [r9 + 56]
  xor r9d, r9d
  mov rax, qword ptr [rsp + 256]
  cmp rax, 32
  jb .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov rax, qword ptr [rsp + 264]
  cmp rax, 32
  jb .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov rax, qword ptr [rsp + 256]
  sub rax, 32
  mov qword ptr [rsp + 272], rax
  mov rax, qword ptr [rsp + 264]
  sub rax, 32
  mov qword ptr [rsp + 280], rax
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb6:
  mov r10, qword ptr [rsp + 272]
  cmp r9, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 280]
  cmp r8, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 280]
  cmp rcx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 280]
  cmp rsi, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 280]
  cmp rbx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 280]
  cmp r12, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 280]
  cmp r13, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 280]
  cmp r14, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 280]
  cmp r15, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 280]
  cmp rbp, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb9
  vmovups ymm5, ymmword ptr [rdx + r8*4]
  vmovups ymm6, ymmword ptr [rdx + r8*4 + 32]
  vmovups ymm7, ymmword ptr [rdx + r8*4 + 64]
  vmovups ymm8, ymmword ptr [rdx + r8*4 + 96]
  vaddps ymm5, ymm5, ymmword ptr [rdx + rbp*4]
  vaddps ymm6, ymm6, ymmword ptr [rdx + rbp*4 + 32]
  vaddps ymm7, ymm7, ymmword ptr [rdx + rbp*4 + 64]
  vaddps ymm8, ymm8, ymmword ptr [rdx + rbp*4 + 96]
  vmovups ymm9, ymmword ptr [rdx + rcx*4]
  vmovups ymm10, ymmword ptr [rdx + rcx*4 + 32]
  vmovups ymm11, ymmword ptr [rdx + rcx*4 + 64]
  vmovups ymm12, ymmword ptr [rdx + rcx*4 + 96]
  vaddps ymm9, ymm9, ymmword ptr [rdx + r15*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r15*4 + 32]
  vaddps ymm11, ymm11, ymmword ptr [rdx + r15*4 + 64]
  vaddps ymm12, ymm12, ymmword ptr [rdx + r15*4 + 96]
  vfmadd231ps ymm5, ymm9, ymm0
  vfmadd231ps ymm6, ymm10, ymm0
  vfmadd231ps ymm7, ymm11, ymm0
  vfmadd231ps ymm8, ymm12, ymm0
  vmovups ymm9, ymmword ptr [rdx + rsi*4]
  vmovups ymm10, ymmword ptr [rdx + rsi*4 + 32]
  vmovups ymm11, ymmword ptr [rdx + rsi*4 + 64]
  vmovups ymm12, ymmword ptr [rdx + rsi*4 + 96]
  vaddps ymm9, ymm9, ymmword ptr [rdx + r14*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r14*4 + 32]
  vaddps ymm11, ymm11, ymmword ptr [rdx + r14*4 + 64]
  vaddps ymm12, ymm12, ymmword ptr [rdx + r14*4 + 96]
  vfmadd231ps ymm5, ymm9, ymm1
  vfmadd231ps ymm6, ymm10, ymm1
  vfmadd231ps ymm7, ymm11, ymm1
  vfmadd231ps ymm8, ymm12, ymm1
  vmovups ymm9, ymmword ptr [rdx + rbx*4]
  vmovups ymm10, ymmword ptr [rdx + rbx*4 + 32]
  vmovups ymm11, ymmword ptr [rdx + rbx*4 + 64]
  vmovups ymm12, ymmword ptr [rdx + rbx*4 + 96]
  vaddps ymm9, ymm9, ymmword ptr [rdx + r13*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r13*4 + 32]
  vaddps ymm11, ymm11, ymmword ptr [rdx + r13*4 + 64]
  vaddps ymm12, ymm12, ymmword ptr [rdx + r13*4 + 96]
  vfmadd231ps ymm5, ymm9, ymm2
  vfmadd231ps ymm6, ymm10, ymm2
  vfmadd231ps ymm7, ymm11, ymm2
  vfmadd231ps ymm8, ymm12, ymm2
  vfmadd231ps ymm5, ymm3, ymmword ptr [rdx + r12*4]
  vfmadd231ps ymm6, ymm3, ymmword ptr [rdx + r12*4 + 32]
  vfmadd231ps ymm7, ymm3, ymmword ptr [rdx + r12*4 + 64]
  vfmadd231ps ymm8, ymm3, ymmword ptr [rdx + r12*4 + 96]
  vmulps ymm5, ymm5, ymm4
  vmulps ymm6, ymm6, ymm4
  vmulps ymm7, ymm7, ymm4
  vmulps ymm8, ymm8, ymm4
  vmovups ymmword ptr [rdi + r9*4], ymm5
  vmovups ymmword ptr [rdi + r9*4 + 32], ymm6
  vmovups ymmword ptr [rdi + r9*4 + 64], ymm7
  vmovups ymmword ptr [rdi + r9*4 + 96], ymm8
  add r9, 32
  add r8, 32
  add rcx, 32
  add rsi, 32
  add rbx, 32
  add r12, 32
  add r13, 32
  add r14, 32
  add r15, 32
  add rbp, 32
  jmp .L_mw_bloom_psf_v_b8_row_f32_avx2_bb6
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb9:
  mov rax, qword ptr [rsp + 256]
  cmp rax, 8
  jb .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov rax, qword ptr [rsp + 264]
  cmp rax, 8
  jb .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov rax, qword ptr [rsp + 256]
  sub rax, 8
  mov qword ptr [rsp + 272], rax
  mov rax, qword ptr [rsp + 264]
  sub rax, 8
  mov qword ptr [rsp + 280], rax
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb11:
  mov r10, qword ptr [rsp + 272]
  cmp r9, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 280]
  cmp r8, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 280]
  cmp rcx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 280]
  cmp rsi, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 280]
  cmp rbx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 280]
  cmp r12, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 280]
  cmp r13, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 280]
  cmp r14, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 280]
  cmp r15, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 280]
  cmp rbp, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb14
  vmovups ymm5, ymmword ptr [rdx + r8*4]
  vaddps ymm5, ymm5, ymmword ptr [rdx + rbp*4]
  vmovups ymm9, ymmword ptr [rdx + rcx*4]
  vaddps ymm9, ymm9, ymmword ptr [rdx + r15*4]
  vfmadd231ps ymm5, ymm9, ymm0
  vmovups ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r14*4]
  vfmadd231ps ymm5, ymm10, ymm1
  vmovups ymm9, ymmword ptr [rdx + rbx*4]
  vaddps ymm9, ymm9, ymmword ptr [rdx + r13*4]
  vfmadd231ps ymm5, ymm9, ymm2
  vfmadd231ps ymm5, ymm3, ymmword ptr [rdx + r12*4]
  vmulps ymm5, ymm5, ymm4
  vmovups ymmword ptr [rdi + r9*4], ymm5
  add r9, 8
  add r8, 8
  add rcx, 8
  add rsi, 8
  add rbx, 8
  add r12, 8
  add r13, 8
  add r14, 8
  add r15, 8
  add rbp, 8
  jmp .L_mw_bloom_psf_v_b8_row_f32_avx2_bb11
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb14:
  mov rax, qword ptr [rsp + 256]
  cmp rax, 4
  jb .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov rax, qword ptr [rsp + 264]
  cmp rax, 4
  jb .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov rax, qword ptr [rsp + 256]
  sub rax, 4
  mov qword ptr [rsp + 272], rax
  mov rax, qword ptr [rsp + 264]
  sub rax, 4
  mov qword ptr [rsp + 280], rax
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb16:
  mov r10, qword ptr [rsp + 272]
  cmp r9, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 280]
  cmp r8, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 280]
  cmp rcx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 280]
  cmp rsi, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 280]
  cmp rbx, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 280]
  cmp r12, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 280]
  cmp r13, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 280]
  cmp r14, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 280]
  cmp r15, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 280]
  cmp rbp, r10
  ja .L_mw_bloom_psf_v_b8_row_f32_avx2_bb19
  vmovups xmm5, xmmword ptr [rdx + r8*4]
  vaddps xmm5, xmm5, xmmword ptr [rdx + rbp*4]
  vmovups xmm9, xmmword ptr [rdx + rcx*4]
  vaddps xmm9, xmm9, xmmword ptr [rdx + r15*4]
  vfmadd231ps xmm5, xmm9, xmm0
  vmovups xmm10, xmmword ptr [rdx + rsi*4]
  vaddps xmm10, xmm10, xmmword ptr [rdx + r14*4]
  vfmadd231ps xmm5, xmm10, xmm1
  vmovups xmm9, xmmword ptr [rdx + rbx*4]
  vaddps xmm9, xmm9, xmmword ptr [rdx + r13*4]
  vfmadd231ps xmm5, xmm9, xmm2
  vfmadd231ps xmm5, xmm3, xmmword ptr [rdx + r12*4]
  vmulps xmm5, xmm5, xmm4
  vmovups xmmword ptr [rdi + r9*4], xmm5
  add r9, 4
  add r8, 4
  add rcx, 4
  add rsi, 4
  add rbx, 4
  add r12, 4
  add r13, 4
  add r14, 4
  add r15, 4
  add rbp, 4
  jmp .L_mw_bloom_psf_v_b8_row_f32_avx2_bb16
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb19:
  vzeroupper
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb20:
  mov r10, qword ptr [rsp + 256]
  cmp r9, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 264]
  cmp r8, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 264]
  cmp rcx, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 264]
  cmp rsi, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 264]
  cmp rbx, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 264]
  cmp r12, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 264]
  cmp r13, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 264]
  cmp r14, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 264]
  cmp r15, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 264]
  cmp rbp, r10
  jae .L_mw_bloom_psf_v_b8_row_f32_avx2_bb22
  vmovss xmm14, dword ptr [rdx + r8*4]
  movq rax, xmm14
  mov qword ptr [rsp], rax
  vmovss xmm14, dword ptr [rdx + rbp*4]
  movq rax, xmm14
  mov qword ptr [rsp + 8], rax
  mov rax, qword ptr [rsp]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 8]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 16]
  mov qword ptr [rsp + 24], rax
  vmovss xmm14, dword ptr [rdx + rcx*4]
  movq rax, xmm14
  mov qword ptr [rsp + 32], rax
  vmovss xmm14, dword ptr [rdx + r15*4]
  movq rax, xmm14
  mov qword ptr [rsp + 40], rax
  mov rax, qword ptr [rsp + 32]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 40]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 48], rax
  mov eax, 1090519040
  mov qword ptr [rsp + 56], rax
  mov rax, qword ptr [rsp + 48]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 56]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 64], rax
  mov rax, qword ptr [rsp + 24]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 64]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 72], rax
  mov rax, qword ptr [rsp + 72]
  mov qword ptr [rsp + 80], rax
  vmovss xmm14, dword ptr [rdx + rsi*4]
  movq rax, xmm14
  mov qword ptr [rsp + 88], rax
  vmovss xmm14, dword ptr [rdx + r14*4]
  movq rax, xmm14
  mov qword ptr [rsp + 96], rax
  mov rax, qword ptr [rsp + 88]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 96]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 104], rax
  mov eax, 1105199104
  mov qword ptr [rsp + 112], rax
  mov rax, qword ptr [rsp + 104]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 112]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 120], rax
  mov rax, qword ptr [rsp + 80]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 120]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 128], rax
  mov rax, qword ptr [rsp + 128]
  mov qword ptr [rsp + 136], rax
  vmovss xmm14, dword ptr [rdx + rbx*4]
  movq rax, xmm14
  mov qword ptr [rsp + 144], rax
  vmovss xmm14, dword ptr [rdx + r13*4]
  movq rax, xmm14
  mov qword ptr [rsp + 152], rax
  mov rax, qword ptr [rsp + 144]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 152]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 160], rax
  mov eax, 1113587712
  mov qword ptr [rsp + 168], rax
  mov rax, qword ptr [rsp + 160]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 168]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 176], rax
  mov rax, qword ptr [rsp + 136]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 176]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 184], rax
  mov rax, qword ptr [rsp + 184]
  mov qword ptr [rsp + 192], rax
  vmovss xmm14, dword ptr [rdx + r12*4]
  movq rax, xmm14
  mov qword ptr [rsp + 200], rax
  mov eax, 1116471296
  mov qword ptr [rsp + 208], rax
  mov rax, qword ptr [rsp + 200]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 208]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 216], rax
  mov rax, qword ptr [rsp + 192]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 216]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 224], rax
  mov rax, qword ptr [rsp + 224]
  mov qword ptr [rsp + 232], rax
  mov eax, 998244352
  mov qword ptr [rsp + 240], rax
  mov rax, qword ptr [rsp + 232]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 240]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 248], rax
  mov rax, qword ptr [rsp + 248]
  movq xmm14, rax
  vmovss dword ptr [rdi + r9*4], xmm14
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
  jmp .L_mw_bloom_psf_v_b8_row_f32_avx2_bb20
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb22:
  add rsp, 288
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb3:
  add rsp, 288
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_v_b8_row_f32_avx2_bb1:
  add rsp, 288
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_psf_v_b8_row_f32_avx2, .-mw_bloom_psf_v_b8_row_f32_avx2

.globl mw_bloom_psf_reduce_v_b9_row_f32_avx2
.type mw_bloom_psf_reduce_v_b9_row_f32_avx2, @function
mw_bloom_psf_reduce_v_b9_row_f32_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 320
  mov qword ptr [rsp + 280], r8
  mov qword ptr [rsp + 288], rcx
  cmp r9, 2
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb1
  mov rax, qword ptr [rsp + 280]
  test rax, rax
  je .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb1
  mov rax, qword ptr [rsp + 280]
  cmp rax, rsi
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb1
  cmp r9, 32768
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb1
  mov rax, qword ptr [rsp + 280]
  cmp rax, 65536
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb1
  imul r9, r9, 2
  sub r9, 4
  mov r8, r9
  mov r10, qword ptr [rsp + 280]
  imul r8, r10
  mov rcx, r8
  mov r10, qword ptr [rsp + 280]
  add rcx, r10
  mov rsi, rcx
  mov r10, qword ptr [rsp + 280]
  add rsi, r10
  mov rbx, rsi
  mov r10, qword ptr [rsp + 280]
  add rbx, r10
  mov r12, rbx
  mov r10, qword ptr [rsp + 280]
  add r12, r10
  mov r13, r12
  mov r10, qword ptr [rsp + 280]
  add r13, r10
  mov r14, r13
  mov r10, qword ptr [rsp + 280]
  add r14, r10
  mov r15, r14
  mov r10, qword ptr [rsp + 280]
  add r15, r10
  mov rbp, r15
  mov r10, qword ptr [rsp + 280]
  add rbp, r10
  mov rax, rbp
  mov r10, qword ptr [rsp + 280]
  add rax, r10
  mov qword ptr [rsp + 272], rax
  mov r10, qword ptr [rsp + 288]
  cmp r8, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 288]
  cmp rcx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 288]
  cmp rsi, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 288]
  cmp rbx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 288]
  cmp r12, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 288]
  cmp r13, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 288]
  cmp r14, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 288]
  cmp r15, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  mov r10, qword ptr [rsp + 288]
  cmp rbp, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  mov rax, qword ptr [rsp + 272]
  mov r10, qword ptr [rsp + 288]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3
  lea r9, [rip + bloom_avx2_weights]
  vbroadcastss ymm0, dword ptr [r9 + 12]
  vbroadcastss ymm1, dword ptr [r9 + 32]
  vbroadcastss ymm2, dword ptr [r9 + 48]
  vbroadcastss ymm3, dword ptr [r9 + 52]
  vbroadcastss ymm4, dword ptr [r9 + 60]
  xor r9d, r9d
  mov rax, qword ptr [rsp + 280]
  cmp rax, 32
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov rax, qword ptr [rsp + 288]
  cmp rax, 32
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov rax, qword ptr [rsp + 280]
  sub rax, 32
  mov qword ptr [rsp + 296], rax
  mov rax, qword ptr [rsp + 288]
  sub rax, 32
  mov qword ptr [rsp + 304], rax
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb6:
  mov r10, qword ptr [rsp + 296]
  cmp r9, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 304]
  cmp r8, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 304]
  cmp rcx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 304]
  cmp rsi, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 304]
  cmp rbx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 304]
  cmp r12, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 304]
  cmp r13, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 304]
  cmp r14, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 304]
  cmp r15, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 304]
  cmp rbp, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  mov rax, qword ptr [rsp + 272]
  mov r10, qword ptr [rsp + 304]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9
  vmovups ymm5, ymmword ptr [rdx + r8*4]
  vmovups ymm6, ymmword ptr [rdx + r8*4 + 32]
  vmovups ymm7, ymmword ptr [rdx + r8*4 + 64]
  vmovups ymm8, ymmword ptr [rdx + r8*4 + 96]
  mov r11, qword ptr [rsp + 272]
  vaddps ymm5, ymm5, ymmword ptr [rdx + r11*4]
  mov r11, qword ptr [rsp + 272]
  vaddps ymm6, ymm6, ymmword ptr [rdx + r11*4 + 32]
  mov r11, qword ptr [rsp + 272]
  vaddps ymm7, ymm7, ymmword ptr [rdx + r11*4 + 64]
  mov r11, qword ptr [rsp + 272]
  vaddps ymm8, ymm8, ymmword ptr [rdx + r11*4 + 96]
  vmovups ymm9, ymmword ptr [rdx + rcx*4]
  vmovups ymm10, ymmword ptr [rdx + rcx*4 + 32]
  vmovups ymm11, ymmword ptr [rdx + rcx*4 + 64]
  vmovups ymm12, ymmword ptr [rdx + rcx*4 + 96]
  vaddps ymm9, ymm9, ymmword ptr [rdx + rbp*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rbp*4 + 32]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rbp*4 + 64]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rbp*4 + 96]
  vfmadd231ps ymm5, ymm9, ymm0
  vfmadd231ps ymm6, ymm10, ymm0
  vfmadd231ps ymm7, ymm11, ymm0
  vfmadd231ps ymm8, ymm12, ymm0
  vmovups ymm9, ymmword ptr [rdx + rsi*4]
  vmovups ymm10, ymmword ptr [rdx + rsi*4 + 32]
  vmovups ymm11, ymmword ptr [rdx + rsi*4 + 64]
  vmovups ymm12, ymmword ptr [rdx + rsi*4 + 96]
  vaddps ymm9, ymm9, ymmword ptr [rdx + r15*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r15*4 + 32]
  vaddps ymm11, ymm11, ymmword ptr [rdx + r15*4 + 64]
  vaddps ymm12, ymm12, ymmword ptr [rdx + r15*4 + 96]
  vfmadd231ps ymm5, ymm9, ymm1
  vfmadd231ps ymm6, ymm10, ymm1
  vfmadd231ps ymm7, ymm11, ymm1
  vfmadd231ps ymm8, ymm12, ymm1
  vmovups ymm9, ymmword ptr [rdx + rbx*4]
  vmovups ymm10, ymmword ptr [rdx + rbx*4 + 32]
  vmovups ymm11, ymmword ptr [rdx + rbx*4 + 64]
  vmovups ymm12, ymmword ptr [rdx + rbx*4 + 96]
  vaddps ymm9, ymm9, ymmword ptr [rdx + r14*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r14*4 + 32]
  vaddps ymm11, ymm11, ymmword ptr [rdx + r14*4 + 64]
  vaddps ymm12, ymm12, ymmword ptr [rdx + r14*4 + 96]
  vfmadd231ps ymm5, ymm9, ymm2
  vfmadd231ps ymm6, ymm10, ymm2
  vfmadd231ps ymm7, ymm11, ymm2
  vfmadd231ps ymm8, ymm12, ymm2
  vmovups ymm9, ymmword ptr [rdx + r12*4]
  vmovups ymm10, ymmword ptr [rdx + r12*4 + 32]
  vmovups ymm11, ymmword ptr [rdx + r12*4 + 64]
  vmovups ymm12, ymmword ptr [rdx + r12*4 + 96]
  vaddps ymm9, ymm9, ymmword ptr [rdx + r13*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r13*4 + 32]
  vaddps ymm11, ymm11, ymmword ptr [rdx + r13*4 + 64]
  vaddps ymm12, ymm12, ymmword ptr [rdx + r13*4 + 96]
  vfmadd231ps ymm5, ymm9, ymm3
  vfmadd231ps ymm6, ymm10, ymm3
  vfmadd231ps ymm7, ymm11, ymm3
  vfmadd231ps ymm8, ymm12, ymm3
  vmulps ymm5, ymm5, ymm4
  vmulps ymm6, ymm6, ymm4
  vmulps ymm7, ymm7, ymm4
  vmulps ymm8, ymm8, ymm4
  vmovups ymmword ptr [rdi + r9*4], ymm5
  vmovups ymmword ptr [rdi + r9*4 + 32], ymm6
  vmovups ymmword ptr [rdi + r9*4 + 64], ymm7
  vmovups ymmword ptr [rdi + r9*4 + 96], ymm8
  add r9, 32
  add r8, 32
  add rcx, 32
  add rsi, 32
  add rbx, 32
  add r12, 32
  add r13, 32
  add r14, 32
  add r15, 32
  add rbp, 32
  mov rax, qword ptr [rsp + 272]
  add rax, 32
  mov qword ptr [rsp + 272], rax
  jmp .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb6
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb9:
  mov rax, qword ptr [rsp + 280]
  cmp rax, 8
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov rax, qword ptr [rsp + 288]
  cmp rax, 8
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov rax, qword ptr [rsp + 280]
  sub rax, 8
  mov qword ptr [rsp + 296], rax
  mov rax, qword ptr [rsp + 288]
  sub rax, 8
  mov qword ptr [rsp + 304], rax
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb11:
  mov r10, qword ptr [rsp + 296]
  cmp r9, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 304]
  cmp r8, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 304]
  cmp rcx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 304]
  cmp rsi, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 304]
  cmp rbx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 304]
  cmp r12, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 304]
  cmp r13, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 304]
  cmp r14, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 304]
  cmp r15, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov r10, qword ptr [rsp + 304]
  cmp rbp, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  mov rax, qword ptr [rsp + 272]
  mov r10, qword ptr [rsp + 304]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14
  vmovups ymm5, ymmword ptr [rdx + r8*4]
  mov r11, qword ptr [rsp + 272]
  vaddps ymm5, ymm5, ymmword ptr [rdx + r11*4]
  vmovups ymm9, ymmword ptr [rdx + rcx*4]
  vaddps ymm9, ymm9, ymmword ptr [rdx + rbp*4]
  vfmadd231ps ymm5, ymm9, ymm0
  vmovups ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r15*4]
  vfmadd231ps ymm5, ymm10, ymm1
  vmovups ymm9, ymmword ptr [rdx + rbx*4]
  vaddps ymm9, ymm9, ymmword ptr [rdx + r14*4]
  vfmadd231ps ymm5, ymm9, ymm2
  vmovups ymm10, ymmword ptr [rdx + r12*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r13*4]
  vfmadd231ps ymm5, ymm10, ymm3
  vmulps ymm5, ymm5, ymm4
  vmovups ymmword ptr [rdi + r9*4], ymm5
  add r9, 8
  add r8, 8
  add rcx, 8
  add rsi, 8
  add rbx, 8
  add r12, 8
  add r13, 8
  add r14, 8
  add r15, 8
  add rbp, 8
  mov rax, qword ptr [rsp + 272]
  add rax, 8
  mov qword ptr [rsp + 272], rax
  jmp .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb11
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb14:
  mov rax, qword ptr [rsp + 280]
  cmp rax, 4
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov rax, qword ptr [rsp + 288]
  cmp rax, 4
  jb .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov rax, qword ptr [rsp + 280]
  sub rax, 4
  mov qword ptr [rsp + 296], rax
  mov rax, qword ptr [rsp + 288]
  sub rax, 4
  mov qword ptr [rsp + 304], rax
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb16:
  mov r10, qword ptr [rsp + 296]
  cmp r9, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 304]
  cmp r8, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 304]
  cmp rcx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 304]
  cmp rsi, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 304]
  cmp rbx, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 304]
  cmp r12, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 304]
  cmp r13, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 304]
  cmp r14, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 304]
  cmp r15, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov r10, qword ptr [rsp + 304]
  cmp rbp, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  mov rax, qword ptr [rsp + 272]
  mov r10, qword ptr [rsp + 304]
  cmp rax, r10
  ja .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19
  vmovups xmm5, xmmword ptr [rdx + r8*4]
  mov r11, qword ptr [rsp + 272]
  vaddps xmm5, xmm5, xmmword ptr [rdx + r11*4]
  vmovups xmm9, xmmword ptr [rdx + rcx*4]
  vaddps xmm9, xmm9, xmmword ptr [rdx + rbp*4]
  vfmadd231ps xmm5, xmm9, xmm0
  vmovups xmm10, xmmword ptr [rdx + rsi*4]
  vaddps xmm10, xmm10, xmmword ptr [rdx + r15*4]
  vfmadd231ps xmm5, xmm10, xmm1
  vmovups xmm9, xmmword ptr [rdx + rbx*4]
  vaddps xmm9, xmm9, xmmword ptr [rdx + r14*4]
  vfmadd231ps xmm5, xmm9, xmm2
  vmovups xmm10, xmmword ptr [rdx + r12*4]
  vaddps xmm10, xmm10, xmmword ptr [rdx + r13*4]
  vfmadd231ps xmm5, xmm10, xmm3
  vmulps xmm5, xmm5, xmm4
  vmovups xmmword ptr [rdi + r9*4], xmm5
  add r9, 4
  add r8, 4
  add rcx, 4
  add rsi, 4
  add rbx, 4
  add r12, 4
  add r13, 4
  add r14, 4
  add r15, 4
  add rbp, 4
  mov rax, qword ptr [rsp + 272]
  add rax, 4
  mov qword ptr [rsp + 272], rax
  jmp .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb16
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb19:
  vzeroupper
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb20:
  mov r10, qword ptr [rsp + 280]
  cmp r9, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 288]
  cmp r8, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 288]
  cmp rcx, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 288]
  cmp rsi, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 288]
  cmp rbx, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 288]
  cmp r12, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 288]
  cmp r13, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 288]
  cmp r14, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 288]
  cmp r15, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov r10, qword ptr [rsp + 288]
  cmp rbp, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  mov rax, qword ptr [rsp + 272]
  mov r10, qword ptr [rsp + 288]
  cmp rax, r10
  jae .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22
  vmovss xmm14, dword ptr [rdx + r8*4]
  movq rax, xmm14
  mov qword ptr [rsp], rax
  mov r11, qword ptr [rsp + 272]
  vmovss xmm14, dword ptr [rdx + r11*4]
  movq rax, xmm14
  mov qword ptr [rsp + 8], rax
  mov rax, qword ptr [rsp]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 8]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 16]
  mov qword ptr [rsp + 24], rax
  vmovss xmm14, dword ptr [rdx + rcx*4]
  movq rax, xmm14
  mov qword ptr [rsp + 32], rax
  vmovss xmm14, dword ptr [rdx + rbp*4]
  movq rax, xmm14
  mov qword ptr [rsp + 40], rax
  mov rax, qword ptr [rsp + 32]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 40]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 48], rax
  mov eax, 1091567616
  mov qword ptr [rsp + 56], rax
  mov rax, qword ptr [rsp + 48]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 56]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 64], rax
  mov rax, qword ptr [rsp + 24]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 64]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 72], rax
  mov rax, qword ptr [rsp + 72]
  mov qword ptr [rsp + 80], rax
  vmovss xmm14, dword ptr [rdx + rsi*4]
  movq rax, xmm14
  mov qword ptr [rsp + 88], rax
  vmovss xmm14, dword ptr [rdx + r15*4]
  movq rax, xmm14
  mov qword ptr [rsp + 96], rax
  mov rax, qword ptr [rsp + 88]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 96]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 104], rax
  mov eax, 1108344832
  mov qword ptr [rsp + 112], rax
  mov rax, qword ptr [rsp + 104]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 112]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 120], rax
  mov rax, qword ptr [rsp + 80]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 120]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 128], rax
  mov rax, qword ptr [rsp + 128]
  mov qword ptr [rsp + 136], rax
  vmovss xmm14, dword ptr [rdx + rbx*4]
  movq rax, xmm14
  mov qword ptr [rsp + 144], rax
  vmovss xmm14, dword ptr [rdx + r14*4]
  movq rax, xmm14
  mov qword ptr [rsp + 152], rax
  mov rax, qword ptr [rsp + 144]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 152]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 160], rax
  mov eax, 1118306304
  mov qword ptr [rsp + 168], rax
  mov rax, qword ptr [rsp + 160]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 168]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 176], rax
  mov rax, qword ptr [rsp + 136]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 176]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 184], rax
  mov rax, qword ptr [rsp + 184]
  mov qword ptr [rsp + 192], rax
  vmovss xmm14, dword ptr [rdx + r12*4]
  movq rax, xmm14
  mov qword ptr [rsp + 200], rax
  vmovss xmm14, dword ptr [rdx + r13*4]
  movq rax, xmm14
  mov qword ptr [rsp + 208], rax
  mov rax, qword ptr [rsp + 200]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 208]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 216], rax
  mov eax, 1123811328
  mov qword ptr [rsp + 224], rax
  mov rax, qword ptr [rsp + 216]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 224]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 232], rax
  mov rax, qword ptr [rsp + 192]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 232]
  movq xmm15, rax
  vaddss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 240], rax
  mov rax, qword ptr [rsp + 240]
  mov qword ptr [rsp + 248], rax
  mov eax, 989855744
  mov qword ptr [rsp + 256], rax
  mov rax, qword ptr [rsp + 248]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 256]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 264], rax
  mov rax, qword ptr [rsp + 264]
  movq xmm14, rax
  vmovss dword ptr [rdi + r9*4], xmm14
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
  mov rax, qword ptr [rsp + 272]
  add rax, 1
  mov qword ptr [rsp + 272], rax
  jmp .L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb20
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb22:
  add rsp, 320
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb3:
  add rsp, 320
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_psf_reduce_v_b9_row_f32_avx2_bb1:
  add rsp, 320
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_psf_reduce_v_b9_row_f32_avx2, .-mw_bloom_psf_reduce_v_b9_row_f32_avx2

.globl mw_bloom_blend_lerp_rgba_f32_avx2
.type mw_bloom_blend_lerp_rgba_f32_avx2, @function
mw_bloom_blend_lerp_rgba_f32_avx2:
  sub rsp, 32
  cmp rsi, rcx
  ja .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb1
  vbroadcastss ymm2, xmm0
  vbroadcastss ymm3, xmm1
  lea r9, [rip + bloom_avx2_rgb_mask]
  vpand ymm2, ymm2, ymmword ptr [r9]
  lea r9, [rip + bloom_avx2_alpha_mask]
  vpand ymm3, ymm3, ymmword ptr [r9]
  vpor ymm2, ymm2, ymm3
  xor r9d, r9d
  cmp rsi, 32
  jb .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb7
  mov r8, rsi
  sub r8, 32
  cmp r9, r8
  ja .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb7
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb5:
  vmovups ymm4, ymmword ptr [rdi + r9*4]
  vmovups ymm5, ymmword ptr [rdi + r9*4 + 32]
  vmovups ymm6, ymmword ptr [rdi + r9*4 + 64]
  vmovups ymm7, ymmword ptr [rdi + r9*4 + 96]
  vmovups ymm8, ymmword ptr [rdx + r9*4]
  vmovups ymm9, ymmword ptr [rdx + r9*4 + 32]
  vmovups ymm10, ymmword ptr [rdx + r9*4 + 64]
  vmovups ymm11, ymmword ptr [rdx + r9*4 + 96]
  vsubps ymm8, ymm8, ymm4
  vsubps ymm9, ymm9, ymm5
  vsubps ymm10, ymm10, ymm6
  vsubps ymm11, ymm11, ymm7
  vfmadd231ps ymm4, ymm8, ymm2
  vfmadd231ps ymm5, ymm9, ymm2
  vfmadd231ps ymm6, ymm10, ymm2
  vfmadd231ps ymm7, ymm11, ymm2
  vmovups ymmword ptr [rdi + r9*4], ymm4
  vmovups ymmword ptr [rdi + r9*4 + 32], ymm5
  vmovups ymmword ptr [rdi + r9*4 + 64], ymm6
  vmovups ymmword ptr [rdi + r9*4 + 96], ymm7
  add r9, 32
  cmp r9, r8
  jbe .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb5
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb7:
  cmp rsi, 8
  jb .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb12
  mov r8, rsi
  sub r8, 8
  cmp r9, r8
  ja .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb12
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb10:
  vmovups ymm4, ymmword ptr [rdi + r9*4]
  vmovups ymm8, ymmword ptr [rdx + r9*4]
  vsubps ymm8, ymm8, ymm4
  vfmadd231ps ymm4, ymm8, ymm2
  vmovups ymmword ptr [rdi + r9*4], ymm4
  add r9, 8
  cmp r9, r8
  jbe .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb10
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb12:
  cmp rsi, 4
  jb .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb16
  mov r8, rsi
  sub r8, 4
  cmp r9, r8
  ja .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb16
  vmovups xmm4, xmmword ptr [rdi + r9*4]
  vmovups xmm8, xmmword ptr [rdx + r9*4]
  vsubps xmm8, xmm8, xmm4
  vfmadd231ps xmm4, xmm8, xmm2
  vmovups xmmword ptr [rdi + r9*4], xmm4
  add r9, 4
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb16:
  vzeroupper
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb17:
  cmp r9, rsi
  jae .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb19
  mov r8, r9
  and r8, 3
  cmp r8, 3
  je .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb20
  vmovsd xmm12, xmm12, xmm0
  jmp .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb21
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb20:
  vmovsd xmm12, xmm12, xmm1
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb21:
  vmovss xmm14, dword ptr [rdi + r9*4]
  movq rax, xmm14
  mov qword ptr [rsp], rax
  mov rax, qword ptr [rsp]
  mov qword ptr [rsp + 8], rax
  vmovss xmm14, dword ptr [rdx + r9*4]
  movq rax, xmm14
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 16]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 8]
  movq xmm15, rax
  vsubss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 24], rax
  mov rax, qword ptr [rsp + 24]
  movq xmm14, rax
  vmulss xmm12, xmm14, xmm12
  mov rax, qword ptr [rsp + 8]
  movq xmm14, rax
  vaddss xmm12, xmm14, xmm12
  vmovss dword ptr [rdi + r9*4], xmm12
  add r9, 1
  jmp .L_mw_bloom_blend_lerp_rgba_f32_avx2_bb17
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb19:
  add rsp, 32
  ret
.L_mw_bloom_blend_lerp_rgba_f32_avx2_bb1:
  add rsp, 32
  ret
.size mw_bloom_blend_lerp_rgba_f32_avx2, .-mw_bloom_blend_lerp_rgba_f32_avx2

.globl mw_bloom_expand_tap13_row_f32_avx2
.type mw_bloom_expand_tap13_row_f32_avx2, @function
mw_bloom_expand_tap13_row_f32_avx2:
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
  jb .L_mw_bloom_expand_tap13_row_f32_avx2_bb3
  cmp r14, 20
  jb .L_mw_bloom_expand_tap13_row_f32_avx2_bb3
  cmp r14, 65536
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb3
  mov r8, r14
  and r8, 3
  test r8, r8
  jne .L_mw_bloom_expand_tap13_row_f32_avx2_bb3
  mov rax, qword ptr [rsp + 16]
  cmp rax, 32
  jb .L_mw_bloom_expand_tap13_row_f32_avx2_bb3
  mov r8, r9
  shr r8, 1
  cmp r8, 2
  jb .L_mw_bloom_expand_tap13_row_f32_avx2_bb5
  cmp r8, 32768
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb5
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
  je .L_mw_bloom_expand_tap13_row_f32_avx2_bb8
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
.L_mw_bloom_expand_tap13_row_f32_avx2_bb8:
  mov r10, qword ptr [rsp + 8]
  cmp rbx, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 8]
  cmp rcx, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 8]
  cmp rsi, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb9
  mov r10, qword ptr [rsp + 8]
  cmp r12, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb9
  vbroadcastss ymm2, xmm0
  vbroadcastss ymm3, xmm1
  lea r9, [rip + bloom_avx2_rgb_mask]
  vpand ymm2, ymm2, ymmword ptr [r9]
  lea r9, [rip + bloom_avx2_alpha_mask]
  vpand ymm3, ymm3, ymmword ptr [r9]
  vpor ymm2, ymm2, ymm3
  lea r9, [rip + bloom_avx2_weights]
  xor r13d, r13d
  mov r8d, 16
  cmp r14, 24
  jb .L_mw_bloom_expand_tap13_row_f32_avx2_bb15
  mov rax, qword ptr [rsp + 8]
  cmp rax, 24
  jb .L_mw_bloom_expand_tap13_row_f32_avx2_bb15
  mov rax, qword ptr [rsp + 16]
  cmp rax, 16
  jb .L_mw_bloom_expand_tap13_row_f32_avx2_bb15
  mov r15, r14
  sub r15, 24
  mov rbp, qword ptr [rsp + 8]
  sub rbp, 24
  mov rax, qword ptr [rsp + 16]
  sub rax, 16
  mov qword ptr [rsp], rax
.L_mw_bloom_expand_tap13_row_f32_avx2_bb12:
  cmp r13, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb15
  cmp rbx, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb15
  cmp rcx, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb15
  cmp rsi, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb15
  cmp r12, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb15
  mov r10, qword ptr [rsp]
  cmp r8, r10
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb15
  vbroadcastss ymm3, dword ptr [r9 + 4]
  vmulps ymm4, ymm3, ymmword ptr [rdx + rbx*4 + 32]
  vbroadcastss ymm3, dword ptr [r9 + 28]
  vfmadd231ps ymm4, ymm3, ymmword ptr [rdx + rcx*4 + 32]
  vbroadcastss ymm3, dword ptr [r9 + 36]
  vfmadd231ps ymm4, ymm3, ymmword ptr [rdx + rsi*4 + 32]
  vbroadcastss ymm3, dword ptr [r9 + 16]
  vfmadd231ps ymm4, ymm3, ymmword ptr [rdx + r12*4 + 32]
  vmovups ymm5, ymmword ptr [rdx + rcx*4 + 16]
  vmovups ymm6, ymmword ptr [rdx + rsi*4 + 16]
  vmovups ymm7, ymmword ptr [rdx + r12*4 + 16]
  vmovups ymm8, ymmword ptr [rdx + rcx*4 + 48]
  vmovups ymm9, ymmword ptr [rdx + rsi*4 + 48]
  vmovups ymm10, ymmword ptr [rdx + r12*4 + 48]
  vmovups ymm11, ymmword ptr [rdx + rbx*4 + 16]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rcx*4]
  vbroadcastss ymm3, dword ptr [r9 + 4]
  vfmadd231ps ymm11, ymm3, ymmword ptr [rdx + rsi*4]
  vbroadcastss ymm3, dword ptr [r9 + 20]
  vfmadd231ps ymm11, ymm3, ymm5
  vbroadcastss ymm3, dword ptr [r9 + 28]
  vfmadd231ps ymm11, ymm3, ymm6
  vaddps ymm12, ymm7, ymm8
  vbroadcastss ymm3, dword ptr [r9 + 12]
  vfmadd231ps ymm11, ymm3, ymm12
  vbroadcastss ymm3, dword ptr [r9 + 16]
  vfmadd231ps ymm11, ymm3, ymm9
  vbroadcastss ymm3, dword ptr [r9]
  vfmadd231ps ymm11, ymm3, ymm10
  vaddps ymm11, ymm11, ymm4
  vbroadcastss ymm3, dword ptr [r9 + 64]
  vmulps ymm11, ymm11, ymm3
  vmovups ymm12, ymmword ptr [rdx + rbx*4 + 48]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rcx*4 + 64]
  vbroadcastss ymm3, dword ptr [r9 + 4]
  vfmadd231ps ymm12, ymm3, ymmword ptr [rdx + rsi*4 + 64]
  vbroadcastss ymm3, dword ptr [r9 + 20]
  vfmadd231ps ymm12, ymm3, ymm8
  vbroadcastss ymm3, dword ptr [r9 + 28]
  vfmadd231ps ymm12, ymm3, ymm9
  vaddps ymm4, ymm4, ymm12
  vaddps ymm12, ymm10, ymm5
  vbroadcastss ymm3, dword ptr [r9 + 12]
  vfmadd231ps ymm4, ymm3, ymm12
  vbroadcastss ymm3, dword ptr [r9 + 16]
  vfmadd231ps ymm4, ymm3, ymm6
  vbroadcastss ymm3, dword ptr [r9]
  vfmadd231ps ymm4, ymm3, ymm7
  vbroadcastss ymm3, dword ptr [r9 + 64]
  vmulps ymm12, ymm4, ymm3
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
  add r13, 8
  add rbx, 8
  add rcx, 8
  add rsi, 8
  add r12, 8
  add r8, 16
  jmp .L_mw_bloom_expand_tap13_row_f32_avx2_bb12
.L_mw_bloom_expand_tap13_row_f32_avx2_bb15:
  mov rax, qword ptr [rsp + 8]
  cmp rax, 20
  jb .L_mw_bloom_expand_tap13_row_f32_avx2_pc189
  mov rax, qword ptr [rsp + 16]
  cmp rax, 8
  jae .L_mw_bloom_expand_tap13_row_f32_avx2_bb16
.L_mw_bloom_expand_tap13_row_f32_avx2_pc189:
  mov r10, r8
  mov r8, rcx
  mov rcx, rsi
  mov rsi, r10
  jmp .L_mw_bloom_expand_tap13_row_f32_avx2_bb20
.L_mw_bloom_expand_tap13_row_f32_avx2_bb16:
  sub r14, 20
  mov r15, qword ptr [rsp + 8]
  sub r15, 20
  mov rbp, qword ptr [rsp + 16]
  sub rbp, 8
  mov r10, r8
  mov r8, rcx
  mov rcx, rsi
  mov rsi, r10
.L_mw_bloom_expand_tap13_row_f32_avx2_bb17:
  cmp r13, r14
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb20
  cmp rbx, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb20
  cmp r8, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb20
  cmp rcx, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb20
  cmp r12, r15
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb20
  cmp rsi, rbp
  ja .L_mw_bloom_expand_tap13_row_f32_avx2_bb20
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
  jmp .L_mw_bloom_expand_tap13_row_f32_avx2_bb17
.L_mw_bloom_expand_tap13_row_f32_avx2_bb20:
  vzeroupper
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_expand_tap13_row_f32_avx2_bb9:
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_expand_tap13_row_f32_avx2_bb5:
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_bloom_expand_tap13_row_f32_avx2_bb3:
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_bloom_expand_tap13_row_f32_avx2, .-mw_bloom_expand_tap13_row_f32_avx2

.section .note.GNU-stack,"",@progbits
