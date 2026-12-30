.intel_syntax noprefix
.text

.globl mw_blur_h_mid_rgba_f32_avx2
.type mw_blur_h_mid_rgba_f32_avx2, @function
mw_blur_h_mid_rgba_f32_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  mov r12, qword ptr [rsp + 72]
  mov rax, qword ptr [rsp + 56]
  mov r10, qword ptr [rsp + 64]
  cmp rax, r10
  jae .L_mw_blur_h_mid_rgba_f32_avx2_bb4
  cmp r9, 1
  jb .L_mw_blur_h_mid_rgba_f32_avx2_bb4
  cmp r12, r9
  jae .L_mw_blur_h_mid_rgba_f32_avx2_bb4
  mov rax, qword ptr [rsp + 56]
  cmp rax, r12
  jb .L_mw_blur_h_mid_rgba_f32_avx2_bb4
  mov rax, qword ptr [rsp + 64]
  cmp rax, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb6
  cmp r12, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb6
  mov rax, qword ptr [rsp + 56]
  imul r13, rax, 4
  mov rax, qword ptr [rsp + 64]
  imul rbp, rax, 4
  imul r9, r12, 4
  cmp r13, r9
  jb .L_mw_blur_h_mid_rgba_f32_avx2_bb10
  cmp rbp, rsi
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb10
  cmp rcx, r9
  jb .L_mw_blur_h_mid_rgba_f32_avx2_bb10
  mov rax, rcx
  sub rax, r9
  mov r9, rax
  cmp rbp, r9
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb12
  vbroadcastss ymm0, dword ptr [r8]
  cmp rbp, 64
  jae .L_mw_blur_h_mid_rgba_f32_avx2_bb14
  mov r14, r13
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb26
.L_mw_blur_h_mid_rgba_f32_avx2_bb14:
  cmp rcx, 64
  jae .L_mw_blur_h_mid_rgba_f32_avx2_bb15
  mov r14, r13
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb26
.L_mw_blur_h_mid_rgba_f32_avx2_bb15:
  mov r15, rbp
  sub r15, 64
  mov r14, rcx
  sub r14, 64
.L_mw_blur_h_mid_rgba_f32_avx2_bb16:
  cmp r13, r15
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb18
  vmulps ymm1, ymm0, ymmword ptr [rdx + r13*4]
  vmulps ymm2, ymm0, ymmword ptr [rdx + r13*4 + 32]
  vmulps ymm3, ymm0, ymmword ptr [rdx + r13*4 + 64]
  vmulps ymm4, ymm0, ymmword ptr [rdx + r13*4 + 96]
  vmulps ymm5, ymm0, ymmword ptr [rdx + r13*4 + 128]
  vmulps ymm6, ymm0, ymmword ptr [rdx + r13*4 + 160]
  vmulps ymm7, ymm0, ymmword ptr [rdx + r13*4 + 192]
  vmulps ymm8, ymm0, ymmword ptr [rdx + r13*4 + 224]
  mov ebx, 1
  mov r9, r13
  mov rsi, r13
.L_mw_blur_h_mid_rgba_f32_avx2_bb19:
  cmp rbx, r12
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb21
  sub r9, 4
  cmp r9, r14
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb21
  add rsi, 4
  cmp rsi, r14
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb21
  vbroadcastss ymm9, dword ptr [r8 + rbx*4]
  vmovups ymm10, ymmword ptr [rdx + r9*4]
  vmovups ymm11, ymmword ptr [rdx + r9*4 + 32]
  vmovups ymm12, ymmword ptr [rdx + r9*4 + 64]
  vmovups ymm13, ymmword ptr [rdx + r9*4 + 96]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rsi*4 + 32]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rsi*4 + 64]
  vaddps ymm13, ymm13, ymmword ptr [rdx + rsi*4 + 96]
  vmulps ymm10, ymm10, ymm9
  vmulps ymm11, ymm11, ymm9
  vmulps ymm12, ymm12, ymm9
  vmulps ymm13, ymm13, ymm9
  vaddps ymm1, ymm1, ymm10
  vaddps ymm2, ymm2, ymm11
  vaddps ymm3, ymm3, ymm12
  vaddps ymm4, ymm4, ymm13
  vmovups ymm10, ymmword ptr [rdx + r9*4 + 128]
  vmovups ymm11, ymmword ptr [rdx + r9*4 + 160]
  vmovups ymm12, ymmword ptr [rdx + r9*4 + 192]
  vmovups ymm13, ymmword ptr [rdx + r9*4 + 224]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rsi*4 + 128]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rsi*4 + 160]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rsi*4 + 192]
  vaddps ymm13, ymm13, ymmword ptr [rdx + rsi*4 + 224]
  vmulps ymm10, ymm10, ymm9
  vmulps ymm11, ymm11, ymm9
  vmulps ymm12, ymm12, ymm9
  vmulps ymm13, ymm13, ymm9
  vaddps ymm5, ymm5, ymm10
  vaddps ymm6, ymm6, ymm11
  vaddps ymm7, ymm7, ymm12
  vaddps ymm8, ymm8, ymm13
  add rbx, 1
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb19
.L_mw_blur_h_mid_rgba_f32_avx2_bb21:
  vmovups ymmword ptr [rdi + r13*4], ymm1
  vmovups ymmword ptr [rdi + r13*4 + 32], ymm2
  vmovups ymmword ptr [rdi + r13*4 + 64], ymm3
  vmovups ymmword ptr [rdi + r13*4 + 96], ymm4
  vmovups ymmword ptr [rdi + r13*4 + 128], ymm5
  vmovups ymmword ptr [rdi + r13*4 + 160], ymm6
  vmovups ymmword ptr [rdi + r13*4 + 192], ymm7
  vmovups ymmword ptr [rdi + r13*4 + 224], ymm8
  add r13, 64
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb16
.L_mw_blur_h_mid_rgba_f32_avx2_bb18:
  mov r14, r13
.L_mw_blur_h_mid_rgba_f32_avx2_bb26:
  cmp rbp, 8
  jae .L_mw_blur_h_mid_rgba_f32_avx2_bb27
  mov r13, r14
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb39
.L_mw_blur_h_mid_rgba_f32_avx2_bb27:
  cmp rcx, 8
  jae .L_mw_blur_h_mid_rgba_f32_avx2_bb28
  mov r13, r14
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb39
.L_mw_blur_h_mid_rgba_f32_avx2_bb28:
  mov r15, rbp
  sub r15, 8
  mov r13, rcx
  sub r13, 8
.L_mw_blur_h_mid_rgba_f32_avx2_bb29:
  cmp r14, r15
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb31
  vmulps ymm1, ymm0, ymmword ptr [rdx + r14*4]
  mov r9d, 1
  mov rsi, r14
  mov rbx, r14
.L_mw_blur_h_mid_rgba_f32_avx2_bb32:
  cmp r9, r12
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb34
  sub rsi, 4
  cmp rsi, r13
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb34
  add rbx, 4
  cmp rbx, r13
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb34
  vbroadcastss ymm9, dword ptr [r8 + r9*4]
  vmovups ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rbx*4]
  vmulps ymm10, ymm10, ymm9
  vaddps ymm1, ymm1, ymm10
  add r9, 1
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb32
.L_mw_blur_h_mid_rgba_f32_avx2_bb34:
  vmovups ymmword ptr [rdi + r14*4], ymm1
  add r14, 8
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb29
.L_mw_blur_h_mid_rgba_f32_avx2_bb31:
  mov r13, r14
.L_mw_blur_h_mid_rgba_f32_avx2_bb39:
  cmp rbp, 4
  jb .L_mw_blur_h_mid_rgba_f32_avx2_bb52
  cmp rcx, 4
  jb .L_mw_blur_h_mid_rgba_f32_avx2_bb52
  mov r14, rbp
  sub r14, 4
  mov rbx, rcx
  sub rbx, 4
.L_mw_blur_h_mid_rgba_f32_avx2_bb42:
  cmp r13, r14
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb52
  vmulps xmm1, xmm0, xmmword ptr [rdx + r13*4]
  mov r9d, 1
  mov rcx, r13
  mov rsi, r13
.L_mw_blur_h_mid_rgba_f32_avx2_bb45:
  cmp r9, r12
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb47
  sub rcx, 4
  cmp rcx, rbx
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb47
  add rsi, 4
  cmp rsi, rbx
  ja .L_mw_blur_h_mid_rgba_f32_avx2_bb47
  vbroadcastss xmm9, dword ptr [r8 + r9*4]
  vmovups xmm10, xmmword ptr [rdx + rcx*4]
  vaddps xmm10, xmm10, xmmword ptr [rdx + rsi*4]
  vmulps xmm10, xmm10, xmm9
  vaddps xmm1, xmm1, xmm10
  add r9, 1
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb45
.L_mw_blur_h_mid_rgba_f32_avx2_bb47:
  vmovups xmmword ptr [rdi + r13*4], xmm1
  add r13, 4
  jmp .L_mw_blur_h_mid_rgba_f32_avx2_bb42
.L_mw_blur_h_mid_rgba_f32_avx2_bb52:
  vzeroupper
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx2_bb12:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx2_bb10:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx2_bb6:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_avx2_bb4:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_h_mid_rgba_f32_avx2, .-mw_blur_h_mid_rgba_f32_avx2

.globl mw_blur_h_mid_rgba_f32_fma_avx2
.type mw_blur_h_mid_rgba_f32_fma_avx2, @function
mw_blur_h_mid_rgba_f32_fma_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  mov r12, qword ptr [rsp + 72]
  mov rax, qword ptr [rsp + 56]
  mov r10, qword ptr [rsp + 64]
  cmp rax, r10
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb4
  cmp r9, 1
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb4
  cmp r12, r9
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb4
  mov rax, qword ptr [rsp + 56]
  cmp rax, r12
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb4
  mov rax, qword ptr [rsp + 64]
  cmp rax, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb6
  cmp r12, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb6
  mov rax, qword ptr [rsp + 56]
  imul r13, rax, 4
  mov rax, qword ptr [rsp + 64]
  imul rbp, rax, 4
  imul r9, r12, 4
  cmp r13, r9
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb10
  cmp rbp, rsi
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb10
  cmp rcx, r9
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb10
  mov rax, rcx
  sub rax, r9
  mov r9, rax
  cmp rbp, r9
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb12
  vbroadcastss ymm0, dword ptr [r8]
  cmp rbp, 64
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb14
  mov r14, r13
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb26
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb14:
  cmp rcx, 64
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb15
  mov r14, r13
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb26
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb15:
  mov r15, rbp
  sub r15, 64
  mov r14, rcx
  sub r14, 64
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb16:
  cmp r13, r15
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb18
  vmulps ymm1, ymm0, ymmword ptr [rdx + r13*4]
  vmulps ymm2, ymm0, ymmword ptr [rdx + r13*4 + 32]
  vmulps ymm3, ymm0, ymmword ptr [rdx + r13*4 + 64]
  vmulps ymm4, ymm0, ymmword ptr [rdx + r13*4 + 96]
  vmulps ymm5, ymm0, ymmword ptr [rdx + r13*4 + 128]
  vmulps ymm6, ymm0, ymmword ptr [rdx + r13*4 + 160]
  vmulps ymm7, ymm0, ymmword ptr [rdx + r13*4 + 192]
  vmulps ymm8, ymm0, ymmword ptr [rdx + r13*4 + 224]
  mov ebx, 1
  mov r9, r13
  mov rsi, r13
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb19:
  cmp rbx, r12
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb21
  sub r9, 4
  cmp r9, r14
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb21
  add rsi, 4
  cmp rsi, r14
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb21
  vbroadcastss ymm9, dword ptr [r8 + rbx*4]
  vmovups ymm10, ymmword ptr [rdx + r9*4]
  vmovups ymm11, ymmword ptr [rdx + r9*4 + 32]
  vmovups ymm12, ymmword ptr [rdx + r9*4 + 64]
  vmovups ymm13, ymmword ptr [rdx + r9*4 + 96]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rsi*4 + 32]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rsi*4 + 64]
  vaddps ymm13, ymm13, ymmword ptr [rdx + rsi*4 + 96]
  vfmadd231ps ymm1, ymm10, ymm9
  vfmadd231ps ymm2, ymm11, ymm9
  vfmadd231ps ymm3, ymm12, ymm9
  vfmadd231ps ymm4, ymm13, ymm9
  vmovups ymm10, ymmword ptr [rdx + r9*4 + 128]
  vmovups ymm11, ymmword ptr [rdx + r9*4 + 160]
  vmovups ymm12, ymmword ptr [rdx + r9*4 + 192]
  vmovups ymm13, ymmword ptr [rdx + r9*4 + 224]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rsi*4 + 128]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rsi*4 + 160]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rsi*4 + 192]
  vaddps ymm13, ymm13, ymmword ptr [rdx + rsi*4 + 224]
  vfmadd231ps ymm5, ymm10, ymm9
  vfmadd231ps ymm6, ymm11, ymm9
  vfmadd231ps ymm7, ymm12, ymm9
  vfmadd231ps ymm8, ymm13, ymm9
  add rbx, 1
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb19
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb21:
  vmovups ymmword ptr [rdi + r13*4], ymm1
  vmovups ymmword ptr [rdi + r13*4 + 32], ymm2
  vmovups ymmword ptr [rdi + r13*4 + 64], ymm3
  vmovups ymmword ptr [rdi + r13*4 + 96], ymm4
  vmovups ymmword ptr [rdi + r13*4 + 128], ymm5
  vmovups ymmword ptr [rdi + r13*4 + 160], ymm6
  vmovups ymmword ptr [rdi + r13*4 + 192], ymm7
  vmovups ymmword ptr [rdi + r13*4 + 224], ymm8
  add r13, 64
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb16
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb18:
  mov r14, r13
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb26:
  cmp rbp, 8
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb27
  mov r13, r14
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb39
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb27:
  cmp rcx, 8
  jae .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb28
  mov r13, r14
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb39
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb28:
  mov r15, rbp
  sub r15, 8
  mov r13, rcx
  sub r13, 8
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb29:
  cmp r14, r15
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb31
  vmulps ymm1, ymm0, ymmword ptr [rdx + r14*4]
  mov r9d, 1
  mov rsi, r14
  mov rbx, r14
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb32:
  cmp r9, r12
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb34
  sub rsi, 4
  cmp rsi, r13
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb34
  add rbx, 4
  cmp rbx, r13
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb34
  vbroadcastss ymm9, dword ptr [r8 + r9*4]
  vmovups ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rbx*4]
  vfmadd231ps ymm1, ymm10, ymm9
  add r9, 1
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb32
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb34:
  vmovups ymmword ptr [rdi + r14*4], ymm1
  add r14, 8
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb29
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb31:
  mov r13, r14
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb39:
  cmp rbp, 4
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb52
  cmp rcx, 4
  jb .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb52
  mov r14, rbp
  sub r14, 4
  mov rbx, rcx
  sub rbx, 4
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb42:
  cmp r13, r14
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb52
  vmulps xmm1, xmm0, xmmword ptr [rdx + r13*4]
  mov r9d, 1
  mov rcx, r13
  mov rsi, r13
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb45:
  cmp r9, r12
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb47
  sub rcx, 4
  cmp rcx, rbx
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb47
  add rsi, 4
  cmp rsi, rbx
  ja .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb47
  vbroadcastss xmm9, dword ptr [r8 + r9*4]
  vmovups xmm10, xmmword ptr [rdx + rcx*4]
  vaddps xmm10, xmm10, xmmword ptr [rdx + rsi*4]
  vfmadd231ps xmm1, xmm10, xmm9
  add r9, 1
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb45
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb47:
  vmovups xmmword ptr [rdi + r13*4], xmm1
  add r13, 4
  jmp .L_mw_blur_h_mid_rgba_f32_fma_avx2_bb42
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb52:
  vzeroupper
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb12:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb10:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb6:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_fma_avx2_bb4:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_h_mid_rgba_f32_fma_avx2, .-mw_blur_h_mid_rgba_f32_fma_avx2

.globl mw_blur_v_mid_rgba_f32_avx2
.type mw_blur_v_mid_rgba_f32_avx2, @function
mw_blur_v_mid_rgba_f32_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  mov rbx, qword ptr [rsp + 72]
  mov r13, qword ptr [rsp + 104]
  mov rax, qword ptr [rsp + 88]
  mov r10, qword ptr [rsp + 96]
  cmp rax, r10
  jae .L_mw_blur_v_mid_rgba_f32_avx2_bb4
  cmp r9, 1
  jb .L_mw_blur_v_mid_rgba_f32_avx2_bb4
  cmp r13, r9
  jae .L_mw_blur_v_mid_rgba_f32_avx2_bb4
  mov rax, qword ptr [rsp + 80]
  cmp rax, r13
  jb .L_mw_blur_v_mid_rgba_f32_avx2_bb4
  test rbx, rbx
  je .L_mw_blur_v_mid_rgba_f32_avx2_bb6
  cmp rbx, 1073741824
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb6
  mov rax, qword ptr [rsp + 96]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb6
  mov rax, qword ptr [rsp + 80]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb6
  cmp r13, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb6
  mov rax, qword ptr [rsp + 88]
  imul r9, rax, 4
  mov r15, r9
  mov rax, qword ptr [rsp + 96]
  imul r9, rax, 4
  cmp r9, rbx
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb8
  mov r12, qword ptr [rsp + 80]
  imul r12, rbx
  mov r14, qword ptr [rsp + 80]
  add r14, r13
  imul r14, rbx
  add r15, r12
  mov rax, r12
  add rax, r9
  mov qword ptr [rsp], rax
  mov r10, qword ptr [rsp]
  cmp r15, r10
  jae .L_mw_blur_v_mid_rgba_f32_avx2_bb13
  mov rax, qword ptr [rsp]
  cmp rax, rsi
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb13
  mov rax, qword ptr [rsp]
  cmp rax, rcx
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb13
  cmp r14, rcx
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb13
  mov rsi, rcx
  sub rsi, r14
  cmp rsi, r9
  jb .L_mw_blur_v_mid_rgba_f32_avx2_bb15
  vbroadcastss ymm0, dword ptr [r8]
  mov r14, r15
  mov rax, qword ptr [rsp]
  cmp rax, 64
  jae .L_mw_blur_v_mid_rgba_f32_avx2_bb17
  mov r15, r14
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb29
.L_mw_blur_v_mid_rgba_f32_avx2_bb17:
  cmp rcx, 64
  jae .L_mw_blur_v_mid_rgba_f32_avx2_bb18
  mov r15, r14
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb29
.L_mw_blur_v_mid_rgba_f32_avx2_bb18:
  mov rbp, qword ptr [rsp]
  sub rbp, 64
  mov r15, rcx
  sub r15, 64
.L_mw_blur_v_mid_rgba_f32_avx2_bb19:
  cmp r14, rbp
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb21
  vmulps ymm1, ymm0, ymmword ptr [rdx + r14*4]
  vmulps ymm2, ymm0, ymmword ptr [rdx + r14*4 + 32]
  vmulps ymm3, ymm0, ymmword ptr [rdx + r14*4 + 64]
  vmulps ymm4, ymm0, ymmword ptr [rdx + r14*4 + 96]
  vmulps ymm5, ymm0, ymmword ptr [rdx + r14*4 + 128]
  vmulps ymm6, ymm0, ymmword ptr [rdx + r14*4 + 160]
  vmulps ymm7, ymm0, ymmword ptr [rdx + r14*4 + 192]
  vmulps ymm8, ymm0, ymmword ptr [rdx + r14*4 + 224]
  mov r12d, 1
  mov r9, r14
  mov rsi, r14
.L_mw_blur_v_mid_rgba_f32_avx2_bb22:
  cmp r12, r13
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb24
  sub r9, rbx
  cmp r9, r15
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb24
  add rsi, rbx
  cmp rsi, r15
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb24
  vbroadcastss ymm9, dword ptr [r8 + r12*4]
  vmovups ymm10, ymmword ptr [rdx + r9*4]
  vmovups ymm11, ymmword ptr [rdx + r9*4 + 32]
  vmovups ymm12, ymmword ptr [rdx + r9*4 + 64]
  vmovups ymm13, ymmword ptr [rdx + r9*4 + 96]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rsi*4 + 32]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rsi*4 + 64]
  vaddps ymm13, ymm13, ymmword ptr [rdx + rsi*4 + 96]
  vmulps ymm10, ymm10, ymm9
  vmulps ymm11, ymm11, ymm9
  vmulps ymm12, ymm12, ymm9
  vmulps ymm13, ymm13, ymm9
  vaddps ymm1, ymm1, ymm10
  vaddps ymm2, ymm2, ymm11
  vaddps ymm3, ymm3, ymm12
  vaddps ymm4, ymm4, ymm13
  vmovups ymm10, ymmword ptr [rdx + r9*4 + 128]
  vmovups ymm11, ymmword ptr [rdx + r9*4 + 160]
  vmovups ymm12, ymmword ptr [rdx + r9*4 + 192]
  vmovups ymm13, ymmword ptr [rdx + r9*4 + 224]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rsi*4 + 128]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rsi*4 + 160]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rsi*4 + 192]
  vaddps ymm13, ymm13, ymmword ptr [rdx + rsi*4 + 224]
  vmulps ymm10, ymm10, ymm9
  vmulps ymm11, ymm11, ymm9
  vmulps ymm12, ymm12, ymm9
  vmulps ymm13, ymm13, ymm9
  vaddps ymm5, ymm5, ymm10
  vaddps ymm6, ymm6, ymm11
  vaddps ymm7, ymm7, ymm12
  vaddps ymm8, ymm8, ymm13
  add r12, 1
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb22
.L_mw_blur_v_mid_rgba_f32_avx2_bb24:
  vmovups ymmword ptr [rdi + r14*4], ymm1
  vmovups ymmword ptr [rdi + r14*4 + 32], ymm2
  vmovups ymmword ptr [rdi + r14*4 + 64], ymm3
  vmovups ymmword ptr [rdi + r14*4 + 96], ymm4
  vmovups ymmword ptr [rdi + r14*4 + 128], ymm5
  vmovups ymmword ptr [rdi + r14*4 + 160], ymm6
  vmovups ymmword ptr [rdi + r14*4 + 192], ymm7
  vmovups ymmword ptr [rdi + r14*4 + 224], ymm8
  add r14, 64
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb19
.L_mw_blur_v_mid_rgba_f32_avx2_bb21:
  mov r15, r14
.L_mw_blur_v_mid_rgba_f32_avx2_bb29:
  mov rax, qword ptr [rsp]
  cmp rax, 8
  jae .L_mw_blur_v_mid_rgba_f32_avx2_bb30
  mov r14, r15
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb42
.L_mw_blur_v_mid_rgba_f32_avx2_bb30:
  cmp rcx, 8
  jae .L_mw_blur_v_mid_rgba_f32_avx2_bb31
  mov r14, r15
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb42
.L_mw_blur_v_mid_rgba_f32_avx2_bb31:
  mov rbp, qword ptr [rsp]
  sub rbp, 8
  mov r14, rcx
  sub r14, 8
.L_mw_blur_v_mid_rgba_f32_avx2_bb32:
  cmp r15, rbp
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb34
  vmulps ymm1, ymm0, ymmword ptr [rdx + r15*4]
  mov r9d, 1
  mov rsi, r15
  mov r12, r15
.L_mw_blur_v_mid_rgba_f32_avx2_bb35:
  cmp r9, r13
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb37
  sub rsi, rbx
  cmp rsi, r14
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb37
  add r12, rbx
  cmp r12, r14
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb37
  vbroadcastss ymm9, dword ptr [r8 + r9*4]
  vmovups ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r12*4]
  vmulps ymm10, ymm10, ymm9
  vaddps ymm1, ymm1, ymm10
  add r9, 1
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb35
.L_mw_blur_v_mid_rgba_f32_avx2_bb37:
  vmovups ymmword ptr [rdi + r15*4], ymm1
  add r15, 8
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb32
.L_mw_blur_v_mid_rgba_f32_avx2_bb34:
  mov r14, r15
.L_mw_blur_v_mid_rgba_f32_avx2_bb42:
  mov rax, qword ptr [rsp]
  cmp rax, 4
  jb .L_mw_blur_v_mid_rgba_f32_avx2_bb55
  cmp rcx, 4
  jb .L_mw_blur_v_mid_rgba_f32_avx2_bb55
  mov r15, qword ptr [rsp]
  sub r15, 4
  mov r12, rcx
  sub r12, 4
.L_mw_blur_v_mid_rgba_f32_avx2_bb45:
  cmp r14, r15
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb55
  vmulps xmm1, xmm0, xmmword ptr [rdx + r14*4]
  mov r9d, 1
  mov rcx, r14
  mov rsi, r14
.L_mw_blur_v_mid_rgba_f32_avx2_bb48:
  cmp r9, r13
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb50
  sub rcx, rbx
  cmp rcx, r12
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb50
  add rsi, rbx
  cmp rsi, r12
  ja .L_mw_blur_v_mid_rgba_f32_avx2_bb50
  vbroadcastss xmm9, dword ptr [r8 + r9*4]
  vmovups xmm10, xmmword ptr [rdx + rcx*4]
  vaddps xmm10, xmm10, xmmword ptr [rdx + rsi*4]
  vmulps xmm10, xmm10, xmm9
  vaddps xmm1, xmm1, xmm10
  add r9, 1
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb48
.L_mw_blur_v_mid_rgba_f32_avx2_bb50:
  vmovups xmmword ptr [rdi + r14*4], xmm1
  add r14, 4
  jmp .L_mw_blur_v_mid_rgba_f32_avx2_bb45
.L_mw_blur_v_mid_rgba_f32_avx2_bb55:
  vzeroupper
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx2_bb15:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx2_bb13:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx2_bb8:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx2_bb6:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_avx2_bb4:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_v_mid_rgba_f32_avx2, .-mw_blur_v_mid_rgba_f32_avx2

.globl mw_blur_v_mid_rgba_f32_fma_avx2
.type mw_blur_v_mid_rgba_f32_fma_avx2, @function
mw_blur_v_mid_rgba_f32_fma_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  mov rbx, qword ptr [rsp + 72]
  mov r13, qword ptr [rsp + 104]
  mov rax, qword ptr [rsp + 88]
  mov r10, qword ptr [rsp + 96]
  cmp rax, r10
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb4
  cmp r9, 1
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb4
  cmp r13, r9
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb4
  mov rax, qword ptr [rsp + 80]
  cmp rax, r13
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb4
  test rbx, rbx
  je .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb6
  cmp rbx, 1073741824
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb6
  mov rax, qword ptr [rsp + 96]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb6
  mov rax, qword ptr [rsp + 80]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb6
  cmp r13, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb6
  mov rax, qword ptr [rsp + 88]
  imul r9, rax, 4
  mov r15, r9
  mov rax, qword ptr [rsp + 96]
  imul r9, rax, 4
  cmp r9, rbx
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb8
  mov r12, qword ptr [rsp + 80]
  imul r12, rbx
  mov r14, qword ptr [rsp + 80]
  add r14, r13
  imul r14, rbx
  add r15, r12
  mov rax, r12
  add rax, r9
  mov qword ptr [rsp], rax
  mov r10, qword ptr [rsp]
  cmp r15, r10
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb13
  mov rax, qword ptr [rsp]
  cmp rax, rsi
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb13
  mov rax, qword ptr [rsp]
  cmp rax, rcx
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb13
  cmp r14, rcx
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb13
  mov rsi, rcx
  sub rsi, r14
  cmp rsi, r9
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb15
  vbroadcastss ymm0, dword ptr [r8]
  mov r14, r15
  mov rax, qword ptr [rsp]
  cmp rax, 64
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb17
  mov r15, r14
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb29
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb17:
  cmp rcx, 64
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb18
  mov r15, r14
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb29
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb18:
  mov rbp, qword ptr [rsp]
  sub rbp, 64
  mov r15, rcx
  sub r15, 64
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb19:
  cmp r14, rbp
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb21
  vmulps ymm1, ymm0, ymmword ptr [rdx + r14*4]
  vmulps ymm2, ymm0, ymmword ptr [rdx + r14*4 + 32]
  vmulps ymm3, ymm0, ymmword ptr [rdx + r14*4 + 64]
  vmulps ymm4, ymm0, ymmword ptr [rdx + r14*4 + 96]
  vmulps ymm5, ymm0, ymmword ptr [rdx + r14*4 + 128]
  vmulps ymm6, ymm0, ymmword ptr [rdx + r14*4 + 160]
  vmulps ymm7, ymm0, ymmword ptr [rdx + r14*4 + 192]
  vmulps ymm8, ymm0, ymmword ptr [rdx + r14*4 + 224]
  mov r12d, 1
  mov r9, r14
  mov rsi, r14
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb22:
  cmp r12, r13
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb24
  sub r9, rbx
  cmp r9, r15
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb24
  add rsi, rbx
  cmp rsi, r15
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb24
  vbroadcastss ymm9, dword ptr [r8 + r12*4]
  vmovups ymm10, ymmword ptr [rdx + r9*4]
  vmovups ymm11, ymmword ptr [rdx + r9*4 + 32]
  vmovups ymm12, ymmword ptr [rdx + r9*4 + 64]
  vmovups ymm13, ymmword ptr [rdx + r9*4 + 96]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rsi*4 + 32]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rsi*4 + 64]
  vaddps ymm13, ymm13, ymmword ptr [rdx + rsi*4 + 96]
  vfmadd231ps ymm1, ymm10, ymm9
  vfmadd231ps ymm2, ymm11, ymm9
  vfmadd231ps ymm3, ymm12, ymm9
  vfmadd231ps ymm4, ymm13, ymm9
  vmovups ymm10, ymmword ptr [rdx + r9*4 + 128]
  vmovups ymm11, ymmword ptr [rdx + r9*4 + 160]
  vmovups ymm12, ymmword ptr [rdx + r9*4 + 192]
  vmovups ymm13, ymmword ptr [rdx + r9*4 + 224]
  vaddps ymm10, ymm10, ymmword ptr [rdx + rsi*4 + 128]
  vaddps ymm11, ymm11, ymmword ptr [rdx + rsi*4 + 160]
  vaddps ymm12, ymm12, ymmword ptr [rdx + rsi*4 + 192]
  vaddps ymm13, ymm13, ymmword ptr [rdx + rsi*4 + 224]
  vfmadd231ps ymm5, ymm10, ymm9
  vfmadd231ps ymm6, ymm11, ymm9
  vfmadd231ps ymm7, ymm12, ymm9
  vfmadd231ps ymm8, ymm13, ymm9
  add r12, 1
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb22
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb24:
  vmovups ymmword ptr [rdi + r14*4], ymm1
  vmovups ymmword ptr [rdi + r14*4 + 32], ymm2
  vmovups ymmword ptr [rdi + r14*4 + 64], ymm3
  vmovups ymmword ptr [rdi + r14*4 + 96], ymm4
  vmovups ymmword ptr [rdi + r14*4 + 128], ymm5
  vmovups ymmword ptr [rdi + r14*4 + 160], ymm6
  vmovups ymmword ptr [rdi + r14*4 + 192], ymm7
  vmovups ymmword ptr [rdi + r14*4 + 224], ymm8
  add r14, 64
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb19
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb21:
  mov r15, r14
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb29:
  mov rax, qword ptr [rsp]
  cmp rax, 8
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb30
  mov r14, r15
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb42
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb30:
  cmp rcx, 8
  jae .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb31
  mov r14, r15
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb42
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb31:
  mov rbp, qword ptr [rsp]
  sub rbp, 8
  mov r14, rcx
  sub r14, 8
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb32:
  cmp r15, rbp
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb34
  vmulps ymm1, ymm0, ymmword ptr [rdx + r15*4]
  mov r9d, 1
  mov rsi, r15
  mov r12, r15
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb35:
  cmp r9, r13
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb37
  sub rsi, rbx
  cmp rsi, r14
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb37
  add r12, rbx
  cmp r12, r14
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb37
  vbroadcastss ymm9, dword ptr [r8 + r9*4]
  vmovups ymm10, ymmword ptr [rdx + rsi*4]
  vaddps ymm10, ymm10, ymmword ptr [rdx + r12*4]
  vfmadd231ps ymm1, ymm10, ymm9
  add r9, 1
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb35
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb37:
  vmovups ymmword ptr [rdi + r15*4], ymm1
  add r15, 8
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb32
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb34:
  mov r14, r15
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb42:
  mov rax, qword ptr [rsp]
  cmp rax, 4
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb55
  cmp rcx, 4
  jb .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb55
  mov r15, qword ptr [rsp]
  sub r15, 4
  mov r12, rcx
  sub r12, 4
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb45:
  cmp r14, r15
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb55
  vmulps xmm1, xmm0, xmmword ptr [rdx + r14*4]
  mov r9d, 1
  mov rcx, r14
  mov rsi, r14
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb48:
  cmp r9, r13
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb50
  sub rcx, rbx
  cmp rcx, r12
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb50
  add rsi, rbx
  cmp rsi, r12
  ja .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb50
  vbroadcastss xmm9, dword ptr [r8 + r9*4]
  vmovups xmm10, xmmword ptr [rdx + rcx*4]
  vaddps xmm10, xmm10, xmmword ptr [rdx + rsi*4]
  vfmadd231ps xmm1, xmm10, xmm9
  add r9, 1
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb48
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb50:
  vmovups xmmword ptr [rdi + r14*4], xmm1
  add r14, 4
  jmp .L_mw_blur_v_mid_rgba_f32_fma_avx2_bb45
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb55:
  vzeroupper
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb15:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb13:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb8:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb6:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_fma_avx2_bb4:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_v_mid_rgba_f32_fma_avx2, .-mw_blur_v_mid_rgba_f32_fma_avx2

.section .note.GNU-stack,"",@progbits
