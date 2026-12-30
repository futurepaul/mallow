.intel_syntax noprefix
.text

.globl mw_blur_h_mid_rgba_f32_base
.type mw_blur_h_mid_rgba_f32_base, @function
mw_blur_h_mid_rgba_f32_base:
  push rbx
  push r12
  push r13
  push r14
  mov r13, qword ptr [rsp + 56]
  mov rax, qword ptr [rsp + 40]
  mov r10, qword ptr [rsp + 48]
  cmp rax, r10
  jae .L_mw_blur_h_mid_rgba_f32_base_bb4
  cmp r9, 1
  jb .L_mw_blur_h_mid_rgba_f32_base_bb4
  cmp r13, r9
  jae .L_mw_blur_h_mid_rgba_f32_base_bb4
  mov rax, qword ptr [rsp + 40]
  cmp rax, r13
  jb .L_mw_blur_h_mid_rgba_f32_base_bb4
  mov rax, qword ptr [rsp + 48]
  cmp rax, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_base_bb6
  cmp r13, 268435456
  ja .L_mw_blur_h_mid_rgba_f32_base_bb6
  mov rax, qword ptr [rsp + 40]
  imul r12, rax, 4
  mov rax, qword ptr [rsp + 48]
  imul r9, rax, 4
  imul rbx, r13, 4
  cmp r12, rbx
  jb .L_mw_blur_h_mid_rgba_f32_base_bb10
  cmp r9, rsi
  ja .L_mw_blur_h_mid_rgba_f32_base_bb10
  cmp rcx, rbx
  jb .L_mw_blur_h_mid_rgba_f32_base_bb10
  mov rsi, rcx
  sub rsi, rbx
  cmp r9, rsi
  ja .L_mw_blur_h_mid_rgba_f32_base_bb12
  xor r11d, r11d
  vmovss xmm0, dword ptr [r8 + r11*4]
  cmp r9, 4
  jb .L_mw_blur_h_mid_rgba_f32_base_bb26
  cmp rcx, 4
  jb .L_mw_blur_h_mid_rgba_f32_base_bb26
  mov r14, r9
  sub r14, 4
  mov rbx, rcx
  sub rbx, 4
.L_mw_blur_h_mid_rgba_f32_base_bb16:
  cmp r12, r14
  ja .L_mw_blur_h_mid_rgba_f32_base_bb26
  vmovss xmm1, dword ptr [rdx + r12*4]
  vmulss xmm1, xmm1, xmm0
  vmovss xmm2, dword ptr [rdx + r12*4 + 4]
  vmulss xmm2, xmm2, xmm0
  vmovss xmm3, dword ptr [rdx + r12*4 + 8]
  vmulss xmm3, xmm3, xmm0
  vmovss xmm4, dword ptr [rdx + r12*4 + 12]
  vmulss xmm4, xmm4, xmm0
  mov esi, 1
  mov r9, r12
  mov rcx, r12
.L_mw_blur_h_mid_rgba_f32_base_bb19:
  cmp rsi, r13
  ja .L_mw_blur_h_mid_rgba_f32_base_bb21
  sub r9, 4
  cmp r9, rbx
  ja .L_mw_blur_h_mid_rgba_f32_base_bb21
  add rcx, 4
  cmp rcx, rbx
  ja .L_mw_blur_h_mid_rgba_f32_base_bb21
  vmovss xmm5, dword ptr [r8 + rsi*4]
  vmovss xmm6, dword ptr [rdx + r9*4]
  vmovss xmm7, dword ptr [rdx + rcx*4]
  vaddss xmm6, xmm6, xmm7
  vmulss xmm6, xmm6, xmm5
  vaddss xmm1, xmm1, xmm6
  vmovss xmm6, dword ptr [rdx + r9*4 + 4]
  vmovss xmm7, dword ptr [rdx + rcx*4 + 4]
  vaddss xmm6, xmm6, xmm7
  vmulss xmm6, xmm6, xmm5
  vaddss xmm2, xmm2, xmm6
  vmovss xmm6, dword ptr [rdx + r9*4 + 8]
  vmovss xmm7, dword ptr [rdx + rcx*4 + 8]
  vaddss xmm6, xmm6, xmm7
  vmulss xmm6, xmm6, xmm5
  vaddss xmm3, xmm3, xmm6
  vmovss xmm6, dword ptr [rdx + r9*4 + 12]
  vmovss xmm7, dword ptr [rdx + rcx*4 + 12]
  vaddss xmm6, xmm6, xmm7
  vmulss xmm5, xmm6, xmm5
  vaddss xmm4, xmm4, xmm5
  add rsi, 1
  jmp .L_mw_blur_h_mid_rgba_f32_base_bb19
.L_mw_blur_h_mid_rgba_f32_base_bb21:
  vmovss dword ptr [rdi + r12*4], xmm1
  vmovss dword ptr [rdi + r12*4 + 4], xmm2
  vmovss dword ptr [rdi + r12*4 + 8], xmm3
  vmovss dword ptr [rdi + r12*4 + 12], xmm4
  add r12, 4
  jmp .L_mw_blur_h_mid_rgba_f32_base_bb16
.L_mw_blur_h_mid_rgba_f32_base_bb26:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_base_bb12:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_base_bb10:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_base_bb6:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_h_mid_rgba_f32_base_bb4:
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_h_mid_rgba_f32_base, .-mw_blur_h_mid_rgba_f32_base

.globl mw_blur_v_mid_rgba_f32_base
.type mw_blur_v_mid_rgba_f32_base, @function
mw_blur_v_mid_rgba_f32_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  mov rbx, qword ptr [rsp + 48]
  mov r14, qword ptr [rsp + 80]
  mov rax, qword ptr [rsp + 64]
  mov r10, qword ptr [rsp + 72]
  cmp rax, r10
  jae .L_mw_blur_v_mid_rgba_f32_base_bb4
  cmp r9, 1
  jb .L_mw_blur_v_mid_rgba_f32_base_bb4
  cmp r14, r9
  jae .L_mw_blur_v_mid_rgba_f32_base_bb4
  mov rax, qword ptr [rsp + 56]
  cmp rax, r14
  jb .L_mw_blur_v_mid_rgba_f32_base_bb4
  test rbx, rbx
  je .L_mw_blur_v_mid_rgba_f32_base_bb6
  cmp rbx, 1073741824
  ja .L_mw_blur_v_mid_rgba_f32_base_bb6
  mov rax, qword ptr [rsp + 72]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_base_bb6
  mov rax, qword ptr [rsp + 56]
  cmp rax, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_base_bb6
  cmp r14, 268435456
  ja .L_mw_blur_v_mid_rgba_f32_base_bb6
  mov rax, qword ptr [rsp + 64]
  imul r9, rax, 4
  mov r15, r9
  mov rax, qword ptr [rsp + 72]
  imul r12, rax, 4
  cmp r12, rbx
  ja .L_mw_blur_v_mid_rgba_f32_base_bb8
  mov r9, qword ptr [rsp + 56]
  imul r9, rbx
  mov r13, qword ptr [rsp + 56]
  add r13, r14
  imul r13, rbx
  add r15, r9
  add r9, r12
  cmp r15, r9
  jae .L_mw_blur_v_mid_rgba_f32_base_bb13
  cmp r9, rsi
  ja .L_mw_blur_v_mid_rgba_f32_base_bb13
  cmp r9, rcx
  ja .L_mw_blur_v_mid_rgba_f32_base_bb13
  cmp r13, rcx
  ja .L_mw_blur_v_mid_rgba_f32_base_bb13
  mov rsi, rcx
  sub rsi, r13
  cmp rsi, r12
  jb .L_mw_blur_v_mid_rgba_f32_base_bb15
  xor r11d, r11d
  vmovss xmm0, dword ptr [r8 + r11*4]
  mov r13, r15
  cmp r9, 4
  jb .L_mw_blur_v_mid_rgba_f32_base_bb29
  cmp rcx, 4
  jb .L_mw_blur_v_mid_rgba_f32_base_bb29
  mov r15, r9
  sub r15, 4
  mov r12, rcx
  sub r12, 4
.L_mw_blur_v_mid_rgba_f32_base_bb19:
  cmp r13, r15
  ja .L_mw_blur_v_mid_rgba_f32_base_bb29
  vmovss xmm1, dword ptr [rdx + r13*4]
  vmulss xmm1, xmm1, xmm0
  vmovss xmm2, dword ptr [rdx + r13*4 + 4]
  vmulss xmm2, xmm2, xmm0
  vmovss xmm3, dword ptr [rdx + r13*4 + 8]
  vmulss xmm3, xmm3, xmm0
  vmovss xmm4, dword ptr [rdx + r13*4 + 12]
  vmulss xmm4, xmm4, xmm0
  mov esi, 1
  mov r9, r13
  mov rcx, r13
.L_mw_blur_v_mid_rgba_f32_base_bb22:
  cmp rsi, r14
  ja .L_mw_blur_v_mid_rgba_f32_base_bb24
  sub r9, rbx
  cmp r9, r12
  ja .L_mw_blur_v_mid_rgba_f32_base_bb24
  add rcx, rbx
  cmp rcx, r12
  ja .L_mw_blur_v_mid_rgba_f32_base_bb24
  vmovss xmm5, dword ptr [r8 + rsi*4]
  vmovss xmm6, dword ptr [rdx + r9*4]
  vmovss xmm7, dword ptr [rdx + rcx*4]
  vaddss xmm6, xmm6, xmm7
  vmulss xmm6, xmm6, xmm5
  vaddss xmm1, xmm1, xmm6
  vmovss xmm6, dword ptr [rdx + r9*4 + 4]
  vmovss xmm7, dword ptr [rdx + rcx*4 + 4]
  vaddss xmm6, xmm6, xmm7
  vmulss xmm6, xmm6, xmm5
  vaddss xmm2, xmm2, xmm6
  vmovss xmm6, dword ptr [rdx + r9*4 + 8]
  vmovss xmm7, dword ptr [rdx + rcx*4 + 8]
  vaddss xmm6, xmm6, xmm7
  vmulss xmm6, xmm6, xmm5
  vaddss xmm3, xmm3, xmm6
  vmovss xmm6, dword ptr [rdx + r9*4 + 12]
  vmovss xmm7, dword ptr [rdx + rcx*4 + 12]
  vaddss xmm6, xmm6, xmm7
  vmulss xmm5, xmm6, xmm5
  vaddss xmm4, xmm4, xmm5
  add rsi, 1
  jmp .L_mw_blur_v_mid_rgba_f32_base_bb22
.L_mw_blur_v_mid_rgba_f32_base_bb24:
  vmovss dword ptr [rdi + r13*4], xmm1
  vmovss dword ptr [rdi + r13*4 + 4], xmm2
  vmovss dword ptr [rdi + r13*4 + 8], xmm3
  vmovss dword ptr [rdi + r13*4 + 12], xmm4
  add r13, 4
  jmp .L_mw_blur_v_mid_rgba_f32_base_bb19
.L_mw_blur_v_mid_rgba_f32_base_bb29:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_base_bb15:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_base_bb13:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_base_bb8:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_base_bb6:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_blur_v_mid_rgba_f32_base_bb4:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_blur_v_mid_rgba_f32_base, .-mw_blur_v_mid_rgba_f32_base

.section .note.GNU-stack,"",@progbits
