.intel_syntax noprefix
.text

.globl mw_add_bytes_base
.type mw_add_bytes_base, @function
mw_add_bytes_base:
  push rbx
  cmp rsi, rcx
  ja .L_mw_add_bytes_base_bb1
  xor r9d, r9d
  cmp rsi, 4
  jb .L_mw_add_bytes_base_bb8
  mov rbx, rsi
  sub rbx, 4
  cmp r9, rbx
  ja .L_mw_add_bytes_base_bb8
.L_mw_add_bytes_base_bb5:
  movzx r8, byte ptr [rdi + r9]
  movzx rcx, byte ptr [rdx + r9]
  add r8, rcx
  mov byte ptr [rdi + r9], r8b
  movzx r8, byte ptr [rdi + r9 + 1]
  movzx rcx, byte ptr [rdx + r9 + 1]
  add r8, rcx
  mov byte ptr [rdi + r9 + 1], r8b
  movzx r8, byte ptr [rdi + r9 + 2]
  movzx rcx, byte ptr [rdx + r9 + 2]
  add r8, rcx
  mov byte ptr [rdi + r9 + 2], r8b
  movzx r8, byte ptr [rdi + r9 + 3]
  movzx rcx, byte ptr [rdx + r9 + 3]
  add r8, rcx
  mov byte ptr [rdi + r9 + 3], r8b
  add r9, 4
  cmp r9, rbx
  jbe .L_mw_add_bytes_base_bb5
.L_mw_add_bytes_base_bb8:
  cmp r9, rsi
  jae .L_mw_add_bytes_base_bb10
.L_mw_add_bytes_base_bb9:
  movzx r8, byte ptr [rdi + r9]
  movzx rcx, byte ptr [rdx + r9]
  add r8, rcx
  mov byte ptr [rdi + r9], r8b
  add r9, 1
  cmp r9, rsi
  jb .L_mw_add_bytes_base_bb9
.L_mw_add_bytes_base_bb10:
  pop rbx
  ret
.L_mw_add_bytes_base_bb1:
  pop rbx
  ret
.size mw_add_bytes_base, .-mw_add_bytes_base

.section .note.GNU-stack,"",@progbits
