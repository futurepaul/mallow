.intel_syntax noprefix
.text

.globl mw_memchr_u8_base
.type mw_memchr_u8_base, @function
mw_memchr_u8_base:
  push rbx
  movzx edx, dl
  xor r9d, r9d
  mov r8, rdx
  mov r10, 72340172838076673
  imul r8, r10
.L_mw_memchr_u8_base_bb1:
  cmp r9, rsi
  jb .L_mw_memchr_u8_base_bb4
.L_mw_memchr_u8_base_bb23:
  cmp r9, rsi
  jb .L_mw_memchr_u8_base_bb26
.L_mw_memchr_u8_base_bb33:
  cmp r9, rsi
  jae .L_mw_memchr_u8_base_bb35
  movzx r8, byte ptr [rdi + r9]
  cmp r8, rdx
  je .L_mw_memchr_u8_base_bb36
  add r9, 1
  jmp .L_mw_memchr_u8_base_bb33
.L_mw_memchr_u8_base_bb36:
  mov rax, r9
  pop rbx
  ret
.L_mw_memchr_u8_base_bb35:
  mov rax, rsi
  pop rbx
  ret
.L_mw_memchr_u8_base_bb26:
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 8
  jb .L_mw_memchr_u8_base_bb33
  mov rcx, qword ptr [rdi + r9]
  xor rcx, r8
  mov rbx, rcx
  mov r10, 72340172838076673
  sub rbx, r10
  not rcx
  and rbx, rcx
  mov rcx, rbx
  mov r10, -9187201950435737472
  and rcx, r10
  test rcx, rcx
  je .L_mw_memchr_u8_base_bb32
  bsf rcx, rcx
  shr rcx, 3
  cmp rcx, 8
  jb .L_mw_memchr_u8_base_bb30
.L_mw_memchr_u8_base_bb32:
  add r9, 8
  jmp .L_mw_memchr_u8_base_bb23
.L_mw_memchr_u8_base_bb30:
  add r9, rcx
  mov rax, r9
  pop rbx
  ret
.L_mw_memchr_u8_base_bb4:
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 32
  jb .L_mw_memchr_u8_base_bb23
  mov rcx, qword ptr [rdi + r9]
  xor rcx, r8
  mov rbx, rcx
  mov r10, 72340172838076673
  sub rbx, r10
  not rcx
  and rbx, rcx
  mov rcx, rbx
  mov r10, -9187201950435737472
  and rcx, r10
  test rcx, rcx
  je .L_mw_memchr_u8_base_bb10
  bsf rcx, rcx
  shr rcx, 3
  cmp rcx, 8
  jb .L_mw_memchr_u8_base_bb8
.L_mw_memchr_u8_base_bb10:
  mov rcx, qword ptr [rdi + r9 + 8]
  xor rcx, r8
  mov rbx, rcx
  mov r10, 72340172838076673
  sub rbx, r10
  not rcx
  and rbx, rcx
  mov rcx, rbx
  mov r10, -9187201950435737472
  and rcx, r10
  test rcx, rcx
  je .L_mw_memchr_u8_base_bb14
  bsf rcx, rcx
  shr rcx, 3
  cmp rcx, 8
  jb .L_mw_memchr_u8_base_bb12
.L_mw_memchr_u8_base_bb14:
  mov rcx, qword ptr [rdi + r9 + 16]
  xor rcx, r8
  mov rbx, rcx
  mov r10, 72340172838076673
  sub rbx, r10
  not rcx
  and rbx, rcx
  mov rcx, rbx
  mov r10, -9187201950435737472
  and rcx, r10
  test rcx, rcx
  je .L_mw_memchr_u8_base_bb18
  bsf rcx, rcx
  shr rcx, 3
  cmp rcx, 8
  jb .L_mw_memchr_u8_base_bb16
.L_mw_memchr_u8_base_bb18:
  mov rcx, qword ptr [rdi + r9 + 24]
  xor rcx, r8
  mov rbx, rcx
  mov r10, 72340172838076673
  sub rbx, r10
  not rcx
  and rbx, rcx
  mov rcx, rbx
  mov r10, -9187201950435737472
  and rcx, r10
  test rcx, rcx
  je .L_mw_memchr_u8_base_bb22
  bsf rcx, rcx
  shr rcx, 3
  cmp rcx, 8
  jb .L_mw_memchr_u8_base_bb20
.L_mw_memchr_u8_base_bb22:
  add r9, 32
  jmp .L_mw_memchr_u8_base_bb1
.L_mw_memchr_u8_base_bb20:
  add r9, 24
  add r9, rcx
  mov rax, r9
  pop rbx
  ret
.L_mw_memchr_u8_base_bb16:
  add r9, 16
  add r9, rcx
  mov rax, r9
  pop rbx
  ret
.L_mw_memchr_u8_base_bb12:
  add r9, 8
  add r9, rcx
  mov rax, r9
  pop rbx
  ret
.L_mw_memchr_u8_base_bb8:
  add r9, rcx
  mov rax, r9
  pop rbx
  ret
.size mw_memchr_u8_base, .-mw_memchr_u8_base

.globl mw_count_byte_u8_base
.type mw_count_byte_u8_base, @function
mw_count_byte_u8_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  movzx edx, dl
  xor r9d, r9d
  xor r8d, r8d
  mov rcx, rdx
  mov r10, 72340172838076673
  imul rcx, r10
.L_mw_count_byte_u8_base_bb1:
  cmp r9, rsi
  jae .L_mw_count_byte_u8_base_bb3
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 32
  jb .L_mw_count_byte_u8_base_bb5
  mov rbx, qword ptr [rdi + r9]
  xor rbx, rcx
  mov r12, rbx
  mov r10, 9187201950435737471
  and r12, r10
  mov r10, 9187201950435737471
  add r12, r10
  or r12, rbx
  not r12
  mov r10, -9187201950435737472
  and r12, r10
  shr r12, 7
  mov rbx, qword ptr [rdi + r9 + 8]
  xor rbx, rcx
  mov r13, rbx
  mov r10, 9187201950435737471
  and r13, r10
  mov r10, 9187201950435737471
  add r13, r10
  or r13, rbx
  not r13
  mov r10, -9187201950435737472
  and r13, r10
  shr r13, 7
  mov rbx, qword ptr [rdi + r9 + 16]
  xor rbx, rcx
  mov r14, rbx
  mov r10, 9187201950435737471
  and r14, r10
  mov r10, 9187201950435737471
  add r14, r10
  or r14, rbx
  not r14
  mov r10, -9187201950435737472
  and r14, r10
  shr r14, 7
  mov rbx, qword ptr [rdi + r9 + 24]
  xor rbx, rcx
  mov r15, rbx
  mov r10, 9187201950435737471
  and r15, r10
  mov r10, 9187201950435737471
  add r15, r10
  or r15, rbx
  not r15
  mov r10, -9187201950435737472
  and r15, r10
  shr r15, 7
  add r12, r13
  add r12, r14
  add r12, r15
  mov r10, 72340172838076673
  imul r12, r10
  shr r12, 56
  add r8, r12
  add r9, 32
  jmp .L_mw_count_byte_u8_base_bb1
.L_mw_count_byte_u8_base_bb5:
  mov r10, r9
  mov r9, r8
  mov r8, r10
.L_mw_count_byte_u8_base_bb7:
  cmp r8, rsi
  jb .L_mw_count_byte_u8_base_bb10
.L_mw_count_byte_u8_base_bb13:
  cmp r8, rsi
  jae .L_mw_count_byte_u8_base_bb15
  movzx rcx, byte ptr [rdi + r8]
  cmp rcx, rdx
  jne .L_mw_count_byte_u8_base_bb17
  add r9, 1
.L_mw_count_byte_u8_base_bb17:
  add r8, 1
  jmp .L_mw_count_byte_u8_base_bb13
.L_mw_count_byte_u8_base_bb15:
  mov rax, r9
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_byte_u8_base_bb10:
  mov rbx, rsi
  sub rbx, r8
  cmp rbx, 8
  jb .L_mw_count_byte_u8_base_bb13
  mov rbx, qword ptr [rdi + r8]
  xor rbx, rcx
  mov r12, rbx
  mov r10, 9187201950435737471
  and r12, r10
  mov r10, 9187201950435737471
  add r12, r10
  or r12, rbx
  not r12
  mov r10, -9187201950435737472
  and r12, r10
  shr r12, 7
  mov r10, 72340172838076673
  imul r12, r10
  shr r12, 56
  add r9, r12
  add r8, 8
  jmp .L_mw_count_byte_u8_base_bb7
.L_mw_count_byte_u8_base_bb3:
  mov r10, r9
  mov r9, r8
  mov r8, r10
  jmp .L_mw_count_byte_u8_base_bb7
.size mw_count_byte_u8_base, .-mw_count_byte_u8_base

.globl mw_find_literal_u8_base
.type mw_find_literal_u8_base, @function
mw_find_literal_u8_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 32
  test rcx, rcx
  je .L_mw_find_literal_u8_base_bb1
  cmp rcx, rsi
  ja .L_mw_find_literal_u8_base_bb3
  xor r9d, r9d
  movzx rax, byte ptr [rdx + r9]
  mov qword ptr [rsp], rax
  mov r13, rcx
  sub r13, 1
  xor r9d, r9d
  mov r8, qword ptr [rsp]
  mov rax, r8
  mov r10, 72340172838076673
  imul rax, r10
  mov qword ptr [rsp + 8], rax
  test r13, r13
  jne .L_mw_find_literal_u8_base_bb21
.L_mw_find_literal_u8_base_bb6:
  cmp r9, rsi
  jb .L_mw_find_literal_u8_base_bb9
.L_mw_find_literal_u8_base_bb16:
  cmp r9, rsi
  jae .L_mw_find_literal_u8_base_bb18
  movzx r8, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp]
  cmp r8, r10
  je .L_mw_find_literal_u8_base_bb19
  add r9, 1
  jmp .L_mw_find_literal_u8_base_bb16
.L_mw_find_literal_u8_base_bb19:
  mov rax, r9
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_base_bb18:
  mov rax, rsi
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_base_bb9:
  mov r8, rsi
  sub r8, r9
  cmp r8, 8
  jb .L_mw_find_literal_u8_base_bb16
  mov r8, qword ptr [rdi + r9]
  mov r10, qword ptr [rsp + 8]
  xor r8, r10
  mov rcx, r8
  mov r10, 72340172838076673
  sub rcx, r10
  not r8
  and rcx, r8
  mov r8, rcx
  mov r10, -9187201950435737472
  and r8, r10
  test r8, r8
  je .L_mw_find_literal_u8_base_bb15
  bsf r8, r8
  shr r8, 3
  cmp r8, 8
  jb .L_mw_find_literal_u8_base_bb13
.L_mw_find_literal_u8_base_bb15:
  add r9, 8
  jmp .L_mw_find_literal_u8_base_bb6
.L_mw_find_literal_u8_base_bb13:
  add r9, r8
  mov rax, r9
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_base_bb21:
  movzx rax, byte ptr [rdx + r13]
  mov qword ptr [rsp + 16], rax
  mov r8, qword ptr [rsp + 16]
  mov rax, r8
  mov r10, 72340172838076673
  imul rax, r10
  mov qword ptr [rsp + 24], rax
  mov rbp, rsi
  sub rbp, r13
  mov r15, r9
.L_mw_find_literal_u8_base_bb22:
  cmp r15, rbp
  jae .L_mw_find_literal_u8_base_bb24
  mov r9, rbp
  sub r9, r15
  cmp r9, 8
  jb .L_mw_find_literal_u8_base_bb26
  mov r9, r15
  add r9, r13
  mov r8, rsi
  sub r8, r15
  cmp r8, 8
  jb .L_mw_find_literal_u8_base_bb28
  mov r8, rsi
  sub r8, r9
  cmp r8, 8
  jb .L_mw_find_literal_u8_base_bb30
  mov r8, qword ptr [rdi + r15]
  mov r10, qword ptr [rsp + 8]
  xor r8, r10
  mov r9, qword ptr [rdi + r9]
  mov r10, qword ptr [rsp + 24]
  xor r9, r10
  mov rcx, r8
  mov r10, 72340172838076673
  sub rcx, r10
  not r8
  and rcx, r8
  mov r10, -9187201950435737472
  and rcx, r10
  mov r8, r9
  mov r10, 72340172838076673
  sub r8, r10
  not r9
  and r8, r9
  mov r10, -9187201950435737472
  and r8, r10
  and rcx, r8
  mov r9, rcx
.L_mw_find_literal_u8_base_bb32:
  test r9, r9
  je .L_mw_find_literal_u8_base_bb34
  bsf r8, r9
  mov rcx, r9
  sub rcx, 1
  and r9, rcx
  mov r14, r9
  mov r9, r8
  shr r9, 3
  cmp r9, 8
  jae .L_mw_find_literal_u8_base_bb47
  mov r12, r15
  add r12, r9
  mov r8d, 1
  mov r9d, 1
.L_mw_find_literal_u8_base_bb36:
  cmp r9, r13
  jae .L_mw_find_literal_u8_base_bb38
  mov rcx, r12
  add rcx, r9
  cmp rcx, rsi
  jae .L_mw_find_literal_u8_base_bb39
  movzx rcx, byte ptr [rdi + rcx]
  movzx rbx, byte ptr [rdx + r9]
  cmp rcx, rbx
  jne .L_mw_find_literal_u8_base_bb41
  add r9, 1
  jmp .L_mw_find_literal_u8_base_bb36
.L_mw_find_literal_u8_base_bb41:
  xor r8d, r8d
.L_mw_find_literal_u8_base_bb38:
  test r8, r8
  je .L_mw_find_literal_u8_base_bb47
  cmp r12, rsi
  jbe .L_mw_find_literal_u8_base_bb44
.L_mw_find_literal_u8_base_bb47:
  mov r9, r14
  jmp .L_mw_find_literal_u8_base_bb32
.L_mw_find_literal_u8_base_bb44:
  mov rax, r12
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_base_bb39:
  mov r8d, 0
  jmp .L_mw_find_literal_u8_base_bb38
.L_mw_find_literal_u8_base_bb34:
  add r15, 8
  jmp .L_mw_find_literal_u8_base_bb22
.L_mw_find_literal_u8_base_bb30:
  mov r12, r15
.L_mw_find_literal_u8_base_bb48:
  cmp r12, rbp
  jae .L_mw_find_literal_u8_base_bb50
  movzx r9, byte ptr [rdi + r12]
  mov r10, qword ptr [rsp]
  cmp r9, r10
  jne .L_mw_find_literal_u8_base_bb63
  mov r9, r12
  add r9, r13
  movzx r9, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp + 16]
  cmp r9, r10
  jne .L_mw_find_literal_u8_base_bb63
  mov r8d, 1
  mov r9d, 1
.L_mw_find_literal_u8_base_bb53:
  cmp r9, r13
  jae .L_mw_find_literal_u8_base_bb55
  mov rcx, r12
  add rcx, r9
  cmp rcx, rsi
  jae .L_mw_find_literal_u8_base_bb56
  movzx rcx, byte ptr [rdi + rcx]
  movzx rbx, byte ptr [rdx + r9]
  cmp rcx, rbx
  jne .L_mw_find_literal_u8_base_bb58
  add r9, 1
  jmp .L_mw_find_literal_u8_base_bb53
.L_mw_find_literal_u8_base_bb58:
  xor r8d, r8d
.L_mw_find_literal_u8_base_bb55:
  test r8, r8
  jne .L_mw_find_literal_u8_base_bb60
.L_mw_find_literal_u8_base_bb63:
  add r12, 1
  jmp .L_mw_find_literal_u8_base_bb48
.L_mw_find_literal_u8_base_bb60:
  mov rax, r12
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_base_bb56:
  mov r8d, 0
  jmp .L_mw_find_literal_u8_base_bb55
.L_mw_find_literal_u8_base_bb50:
  mov rax, rsi
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_base_bb28:
  mov r12, r15
  jmp .L_mw_find_literal_u8_base_bb48
.L_mw_find_literal_u8_base_bb26:
  mov r12, r15
  jmp .L_mw_find_literal_u8_base_bb48
.L_mw_find_literal_u8_base_bb24:
  mov r12, r15
  jmp .L_mw_find_literal_u8_base_bb48
.L_mw_find_literal_u8_base_bb3:
  mov rax, rsi
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_base_bb1:
  xor eax, eax
  add rsp, 32
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_find_literal_u8_base, .-mw_find_literal_u8_base

.globl mw_count_matching_lines_u8_base
.type mw_count_matching_lines_u8_base, @function
mw_count_matching_lines_u8_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 64
  test rsi, rsi
  je .L_mw_count_matching_lines_u8_base_bb1
  xor r9d, r9d
  mov rax, 72340172838076673
  imul rax, rax, 10
  mov qword ptr [rsp + 24], rax
  test rcx, rcx
  jne .L_mw_count_matching_lines_u8_base_bb17
  xor r8d, r8d
.L_mw_count_matching_lines_u8_base_bb4:
  cmp r8, rsi
  jb .L_mw_count_matching_lines_u8_base_bb7
.L_mw_count_matching_lines_u8_base_bb10:
  cmp r8, rsi
  jae .L_mw_count_matching_lines_u8_base_bb12
  movzx rcx, byte ptr [rdi + r8]
  cmp rcx, 10
  jne .L_mw_count_matching_lines_u8_base_bb14
  add r9, 1
.L_mw_count_matching_lines_u8_base_bb14:
  add r8, 1
  jmp .L_mw_count_matching_lines_u8_base_bb10
.L_mw_count_matching_lines_u8_base_bb12:
  mov r8, rsi
  sub r8, 1
  movzx r8, byte ptr [rdi + r8]
  cmp r8, 10
  je .L_mw_count_matching_lines_u8_base_bb16
  add r9, 1
.L_mw_count_matching_lines_u8_base_bb16:
  mov rax, r9
  add rsp, 64
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_matching_lines_u8_base_bb7:
  mov rcx, rsi
  sub rcx, r8
  cmp rcx, 32
  jb .L_mw_count_matching_lines_u8_base_bb10
  mov rcx, qword ptr [rdi + r8]
  mov r10, qword ptr [rsp + 24]
  xor rcx, r10
  mov rdx, rcx
  mov r10, 72340172838076673
  sub rdx, r10
  not rcx
  and rdx, rcx
  mov r10, -9187201950435737472
  and rdx, r10
  shr rdx, 7
  mov rcx, qword ptr [rdi + r8 + 8]
  mov r10, qword ptr [rsp + 24]
  xor rcx, r10
  mov rbx, rcx
  mov r10, 72340172838076673
  sub rbx, r10
  not rcx
  and rbx, rcx
  mov r10, -9187201950435737472
  and rbx, r10
  shr rbx, 7
  mov rcx, qword ptr [rdi + r8 + 16]
  mov r10, qword ptr [rsp + 24]
  xor rcx, r10
  mov r12, rcx
  mov r10, 72340172838076673
  sub r12, r10
  not rcx
  and r12, rcx
  mov r10, -9187201950435737472
  and r12, r10
  shr r12, 7
  mov rcx, qword ptr [rdi + r8 + 24]
  mov r10, qword ptr [rsp + 24]
  xor rcx, r10
  mov r13, rcx
  mov r10, 72340172838076673
  sub r13, r10
  not rcx
  and r13, rcx
  mov r10, -9187201950435737472
  and r13, r10
  shr r13, 7
  add rdx, rbx
  add rdx, r12
  add rdx, r13
  mov r10, 72340172838076673
  imul rdx, r10
  shr rdx, 56
  add r9, rdx
  add r8, 32
  jmp .L_mw_count_matching_lines_u8_base_bb4
.L_mw_count_matching_lines_u8_base_bb17:
  cmp rcx, rsi
  ja .L_mw_count_matching_lines_u8_base_bb18
  xor r8d, r8d
  movzx rax, byte ptr [rdx + r8]
  mov qword ptr [rsp + 8], rax
  mov r12, rcx
  sub r12, 1
  movzx rax, byte ptr [rdx + r12]
  mov qword ptr [rsp + 32], rax
  mov rax, rsi
  sub rax, r12
  mov qword ptr [rsp], rax
  mov r8, qword ptr [rsp + 8]
  mov rax, r8
  mov r10, 72340172838076673
  imul rax, r10
  mov qword ptr [rsp + 16], rax
  mov r8, qword ptr [rsp + 32]
  mov rax, r8
  mov r10, 72340172838076673
  imul rax, r10
  mov qword ptr [rsp + 40], rax
  xor eax, eax
  mov qword ptr [rsp + 48], rax
  mov qword ptr [rsp + 56], r9
.L_mw_count_matching_lines_u8_base_bb20:
  mov rax, qword ptr [rsp + 48]
  mov r10, qword ptr [rsp]
  cmp rax, r10
  jb .L_mw_count_matching_lines_u8_base_bb21
  mov r9, qword ptr [rsp + 56]
  jmp .L_mw_count_matching_lines_u8_base_bb22
.L_mw_count_matching_lines_u8_base_bb21:
  mov r8, rsi
  mov r9, qword ptr [rsp + 48]
  test r12, r12
  jne .L_mw_count_matching_lines_u8_base_bb24
.L_mw_count_matching_lines_u8_base_bb25:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_base_bb26
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 8
  jb .L_mw_count_matching_lines_u8_base_bb26
  mov rcx, qword ptr [rdi + r9]
  mov r10, qword ptr [rsp + 16]
  xor rcx, r10
  mov rbx, rcx
  mov r10, 72340172838076673
  sub rbx, r10
  not rcx
  and rbx, rcx
  mov rcx, rbx
  mov r10, -9187201950435737472
  and rcx, r10
  test rcx, rcx
  je .L_mw_count_matching_lines_u8_base_bb34
  bsf rcx, rcx
  shr rcx, 3
  cmp rcx, 8
  jb .L_mw_count_matching_lines_u8_base_bb32
.L_mw_count_matching_lines_u8_base_bb34:
  add r9, 8
  jmp .L_mw_count_matching_lines_u8_base_bb25
.L_mw_count_matching_lines_u8_base_bb32:
  add rcx, r9
  mov r8, rcx
.L_mw_count_matching_lines_u8_base_bb26:
  cmp r8, rsi
  jne .L_mw_count_matching_lines_u8_base_bb41
.L_mw_count_matching_lines_u8_base_bb36:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_base_bb41
  movzx rcx, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp + 8]
  cmp rcx, r10
  je .L_mw_count_matching_lines_u8_base_bb39
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_base_bb36
.L_mw_count_matching_lines_u8_base_bb39:
  mov r8, r9
.L_mw_count_matching_lines_u8_base_bb41:
  mov rbp, r9
  mov r9, r8
.L_mw_count_matching_lines_u8_base_bb86:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_base_bb87
  mov rax, qword ptr [rsp + 56]
  add rax, 1
  mov qword ptr [rsp + 56], rax
  mov r8, rsi
.L_mw_count_matching_lines_u8_base_bb89:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_base_bb90
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 8
  jb .L_mw_count_matching_lines_u8_base_bb90
  mov rcx, qword ptr [rdi + r9]
  mov r10, qword ptr [rsp + 24]
  xor rcx, r10
  mov rbx, rcx
  mov r10, 72340172838076673
  sub rbx, r10
  not rcx
  and rbx, rcx
  mov rcx, rbx
  mov r10, -9187201950435737472
  and rcx, r10
  test rcx, rcx
  je .L_mw_count_matching_lines_u8_base_bb98
  bsf rcx, rcx
  shr rcx, 3
  cmp rcx, 8
  jb .L_mw_count_matching_lines_u8_base_bb96
.L_mw_count_matching_lines_u8_base_bb98:
  add r9, 8
  jmp .L_mw_count_matching_lines_u8_base_bb89
.L_mw_count_matching_lines_u8_base_bb96:
  add rcx, r9
  mov r8, rcx
.L_mw_count_matching_lines_u8_base_bb90:
  cmp r8, rsi
  jne .L_mw_count_matching_lines_u8_base_bb105
.L_mw_count_matching_lines_u8_base_bb100:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_base_bb105
  movzx rcx, byte ptr [rdi + r9]
  cmp rcx, 10
  je .L_mw_count_matching_lines_u8_base_bb103
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_base_bb100
.L_mw_count_matching_lines_u8_base_bb103:
  mov r8, r9
.L_mw_count_matching_lines_u8_base_bb105:
  cmp r8, rsi
  jae .L_mw_count_matching_lines_u8_base_bb106
  add r8, 1
  mov qword ptr [rsp + 48], r8
  jmp .L_mw_count_matching_lines_u8_base_bb20
.L_mw_count_matching_lines_u8_base_bb106:
  mov r9, qword ptr [rsp + 56]
.L_mw_count_matching_lines_u8_base_bb22:
  mov rax, r9
  add rsp, 64
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_matching_lines_u8_base_bb87:
  mov r9, qword ptr [rsp + 56]
  jmp .L_mw_count_matching_lines_u8_base_bb22
.L_mw_count_matching_lines_u8_base_bb24:
  mov rbp, r9
.L_mw_count_matching_lines_u8_base_bb42:
  mov r10, qword ptr [rsp]
  cmp rbp, r10
  jae .L_mw_count_matching_lines_u8_base_bb43
  mov r9, qword ptr [rsp]
  sub r9, rbp
  cmp r9, 8
  jb .L_mw_count_matching_lines_u8_base_bb43
  mov r9, rbp
  add r9, r12
  mov rcx, rsi
  sub rcx, rbp
  cmp rcx, 8
  jb .L_mw_count_matching_lines_u8_base_bb43
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 8
  jb .L_mw_count_matching_lines_u8_base_bb43
  mov rcx, qword ptr [rdi + rbp]
  mov r10, qword ptr [rsp + 16]
  xor rcx, r10
  mov r9, qword ptr [rdi + r9]
  mov r10, qword ptr [rsp + 40]
  xor r9, r10
  mov rbx, rcx
  mov r10, 72340172838076673
  sub rbx, r10
  not rcx
  and rbx, rcx
  mov r10, -9187201950435737472
  and rbx, r10
  mov rcx, r9
  mov r10, 72340172838076673
  sub rcx, r10
  not r9
  and rcx, r9
  mov r10, -9187201950435737472
  and rcx, r10
  and rbx, rcx
  mov r9, rbx
.L_mw_count_matching_lines_u8_base_bb52:
  test r9, r9
  je .L_mw_count_matching_lines_u8_base_bb54
  bsf rcx, r9
  mov rbx, r9
  sub rbx, 1
  mov r13, r9
  and r13, rbx
  mov r9, rcx
  shr r9, 3
  cmp r9, 8
  jae .L_mw_count_matching_lines_u8_base_bb65
  mov r14, rbp
  add r14, r9
  mov ecx, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_base_bb56:
  cmp r9, r12
  jae .L_mw_count_matching_lines_u8_base_bb58
  mov rbx, r14
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_count_matching_lines_u8_base_bb59
  movzx rbx, byte ptr [rdi + rbx]
  movzx r15, byte ptr [rdx + r9]
  cmp rbx, r15
  jne .L_mw_count_matching_lines_u8_base_bb61
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_base_bb56
.L_mw_count_matching_lines_u8_base_bb61:
  xor ecx, ecx
.L_mw_count_matching_lines_u8_base_bb58:
  test rcx, rcx
  jne .L_mw_count_matching_lines_u8_base_bb63
.L_mw_count_matching_lines_u8_base_bb65:
  mov r9, r13
  jmp .L_mw_count_matching_lines_u8_base_bb52
.L_mw_count_matching_lines_u8_base_bb63:
  mov r8, r14
  mov r9, r13
.L_mw_count_matching_lines_u8_base_bb54:
  cmp r8, rsi
  jne .L_mw_count_matching_lines_u8_base_bb43
  add rbp, 8
  jmp .L_mw_count_matching_lines_u8_base_bb42
.L_mw_count_matching_lines_u8_base_bb43:
  cmp r8, rsi
  jne .L_mw_count_matching_lines_u8_base_bb85
  mov r14, r8
  mov r13, rbp
.L_mw_count_matching_lines_u8_base_bb69:
  mov r10, qword ptr [rsp]
  cmp r13, r10
  jae .L_mw_count_matching_lines_u8_base_bb71
  movzx r9, byte ptr [rdi + r13]
  mov r10, qword ptr [rsp + 8]
  cmp r9, r10
  jne .L_mw_count_matching_lines_u8_base_bb84
  mov r9, r13
  add r9, r12
  movzx r9, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp + 32]
  cmp r9, r10
  jne .L_mw_count_matching_lines_u8_base_bb84
  mov r8d, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_base_bb74:
  cmp r9, r12
  jae .L_mw_count_matching_lines_u8_base_bb76
  mov rcx, r13
  add rcx, r9
  cmp rcx, rsi
  jae .L_mw_count_matching_lines_u8_base_bb77
  movzx rcx, byte ptr [rdi + rcx]
  movzx rbx, byte ptr [rdx + r9]
  cmp rcx, rbx
  jne .L_mw_count_matching_lines_u8_base_bb79
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_base_bb74
.L_mw_count_matching_lines_u8_base_bb79:
  xor r8d, r8d
.L_mw_count_matching_lines_u8_base_bb76:
  test r8, r8
  jne .L_mw_count_matching_lines_u8_base_bb81
.L_mw_count_matching_lines_u8_base_bb84:
  add r13, 1
  jmp .L_mw_count_matching_lines_u8_base_bb69
.L_mw_count_matching_lines_u8_base_bb81:
  mov r14, r13
.L_mw_count_matching_lines_u8_base_bb71:
  mov r8, r14
  mov rbp, r13
.L_mw_count_matching_lines_u8_base_bb85:
  mov r9, r8
  jmp .L_mw_count_matching_lines_u8_base_bb86
.L_mw_count_matching_lines_u8_base_bb77:
  mov r8d, 0
  jmp .L_mw_count_matching_lines_u8_base_bb76
.L_mw_count_matching_lines_u8_base_bb59:
  mov ecx, 0
  jmp .L_mw_count_matching_lines_u8_base_bb58
.L_mw_count_matching_lines_u8_base_bb18:
  xor eax, eax
  add rsp, 64
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_matching_lines_u8_base_bb1:
  xor eax, eax
  add rsp, 64
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_count_matching_lines_u8_base, .-mw_count_matching_lines_u8_base

.section .note.GNU-stack,"",@progbits
