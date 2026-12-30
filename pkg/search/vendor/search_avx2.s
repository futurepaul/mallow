.intel_syntax noprefix
.text

.globl mw_memchr_u8_avx2
.type mw_memchr_u8_avx2, @function
mw_memchr_u8_avx2:
  movzx edx, dl
  xor r9d, r9d
  cmp rsi, 16
  jb .L_mw_memchr_u8_avx2_bb35
  mov r8d, edx
  vmovd xmm0, r8d
  vpbroadcastb ymm0, xmm0
.L_mw_memchr_u8_avx2_bb2:
  cmp r9, rsi
  jb .L_mw_memchr_u8_avx2_bb5
.L_mw_memchr_u8_avx2_bb18:
  cmp r9, rsi
  jae .L_mw_memchr_u8_avx2_bb19
  mov r8, rsi
  sub r8, r9
  cmp r8, 32
  jb .L_mw_memchr_u8_avx2_bb19
  vmovdqu ymm1, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm0
  vpmovmskb r8d, ymm1
  test r8, r8
  jne .L_mw_memchr_u8_avx2_bb24
  add r9, 32
  jmp .L_mw_memchr_u8_avx2_bb18
.L_mw_memchr_u8_avx2_bb24:
  tzcnt r8d, r8d
  vzeroupper
  add r8, r9
  mov rax, r8
  ret
.L_mw_memchr_u8_avx2_bb19:
  cmp r9, rsi
  jae .L_mw_memchr_u8_avx2_bb33
  mov r8, rsi
  sub r8, r9
  cmp r8, 16
  jb .L_mw_memchr_u8_avx2_bb33
  vmovdqu xmm1, xmmword ptr [rdi + r9]
  vpcmpeqb xmm1, xmm1, xmm0
  vpmovmskb r8d, xmm1
  test r8, r8
  je .L_mw_memchr_u8_avx2_bb31
  tzcnt r8d, r8d
  add r8, r9
  cmp r8, rsi
  jbe .L_mw_memchr_u8_avx2_bb29
.L_mw_memchr_u8_avx2_bb31:
  add r9, 16
.L_mw_memchr_u8_avx2_bb33:
  vzeroupper
.L_mw_memchr_u8_avx2_bb35:
  cmp r9, rsi
  jae .L_mw_memchr_u8_avx2_bb37
  movzx r8, byte ptr [rdi + r9]
  cmp r8, rdx
  je .L_mw_memchr_u8_avx2_bb38
  add r9, 1
  jmp .L_mw_memchr_u8_avx2_bb35
.L_mw_memchr_u8_avx2_bb38:
  mov rax, r9
  ret
.L_mw_memchr_u8_avx2_bb37:
  mov rax, rsi
  ret
.L_mw_memchr_u8_avx2_bb29:
  vzeroupper
  mov rax, r8
  ret
.L_mw_memchr_u8_avx2_bb5:
  mov r8, rsi
  sub r8, r9
  cmp r8, 128
  jb .L_mw_memchr_u8_avx2_bb18
  vmovdqu ymm1, ymmword ptr [rdi + r9]
  vmovdqu ymm2, ymmword ptr [rdi + r9 + 32]
  vmovdqu ymm3, ymmword ptr [rdi + r9 + 64]
  vmovdqu ymm4, ymmword ptr [rdi + r9 + 96]
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm3, ymm3, ymm0
  vpcmpeqb ymm4, ymm4, ymm0
  vpor ymm5, ymm1, ymm2
  vpor ymm6, ymm3, ymm4
  vpor ymm5, ymm5, ymm6
  vpmovmskb r8d, ymm5
  test r8, r8
  je .L_mw_memchr_u8_avx2_bb17
  vpmovmskb r8d, ymm1
  test r8, r8
  jne .L_mw_memchr_u8_avx2_bb9
  vpmovmskb r8d, ymm2
  test r8, r8
  jne .L_mw_memchr_u8_avx2_bb11
  vpmovmskb r8d, ymm3
  test r8, r8
  jne .L_mw_memchr_u8_avx2_bb13
  vpmovmskb r8d, ymm4
  test r8, r8
  jne .L_mw_memchr_u8_avx2_bb15
.L_mw_memchr_u8_avx2_bb17:
  add r9, 128
  jmp .L_mw_memchr_u8_avx2_bb2
.L_mw_memchr_u8_avx2_bb15:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 96
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx2_bb13:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 64
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx2_bb11:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 32
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx2_bb9:
  tzcnt r8d, r8d
  vzeroupper
  add r8, r9
  mov rax, r8
  ret
.size mw_memchr_u8_avx2, .-mw_memchr_u8_avx2

.globl mw_count_byte_u8_avx2
.type mw_count_byte_u8_avx2, @function
mw_count_byte_u8_avx2:
  push rbx
  push r12
  push r13
  movzx edx, dl
  xor r8d, r8d
  xor r9d, r9d
  cmp rsi, 16
  jb .L_mw_count_byte_u8_avx2_bb19
  mov ecx, edx
  vmovd xmm0, ecx
  vpbroadcastb ymm0, xmm0
  mov r10, r8
  mov r8, r9
  mov r9, r10
.L_mw_count_byte_u8_avx2_bb2:
  cmp r9, rsi
  jae .L_mw_count_byte_u8_avx2_bb4
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 128
  jb .L_mw_count_byte_u8_avx2_bb6
  vmovdqu ymm1, ymmword ptr [rdi + r9]
  vmovdqu ymm2, ymmword ptr [rdi + r9 + 32]
  vmovdqu ymm3, ymmword ptr [rdi + r9 + 64]
  vmovdqu ymm4, ymmword ptr [rdi + r9 + 96]
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm3, ymm3, ymm0
  vpcmpeqb ymm4, ymm4, ymm0
  vpmovmskb ecx, ymm1
  vpmovmskb ebx, ymm2
  vpmovmskb r12d, ymm3
  vpmovmskb r13d, ymm4
  popcnt ecx, ecx
  popcnt ebx, ebx
  popcnt r12d, r12d
  popcnt r13d, r13d
  add ecx, ebx
  add ecx, r12d
  add ecx, r13d
  add r8, rcx
  add r9, 128
  jmp .L_mw_count_byte_u8_avx2_bb2
.L_mw_count_byte_u8_avx2_bb6:
  mov r10, r9
  mov r9, r8
  mov r8, r10
.L_mw_count_byte_u8_avx2_bb8:
  cmp r8, rsi
  jae .L_mw_count_byte_u8_avx2_bb9
  mov rcx, rsi
  sub rcx, r8
  cmp rcx, 32
  jb .L_mw_count_byte_u8_avx2_bb9
  vmovdqu ymm1, ymmword ptr [rdi + r8]
  vpcmpeqb ymm1, ymm1, ymm0
  vpmovmskb ecx, ymm1
  popcnt ecx, ecx
  add r9, rcx
  add r8, 32
  jmp .L_mw_count_byte_u8_avx2_bb8
.L_mw_count_byte_u8_avx2_bb9:
  cmp r8, rsi
  jae .L_mw_count_byte_u8_avx2_bb17
  mov rcx, rsi
  sub rcx, r8
  cmp rcx, 16
  jb .L_mw_count_byte_u8_avx2_bb17
  vmovdqu xmm1, xmmword ptr [rdi + r8]
  vpcmpeqb xmm1, xmm1, xmm0
  vpmovmskb ecx, xmm1
  popcnt ecx, ecx
  add r9, rcx
  add r8, 16
.L_mw_count_byte_u8_avx2_bb17:
  vzeroupper
.L_mw_count_byte_u8_avx2_bb19:
  cmp r8, rsi
  jae .L_mw_count_byte_u8_avx2_bb21
  movzx rcx, byte ptr [rdi + r8]
  cmp rcx, rdx
  jne .L_mw_count_byte_u8_avx2_bb23
  add r9, 1
.L_mw_count_byte_u8_avx2_bb23:
  add r8, 1
  jmp .L_mw_count_byte_u8_avx2_bb19
.L_mw_count_byte_u8_avx2_bb21:
  mov rax, r9
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_byte_u8_avx2_bb4:
  mov r10, r9
  mov r9, r8
  mov r8, r10
  jmp .L_mw_count_byte_u8_avx2_bb8
.size mw_count_byte_u8_avx2, .-mw_count_byte_u8_avx2

.globl mw_find_literal_u8_avx2
.type mw_find_literal_u8_avx2, @function
mw_find_literal_u8_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  test rcx, rcx
  je .L_mw_find_literal_u8_avx2_bb1
  cmp rcx, rsi
  ja .L_mw_find_literal_u8_avx2_bb3
  xor r9d, r9d
  movzx rax, byte ptr [rdx + r9]
  mov qword ptr [rsp], rax
  mov r8, rcx
  sub r8, 1
  xor r9d, r9d
  test r8, r8
  jne .L_mw_find_literal_u8_avx2_bb45
  cmp rsi, 16
  jb .L_mw_find_literal_u8_avx2_bb40
  mov rax, qword ptr [rsp]
  mov r8d, eax
  vmovd xmm0, r8d
  vpbroadcastb ymm0, xmm0
.L_mw_find_literal_u8_avx2_bb7:
  cmp r9, rsi
  jb .L_mw_find_literal_u8_avx2_bb10
.L_mw_find_literal_u8_avx2_bb23:
  cmp r9, rsi
  jae .L_mw_find_literal_u8_avx2_bb24
  mov r8, rsi
  sub r8, r9
  cmp r8, 32
  jb .L_mw_find_literal_u8_avx2_bb24
  vmovdqu ymm1, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm0
  vpmovmskb r8d, ymm1
  test r8, r8
  jne .L_mw_find_literal_u8_avx2_bb29
  add r9, 32
  jmp .L_mw_find_literal_u8_avx2_bb23
.L_mw_find_literal_u8_avx2_bb29:
  tzcnt r8d, r8d
  vzeroupper
  add r8, r9
  mov rax, r8
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb24:
  cmp r9, rsi
  jae .L_mw_find_literal_u8_avx2_bb38
  mov r8, rsi
  sub r8, r9
  cmp r8, 16
  jb .L_mw_find_literal_u8_avx2_bb38
  vmovdqu xmm1, xmmword ptr [rdi + r9]
  vpcmpeqb xmm1, xmm1, xmm0
  vpmovmskb r8d, xmm1
  test r8, r8
  je .L_mw_find_literal_u8_avx2_bb36
  tzcnt r8d, r8d
  add r8, r9
  cmp r8, rsi
  jbe .L_mw_find_literal_u8_avx2_bb34
.L_mw_find_literal_u8_avx2_bb36:
  add r9, 16
.L_mw_find_literal_u8_avx2_bb38:
  vzeroupper
.L_mw_find_literal_u8_avx2_bb40:
  cmp r9, rsi
  jae .L_mw_find_literal_u8_avx2_bb42
  movzx r8, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp]
  cmp r8, r10
  je .L_mw_find_literal_u8_avx2_bb43
  add r9, 1
  jmp .L_mw_find_literal_u8_avx2_bb40
.L_mw_find_literal_u8_avx2_bb43:
  mov rax, r9
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb42:
  mov rax, rsi
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb34:
  vzeroupper
  mov rax, r8
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb10:
  mov r8, rsi
  sub r8, r9
  cmp r8, 128
  jb .L_mw_find_literal_u8_avx2_bb23
  vmovdqu ymm1, ymmword ptr [rdi + r9]
  vmovdqu ymm2, ymmword ptr [rdi + r9 + 32]
  vmovdqu ymm3, ymmword ptr [rdi + r9 + 64]
  vmovdqu ymm4, ymmword ptr [rdi + r9 + 96]
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm3, ymm3, ymm0
  vpcmpeqb ymm4, ymm4, ymm0
  vpor ymm5, ymm1, ymm2
  vpor ymm6, ymm3, ymm4
  vpor ymm5, ymm5, ymm6
  vpmovmskb r8d, ymm5
  test r8, r8
  je .L_mw_find_literal_u8_avx2_bb22
  vpmovmskb r8d, ymm1
  test r8, r8
  jne .L_mw_find_literal_u8_avx2_bb14
  vpmovmskb r8d, ymm2
  test r8, r8
  jne .L_mw_find_literal_u8_avx2_bb16
  vpmovmskb r8d, ymm3
  test r8, r8
  jne .L_mw_find_literal_u8_avx2_bb18
  vpmovmskb r8d, ymm4
  test r8, r8
  jne .L_mw_find_literal_u8_avx2_bb20
.L_mw_find_literal_u8_avx2_bb22:
  add r9, 128
  jmp .L_mw_find_literal_u8_avx2_bb7
.L_mw_find_literal_u8_avx2_bb20:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 96
  add r9, r8
  mov rax, r9
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb18:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 64
  add r9, r8
  mov rax, r9
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb16:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 32
  add r9, r8
  mov rax, r9
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb14:
  tzcnt r8d, r8d
  vzeroupper
  add r8, r9
  mov rax, r8
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb45:
  movzx rax, byte ptr [rdx + r8]
  mov qword ptr [rsp + 8], rax
  mov rbp, rsi
  sub rbp, r8
  cmp rbp, 16
  jb .L_mw_find_literal_u8_avx2_bb155
  mov rax, qword ptr [rsp]
  mov ecx, eax
  mov rax, qword ptr [rsp + 8]
  mov ebx, eax
  vmovd xmm0, ecx
  vpbroadcastb ymm0, xmm0
  vmovd xmm7, ebx
  vpbroadcastb ymm7, xmm7
  mov r14, r9
.L_mw_find_literal_u8_avx2_bb47:
  cmp r14, rbp
  jae .L_mw_find_literal_u8_avx2_bb49
  mov r9, rbp
  sub r9, r14
  cmp r9, 128
  jb .L_mw_find_literal_u8_avx2_bb51
  mov r9, r14
  add r9, r8
  mov rcx, rsi
  sub rcx, r14
  cmp rcx, 128
  jb .L_mw_find_literal_u8_avx2_bb53
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 128
  jb .L_mw_find_literal_u8_avx2_bb55
  vmovdqu ymm1, ymmword ptr [rdi + r14]
  vmovdqu ymm5, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm7
  vpand ymm1, ymm1, ymm5
  vmovdqu ymm2, ymmword ptr [rdi + r14 + 32]
  vmovdqu ymm5, ymmword ptr [rdi + r9 + 32]
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm5, ymm5, ymm7
  vpand ymm2, ymm2, ymm5
  vmovdqu ymm3, ymmword ptr [rdi + r14 + 64]
  vmovdqu ymm5, ymmword ptr [rdi + r9 + 64]
  vpcmpeqb ymm3, ymm3, ymm0
  vpcmpeqb ymm5, ymm5, ymm7
  vpand ymm3, ymm3, ymm5
  vmovdqu ymm4, ymmword ptr [rdi + r14 + 96]
  vmovdqu ymm5, ymmword ptr [rdi + r9 + 96]
  vpcmpeqb ymm4, ymm4, ymm0
  vpcmpeqb ymm5, ymm5, ymm7
  vpand ymm4, ymm4, ymm5
  vpor ymm5, ymm1, ymm2
  vpor ymm6, ymm3, ymm4
  vpor ymm5, ymm5, ymm6
  vpmovmskb r9d, ymm5
  test r9, r9
  je .L_mw_find_literal_u8_avx2_bb106
  vpmovmskb r9d, ymm1
.L_mw_find_literal_u8_avx2_bb58:
  test r9, r9
  je .L_mw_find_literal_u8_avx2_bb60
  tzcnt ecx, r9d
  mov eax, 1
  mov ebx, eax
  mov rax, r9
  sub eax, ebx
  mov rbx, rax
  and r9d, ebx
  mov r15, r9
  mov r13, r14
  add r13, rcx
  mov ecx, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx2_bb61:
  cmp r9, r8
  jae .L_mw_find_literal_u8_avx2_bb63
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx2_bb64
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx2_bb66
  add r9, 1
  jmp .L_mw_find_literal_u8_avx2_bb61
.L_mw_find_literal_u8_avx2_bb66:
  xor ecx, ecx
.L_mw_find_literal_u8_avx2_bb63:
  test rcx, rcx
  jne .L_mw_find_literal_u8_avx2_bb68
  mov r9, r15
  jmp .L_mw_find_literal_u8_avx2_bb58
.L_mw_find_literal_u8_avx2_bb68:
  vzeroupper
  mov rax, r13
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb64:
  mov ecx, 0
  jmp .L_mw_find_literal_u8_avx2_bb63
.L_mw_find_literal_u8_avx2_bb60:
  vpmovmskb r9d, ymm2
.L_mw_find_literal_u8_avx2_bb70:
  test r9, r9
  je .L_mw_find_literal_u8_avx2_bb72
  tzcnt ecx, r9d
  mov eax, 1
  mov ebx, eax
  mov rax, r9
  sub eax, ebx
  mov rbx, rax
  and r9d, ebx
  mov r15, r9
  mov r9, r14
  add r9, 32
  mov r13, r9
  add r13, rcx
  mov ecx, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx2_bb73:
  cmp r9, r8
  jae .L_mw_find_literal_u8_avx2_bb75
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx2_bb76
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx2_bb78
  add r9, 1
  jmp .L_mw_find_literal_u8_avx2_bb73
.L_mw_find_literal_u8_avx2_bb78:
  xor ecx, ecx
.L_mw_find_literal_u8_avx2_bb75:
  test rcx, rcx
  jne .L_mw_find_literal_u8_avx2_bb80
  mov r9, r15
  jmp .L_mw_find_literal_u8_avx2_bb70
.L_mw_find_literal_u8_avx2_bb80:
  vzeroupper
  mov rax, r13
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb76:
  mov ecx, 0
  jmp .L_mw_find_literal_u8_avx2_bb75
.L_mw_find_literal_u8_avx2_bb72:
  vpmovmskb r9d, ymm3
.L_mw_find_literal_u8_avx2_bb82:
  test r9, r9
  je .L_mw_find_literal_u8_avx2_bb84
  tzcnt ecx, r9d
  mov eax, 1
  mov ebx, eax
  mov rax, r9
  sub eax, ebx
  mov rbx, rax
  and r9d, ebx
  mov r15, r9
  mov r9, r14
  add r9, 64
  mov r13, r9
  add r13, rcx
  mov ecx, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx2_bb85:
  cmp r9, r8
  jae .L_mw_find_literal_u8_avx2_bb87
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx2_bb88
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx2_bb90
  add r9, 1
  jmp .L_mw_find_literal_u8_avx2_bb85
.L_mw_find_literal_u8_avx2_bb90:
  xor ecx, ecx
.L_mw_find_literal_u8_avx2_bb87:
  test rcx, rcx
  jne .L_mw_find_literal_u8_avx2_bb92
  mov r9, r15
  jmp .L_mw_find_literal_u8_avx2_bb82
.L_mw_find_literal_u8_avx2_bb92:
  vzeroupper
  mov rax, r13
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb88:
  mov ecx, 0
  jmp .L_mw_find_literal_u8_avx2_bb87
.L_mw_find_literal_u8_avx2_bb84:
  vpmovmskb r9d, ymm4
.L_mw_find_literal_u8_avx2_bb94:
  test r9, r9
  je .L_mw_find_literal_u8_avx2_bb106
  tzcnt ecx, r9d
  mov eax, 1
  mov ebx, eax
  mov rax, r9
  sub eax, ebx
  mov rbx, rax
  and r9d, ebx
  mov r15, r9
  mov r9, r14
  add r9, 96
  mov r13, r9
  add r13, rcx
  mov ecx, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx2_bb97:
  cmp r9, r8
  jae .L_mw_find_literal_u8_avx2_bb99
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx2_bb100
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx2_bb102
  add r9, 1
  jmp .L_mw_find_literal_u8_avx2_bb97
.L_mw_find_literal_u8_avx2_bb102:
  xor ecx, ecx
.L_mw_find_literal_u8_avx2_bb99:
  test rcx, rcx
  jne .L_mw_find_literal_u8_avx2_bb104
  mov r9, r15
  jmp .L_mw_find_literal_u8_avx2_bb94
.L_mw_find_literal_u8_avx2_bb104:
  vzeroupper
  mov rax, r13
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb100:
  mov ecx, 0
  jmp .L_mw_find_literal_u8_avx2_bb99
.L_mw_find_literal_u8_avx2_bb106:
  add r14, 128
  jmp .L_mw_find_literal_u8_avx2_bb47
.L_mw_find_literal_u8_avx2_bb55:
  mov r15, r14
.L_mw_find_literal_u8_avx2_bb107:
  cmp r15, rbp
  jae .L_mw_find_literal_u8_avx2_bb108
  mov r9, rbp
  sub r9, r15
  cmp r9, 32
  jb .L_mw_find_literal_u8_avx2_bb108
  mov r9, r15
  add r9, r8
  mov rcx, rsi
  sub rcx, r15
  cmp rcx, 32
  jb .L_mw_find_literal_u8_avx2_bb108
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 32
  jb .L_mw_find_literal_u8_avx2_bb108
  vmovdqu ymm1, ymmword ptr [rdi + r15]
  vmovdqu ymm5, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm7
  vpand ymm1, ymm1, ymm5
  vpmovmskb r9d, ymm1
.L_mw_find_literal_u8_avx2_bb117:
  test r9, r9
  je .L_mw_find_literal_u8_avx2_bb119
  tzcnt ecx, r9d
  mov eax, 1
  mov ebx, eax
  mov rax, r9
  sub eax, ebx
  mov rbx, rax
  and r9d, ebx
  mov r14, r9
  mov r13, r15
  add r13, rcx
  mov ecx, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx2_bb120:
  cmp r9, r8
  jae .L_mw_find_literal_u8_avx2_bb122
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx2_bb123
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx2_bb125
  add r9, 1
  jmp .L_mw_find_literal_u8_avx2_bb120
.L_mw_find_literal_u8_avx2_bb125:
  xor ecx, ecx
.L_mw_find_literal_u8_avx2_bb122:
  test rcx, rcx
  jne .L_mw_find_literal_u8_avx2_bb127
  mov r9, r14
  jmp .L_mw_find_literal_u8_avx2_bb117
.L_mw_find_literal_u8_avx2_bb127:
  vzeroupper
  mov rax, r13
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb123:
  mov ecx, 0
  jmp .L_mw_find_literal_u8_avx2_bb122
.L_mw_find_literal_u8_avx2_bb119:
  add r15, 32
  jmp .L_mw_find_literal_u8_avx2_bb107
.L_mw_find_literal_u8_avx2_bb108:
  cmp r15, rbp
  jae .L_mw_find_literal_u8_avx2_bb154
  mov r9, rbp
  sub r9, r15
  cmp r9, 16
  jb .L_mw_find_literal_u8_avx2_bb154
  mov r9, r15
  add r9, r8
  cmp r15, rsi
  jae .L_mw_find_literal_u8_avx2_bb154
  mov rcx, rsi
  sub rcx, r15
  cmp rcx, 16
  jb .L_mw_find_literal_u8_avx2_bb154
  cmp r9, rsi
  jae .L_mw_find_literal_u8_avx2_bb154
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 16
  jb .L_mw_find_literal_u8_avx2_bb154
  vmovdqu xmm1, xmmword ptr [rdi + r15]
  vmovdqu xmm5, xmmword ptr [rdi + r9]
  vpcmpeqb xmm1, xmm1, xmm0
  vpcmpeqb xmm5, xmm5, xmm7
  vpand xmm1, xmm1, xmm5
  vpmovmskb r9d, xmm1
.L_mw_find_literal_u8_avx2_bb135:
  test r9, r9
  je .L_mw_find_literal_u8_avx2_bb137
  tzcnt ecx, r9d
  mov eax, 1
  mov ebx, eax
  mov rax, r9
  sub eax, ebx
  mov rbx, rax
  and r9d, ebx
  mov r14, r9
  mov r13, r15
  add r13, rcx
  mov ecx, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx2_bb138:
  cmp r9, r8
  jae .L_mw_find_literal_u8_avx2_bb140
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx2_bb141
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx2_bb143
  add r9, 1
  jmp .L_mw_find_literal_u8_avx2_bb138
.L_mw_find_literal_u8_avx2_bb143:
  xor ecx, ecx
.L_mw_find_literal_u8_avx2_bb140:
  test rcx, rcx
  je .L_mw_find_literal_u8_avx2_bb148
  cmp r13, rsi
  jbe .L_mw_find_literal_u8_avx2_bb146
.L_mw_find_literal_u8_avx2_bb148:
  mov r9, r14
  jmp .L_mw_find_literal_u8_avx2_bb135
.L_mw_find_literal_u8_avx2_bb146:
  vzeroupper
  mov rax, r13
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb141:
  mov ecx, 0
  jmp .L_mw_find_literal_u8_avx2_bb140
.L_mw_find_literal_u8_avx2_bb137:
  add r15, 16
.L_mw_find_literal_u8_avx2_bb154:
  vzeroupper
  mov r9, r15
.L_mw_find_literal_u8_avx2_bb155:
  mov r13, r9
.L_mw_find_literal_u8_avx2_bb156:
  cmp r13, rbp
  jae .L_mw_find_literal_u8_avx2_bb158
  movzx r9, byte ptr [rdi + r13]
  mov r10, qword ptr [rsp]
  cmp r9, r10
  jne .L_mw_find_literal_u8_avx2_bb171
  mov r9, r13
  add r9, r8
  movzx r9, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp + 8]
  cmp r9, r10
  jne .L_mw_find_literal_u8_avx2_bb171
  mov ecx, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx2_bb161:
  cmp r9, r8
  jae .L_mw_find_literal_u8_avx2_bb163
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx2_bb164
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx2_bb166
  add r9, 1
  jmp .L_mw_find_literal_u8_avx2_bb161
.L_mw_find_literal_u8_avx2_bb166:
  xor ecx, ecx
.L_mw_find_literal_u8_avx2_bb163:
  test rcx, rcx
  jne .L_mw_find_literal_u8_avx2_bb168
.L_mw_find_literal_u8_avx2_bb171:
  add r13, 1
  jmp .L_mw_find_literal_u8_avx2_bb156
.L_mw_find_literal_u8_avx2_bb168:
  mov rax, r13
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb164:
  mov ecx, 0
  jmp .L_mw_find_literal_u8_avx2_bb163
.L_mw_find_literal_u8_avx2_bb158:
  mov rax, rsi
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb53:
  mov r15, r14
  jmp .L_mw_find_literal_u8_avx2_bb107
.L_mw_find_literal_u8_avx2_bb51:
  mov r15, r14
  jmp .L_mw_find_literal_u8_avx2_bb107
.L_mw_find_literal_u8_avx2_bb49:
  mov r15, r14
  jmp .L_mw_find_literal_u8_avx2_bb107
.L_mw_find_literal_u8_avx2_bb3:
  mov rax, rsi
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx2_bb1:
  xor eax, eax
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_find_literal_u8_avx2, .-mw_find_literal_u8_avx2

.globl mw_count_matching_lines_u8_avx2
.type mw_count_matching_lines_u8_avx2, @function
mw_count_matching_lines_u8_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 48
  test rsi, rsi
  je .L_mw_count_matching_lines_u8_avx2_bb1
  xor r9d, r9d
  mov eax, 10
  mov r8d, eax
  vmovd xmm0, r8d
  vpbroadcastb ymm0, xmm0
  test rcx, rcx
  jne .L_mw_count_matching_lines_u8_avx2_bb23
  xor r8d, r8d
  mov r10, r8
  mov r8, r9
  mov r9, r10
.L_mw_count_matching_lines_u8_avx2_bb4:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb6
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 128
  jb .L_mw_count_matching_lines_u8_avx2_bb8
  vmovdqu ymm1, ymmword ptr [rdi + r9]
  vmovdqu ymm2, ymmword ptr [rdi + r9 + 32]
  vmovdqu ymm3, ymmword ptr [rdi + r9 + 64]
  vmovdqu ymm4, ymmword ptr [rdi + r9 + 96]
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm3, ymm3, ymm0
  vpcmpeqb ymm4, ymm4, ymm0
  vpmovmskb ecx, ymm1
  vpmovmskb edx, ymm2
  vpmovmskb ebx, ymm3
  vpmovmskb r12d, ymm4
  popcnt ecx, ecx
  popcnt edx, edx
  popcnt ebx, ebx
  popcnt r12d, r12d
  add ecx, edx
  add ecx, ebx
  add ecx, r12d
  add r8, rcx
  add r9, 128
  jmp .L_mw_count_matching_lines_u8_avx2_bb4
.L_mw_count_matching_lines_u8_avx2_bb8:
  mov r10, r9
  mov r9, r8
  mov r8, r10
.L_mw_count_matching_lines_u8_avx2_bb10:
  cmp r8, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb11
  mov rcx, rsi
  sub rcx, r8
  cmp rcx, 32
  jb .L_mw_count_matching_lines_u8_avx2_bb11
  vmovdqu ymm1, ymmword ptr [rdi + r8]
  vpcmpeqb ymm1, ymm1, ymm0
  vpmovmskb ecx, ymm1
  popcnt ecx, ecx
  add r9, rcx
  add r8, 32
  jmp .L_mw_count_matching_lines_u8_avx2_bb10
.L_mw_count_matching_lines_u8_avx2_bb11:
  vzeroupper
.L_mw_count_matching_lines_u8_avx2_bb16:
  cmp r8, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb18
  movzx rcx, byte ptr [rdi + r8]
  cmp rcx, 10
  jne .L_mw_count_matching_lines_u8_avx2_bb20
  add r9, 1
.L_mw_count_matching_lines_u8_avx2_bb20:
  add r8, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb16
.L_mw_count_matching_lines_u8_avx2_bb18:
  mov r8, rsi
  sub r8, 1
  movzx r8, byte ptr [rdi + r8]
  cmp r8, 10
  je .L_mw_count_matching_lines_u8_avx2_bb22
  add r9, 1
.L_mw_count_matching_lines_u8_avx2_bb22:
  mov rax, r9
  add rsp, 48
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_matching_lines_u8_avx2_bb6:
  mov r10, r9
  mov r9, r8
  mov r8, r10
  jmp .L_mw_count_matching_lines_u8_avx2_bb10
.L_mw_count_matching_lines_u8_avx2_bb23:
  cmp rcx, rsi
  ja .L_mw_count_matching_lines_u8_avx2_bb24
  xor r8d, r8d
  movzx rax, byte ptr [rdx + r8]
  mov qword ptr [rsp + 8], rax
  mov r8, rcx
  sub r8, 1
  movzx rax, byte ptr [rdx + r8]
  mov qword ptr [rsp + 16], rax
  mov rax, rsi
  sub rax, r8
  mov qword ptr [rsp], rax
  mov rax, qword ptr [rsp + 8]
  mov ecx, eax
  mov rax, qword ptr [rsp + 16]
  mov ebx, eax
  vmovd xmm5, ecx
  vpbroadcastb ymm5, xmm5
  vmovd xmm6, ebx
  vpbroadcastb ymm6, xmm6
  xor eax, eax
  mov qword ptr [rsp + 24], rax
  mov qword ptr [rsp + 32], r9
.L_mw_count_matching_lines_u8_avx2_bb26:
  mov rax, qword ptr [rsp + 24]
  mov r10, qword ptr [rsp]
  cmp rax, r10
  jb .L_mw_count_matching_lines_u8_avx2_bb27
  mov r9, qword ptr [rsp + 32]
  jmp .L_mw_count_matching_lines_u8_avx2_bb28
.L_mw_count_matching_lines_u8_avx2_bb27:
  mov rcx, rsi
  mov r9, qword ptr [rsp + 24]
  test r8, r8
  jne .L_mw_count_matching_lines_u8_avx2_bb30
.L_mw_count_matching_lines_u8_avx2_bb31:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb32
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 128
  jb .L_mw_count_matching_lines_u8_avx2_bb32
  vmovdqu ymm1, ymmword ptr [rdi + r9]
  vmovdqu ymm2, ymmword ptr [rdi + r9 + 32]
  vmovdqu ymm3, ymmword ptr [rdi + r9 + 64]
  vmovdqu ymm4, ymmword ptr [rdi + r9 + 96]
  vpcmpeqb ymm1, ymm1, ymm5
  vpcmpeqb ymm2, ymm2, ymm5
  vpcmpeqb ymm3, ymm3, ymm5
  vpcmpeqb ymm4, ymm4, ymm5
  vpor ymm7, ymm1, ymm2
  vpor ymm8, ymm3, ymm4
  vpor ymm7, ymm7, ymm8
  vpmovmskb ebx, ymm7
  test rbx, rbx
  je .L_mw_count_matching_lines_u8_avx2_bb46
  vpmovmskb ebx, ymm1
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx2_bb38
  vpmovmskb ebx, ymm2
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx2_bb40
  vpmovmskb ebx, ymm3
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx2_bb42
  vpmovmskb ebx, ymm4
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx2_bb44
.L_mw_count_matching_lines_u8_avx2_bb46:
  add r9, 128
  jmp .L_mw_count_matching_lines_u8_avx2_bb31
.L_mw_count_matching_lines_u8_avx2_bb44:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 96
  add rbx, rcx
  mov rcx, rbx
.L_mw_count_matching_lines_u8_avx2_bb32:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb56
.L_mw_count_matching_lines_u8_avx2_bb48:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb56
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 32
  jb .L_mw_count_matching_lines_u8_avx2_bb56
  vmovdqu ymm1, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm5
  vpmovmskb ebx, ymm1
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx2_bb54
  add r9, 32
  jmp .L_mw_count_matching_lines_u8_avx2_bb48
.L_mw_count_matching_lines_u8_avx2_bb54:
  tzcnt ecx, ebx
  add rcx, r9
.L_mw_count_matching_lines_u8_avx2_bb56:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb63
.L_mw_count_matching_lines_u8_avx2_bb58:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb63
  movzx rbx, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp + 8]
  cmp rbx, r10
  je .L_mw_count_matching_lines_u8_avx2_bb61
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb58
.L_mw_count_matching_lines_u8_avx2_bb61:
  mov rcx, r9
.L_mw_count_matching_lines_u8_avx2_bb63:
  mov r10, r9
  mov r9, rcx
  mov rcx, r10
.L_mw_count_matching_lines_u8_avx2_bb176:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb177
  mov rax, qword ptr [rsp + 32]
  add rax, 1
  mov qword ptr [rsp + 32], rax
  mov rcx, rsi
.L_mw_count_matching_lines_u8_avx2_bb179:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb180
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 32
  jb .L_mw_count_matching_lines_u8_avx2_bb180
  vmovdqu ymm1, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm0
  vpmovmskb ebx, ymm1
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx2_bb185
  add r9, 32
  jmp .L_mw_count_matching_lines_u8_avx2_bb179
.L_mw_count_matching_lines_u8_avx2_bb185:
  tzcnt ecx, ebx
  add rcx, r9
.L_mw_count_matching_lines_u8_avx2_bb180:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb193
.L_mw_count_matching_lines_u8_avx2_bb188:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb193
  movzx rbx, byte ptr [rdi + r9]
  cmp rbx, 10
  je .L_mw_count_matching_lines_u8_avx2_bb191
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb188
.L_mw_count_matching_lines_u8_avx2_bb191:
  mov rcx, r9
.L_mw_count_matching_lines_u8_avx2_bb193:
  cmp rcx, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb194
  add rcx, 1
  mov qword ptr [rsp + 24], rcx
  jmp .L_mw_count_matching_lines_u8_avx2_bb26
.L_mw_count_matching_lines_u8_avx2_bb194:
  mov r9, qword ptr [rsp + 32]
.L_mw_count_matching_lines_u8_avx2_bb28:
  vzeroupper
  mov rax, r9
  add rsp, 48
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_matching_lines_u8_avx2_bb177:
  mov r9, qword ptr [rsp + 32]
  jmp .L_mw_count_matching_lines_u8_avx2_bb28
.L_mw_count_matching_lines_u8_avx2_bb42:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 64
  add rbx, rcx
  mov rcx, rbx
  jmp .L_mw_count_matching_lines_u8_avx2_bb32
.L_mw_count_matching_lines_u8_avx2_bb40:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 32
  add rbx, rcx
  mov rcx, rbx
  jmp .L_mw_count_matching_lines_u8_avx2_bb32
.L_mw_count_matching_lines_u8_avx2_bb38:
  tzcnt ecx, ebx
  add rcx, r9
  jmp .L_mw_count_matching_lines_u8_avx2_bb32
.L_mw_count_matching_lines_u8_avx2_bb30:
  mov rbx, rcx
  mov rcx, r9
.L_mw_count_matching_lines_u8_avx2_bb64:
  mov r10, qword ptr [rsp]
  cmp rcx, r10
  jae .L_mw_count_matching_lines_u8_avx2_bb65
  mov r9, qword ptr [rsp]
  sub r9, rcx
  cmp r9, 128
  jb .L_mw_count_matching_lines_u8_avx2_bb65
  mov r9, rcx
  add r9, r8
  mov r12, rsi
  sub r12, rcx
  cmp r12, 128
  jb .L_mw_count_matching_lines_u8_avx2_bb65
  mov r12, rsi
  sub r12, r9
  cmp r12, 128
  jb .L_mw_count_matching_lines_u8_avx2_bb65
  vmovdqu ymm1, ymmword ptr [rdi + rcx]
  vmovdqu ymm7, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm5
  vpcmpeqb ymm7, ymm7, ymm6
  vpand ymm1, ymm1, ymm7
  vmovdqu ymm2, ymmword ptr [rdi + rcx + 32]
  vmovdqu ymm7, ymmword ptr [rdi + r9 + 32]
  vpcmpeqb ymm2, ymm2, ymm5
  vpcmpeqb ymm7, ymm7, ymm6
  vpand ymm2, ymm2, ymm7
  vmovdqu ymm3, ymmword ptr [rdi + rcx + 64]
  vmovdqu ymm7, ymmword ptr [rdi + r9 + 64]
  vpcmpeqb ymm3, ymm3, ymm5
  vpcmpeqb ymm7, ymm7, ymm6
  vpand ymm3, ymm3, ymm7
  vmovdqu ymm4, ymmword ptr [rdi + rcx + 96]
  vmovdqu ymm7, ymmword ptr [rdi + r9 + 96]
  vpcmpeqb ymm4, ymm4, ymm5
  vpcmpeqb ymm7, ymm7, ymm6
  vpand ymm4, ymm4, ymm7
  vpor ymm7, ymm1, ymm2
  vpor ymm8, ymm3, ymm4
  vpor ymm7, ymm7, ymm8
  vpmovmskb r9d, ymm7
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx2_bb131
  vpmovmskb r9d, ymm1
.L_mw_count_matching_lines_u8_avx2_bb75:
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx2_bb77
  tzcnt r12d, r9d
  mov eax, 1
  mov r13d, eax
  mov rax, r9
  sub eax, r13d
  mov r13, rax
  mov r14, r9
  and r14d, r13d
  mov r15, rcx
  add r15, r12
  mov r12d, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx2_bb78:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx2_bb80
  mov r13, r15
  add r13, r9
  cmp r13, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb81
  movzx r13, byte ptr [rdi + r13]
  movzx rbp, byte ptr [rdx + r9]
  cmp r13, rbp
  jne .L_mw_count_matching_lines_u8_avx2_bb83
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb78
.L_mw_count_matching_lines_u8_avx2_bb83:
  xor r12d, r12d
.L_mw_count_matching_lines_u8_avx2_bb80:
  test r12, r12
  jne .L_mw_count_matching_lines_u8_avx2_bb85
  mov r9, r14
  jmp .L_mw_count_matching_lines_u8_avx2_bb75
.L_mw_count_matching_lines_u8_avx2_bb85:
  mov rbx, r15
  mov r9, r14
.L_mw_count_matching_lines_u8_avx2_bb77:
  cmp rbx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb65
  vpmovmskb r9d, ymm2
.L_mw_count_matching_lines_u8_avx2_bb89:
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx2_bb91
  tzcnt r12d, r9d
  mov eax, 1
  mov r13d, eax
  mov rax, r9
  sub eax, r13d
  mov r13, rax
  mov r14, r9
  and r14d, r13d
  mov r9, rcx
  add r9, 32
  mov r15, r9
  add r15, r12
  mov r12d, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx2_bb92:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx2_bb94
  mov r13, r15
  add r13, r9
  cmp r13, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb95
  movzx r13, byte ptr [rdi + r13]
  movzx rbp, byte ptr [rdx + r9]
  cmp r13, rbp
  jne .L_mw_count_matching_lines_u8_avx2_bb97
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb92
.L_mw_count_matching_lines_u8_avx2_bb97:
  xor r12d, r12d
.L_mw_count_matching_lines_u8_avx2_bb94:
  test r12, r12
  jne .L_mw_count_matching_lines_u8_avx2_bb99
  mov r9, r14
  jmp .L_mw_count_matching_lines_u8_avx2_bb89
.L_mw_count_matching_lines_u8_avx2_bb99:
  mov rbx, r15
  mov r9, r14
.L_mw_count_matching_lines_u8_avx2_bb91:
  cmp rbx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb65
  vpmovmskb r9d, ymm3
.L_mw_count_matching_lines_u8_avx2_bb103:
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx2_bb105
  tzcnt r12d, r9d
  mov eax, 1
  mov r13d, eax
  mov rax, r9
  sub eax, r13d
  mov r13, rax
  mov r14, r9
  and r14d, r13d
  mov r9, rcx
  add r9, 64
  mov r15, r9
  add r15, r12
  mov r12d, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx2_bb106:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx2_bb108
  mov r13, r15
  add r13, r9
  cmp r13, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb109
  movzx r13, byte ptr [rdi + r13]
  movzx rbp, byte ptr [rdx + r9]
  cmp r13, rbp
  jne .L_mw_count_matching_lines_u8_avx2_bb111
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb106
.L_mw_count_matching_lines_u8_avx2_bb111:
  xor r12d, r12d
.L_mw_count_matching_lines_u8_avx2_bb108:
  test r12, r12
  jne .L_mw_count_matching_lines_u8_avx2_bb113
  mov r9, r14
  jmp .L_mw_count_matching_lines_u8_avx2_bb103
.L_mw_count_matching_lines_u8_avx2_bb113:
  mov rbx, r15
  mov r9, r14
.L_mw_count_matching_lines_u8_avx2_bb105:
  cmp rbx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb65
  vpmovmskb r9d, ymm4
.L_mw_count_matching_lines_u8_avx2_bb117:
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx2_bb119
  tzcnt r12d, r9d
  mov eax, 1
  mov r13d, eax
  mov rax, r9
  sub eax, r13d
  mov r13, rax
  mov r14, r9
  and r14d, r13d
  mov r9, rcx
  add r9, 96
  mov r15, r9
  add r15, r12
  mov r12d, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx2_bb120:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx2_bb122
  mov r13, r15
  add r13, r9
  cmp r13, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb123
  movzx r13, byte ptr [rdi + r13]
  movzx rbp, byte ptr [rdx + r9]
  cmp r13, rbp
  jne .L_mw_count_matching_lines_u8_avx2_bb125
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb120
.L_mw_count_matching_lines_u8_avx2_bb125:
  xor r12d, r12d
.L_mw_count_matching_lines_u8_avx2_bb122:
  test r12, r12
  jne .L_mw_count_matching_lines_u8_avx2_bb127
  mov r9, r14
  jmp .L_mw_count_matching_lines_u8_avx2_bb117
.L_mw_count_matching_lines_u8_avx2_bb127:
  mov rbx, r15
  mov r9, r14
.L_mw_count_matching_lines_u8_avx2_bb119:
  cmp rbx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb65
.L_mw_count_matching_lines_u8_avx2_bb131:
  add rcx, 128
  jmp .L_mw_count_matching_lines_u8_avx2_bb64
.L_mw_count_matching_lines_u8_avx2_bb65:
  cmp rbx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb157
  mov rbp, rcx
  mov rcx, rbx
.L_mw_count_matching_lines_u8_avx2_bb133:
  mov r10, qword ptr [rsp]
  cmp rbp, r10
  jae .L_mw_count_matching_lines_u8_avx2_bb135
  mov r9, qword ptr [rsp]
  sub r9, rbp
  cmp r9, 32
  jb .L_mw_count_matching_lines_u8_avx2_bb137
  mov r9, rbp
  add r9, r8
  mov rbx, rsi
  sub rbx, rbp
  cmp rbx, 32
  jb .L_mw_count_matching_lines_u8_avx2_bb139
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 32
  jb .L_mw_count_matching_lines_u8_avx2_bb141
  vmovdqu ymm1, ymmword ptr [rdi + rbp]
  vmovdqu ymm7, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm5
  vpcmpeqb ymm7, ymm7, ymm6
  vpand ymm1, ymm1, ymm7
  vpmovmskb r9d, ymm1
.L_mw_count_matching_lines_u8_avx2_bb143:
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx2_bb145
  tzcnt ebx, r9d
  mov eax, 1
  mov r12d, eax
  mov rax, r9
  sub eax, r12d
  mov r12, rax
  mov r13, r9
  and r13d, r12d
  mov r14, rbp
  add r14, rbx
  mov ebx, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx2_bb146:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx2_bb148
  mov r12, r14
  add r12, r9
  cmp r12, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb149
  movzx r12, byte ptr [rdi + r12]
  movzx r15, byte ptr [rdx + r9]
  cmp r12, r15
  jne .L_mw_count_matching_lines_u8_avx2_bb151
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb146
.L_mw_count_matching_lines_u8_avx2_bb151:
  xor ebx, ebx
.L_mw_count_matching_lines_u8_avx2_bb148:
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx2_bb153
  mov r9, r13
  jmp .L_mw_count_matching_lines_u8_avx2_bb143
.L_mw_count_matching_lines_u8_avx2_bb153:
  mov rcx, r14
  mov r9, r13
.L_mw_count_matching_lines_u8_avx2_bb145:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb155
  add rbp, 32
  jmp .L_mw_count_matching_lines_u8_avx2_bb133
.L_mw_count_matching_lines_u8_avx2_bb155:
  mov rbx, rcx
  mov rcx, rbp
.L_mw_count_matching_lines_u8_avx2_bb157:
  cmp rbx, rsi
  jne .L_mw_count_matching_lines_u8_avx2_bb175
  mov r14, rbx
  mov r13, rcx
.L_mw_count_matching_lines_u8_avx2_bb159:
  mov r10, qword ptr [rsp]
  cmp r13, r10
  jae .L_mw_count_matching_lines_u8_avx2_bb161
  movzx r9, byte ptr [rdi + r13]
  mov r10, qword ptr [rsp + 8]
  cmp r9, r10
  jne .L_mw_count_matching_lines_u8_avx2_bb174
  mov r9, r13
  add r9, r8
  movzx r9, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp + 16]
  cmp r9, r10
  jne .L_mw_count_matching_lines_u8_avx2_bb174
  mov ecx, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx2_bb164:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx2_bb166
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_count_matching_lines_u8_avx2_bb167
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_count_matching_lines_u8_avx2_bb169
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb164
.L_mw_count_matching_lines_u8_avx2_bb169:
  xor ecx, ecx
.L_mw_count_matching_lines_u8_avx2_bb166:
  test rcx, rcx
  jne .L_mw_count_matching_lines_u8_avx2_bb171
.L_mw_count_matching_lines_u8_avx2_bb174:
  add r13, 1
  jmp .L_mw_count_matching_lines_u8_avx2_bb159
.L_mw_count_matching_lines_u8_avx2_bb171:
  mov r14, r13
.L_mw_count_matching_lines_u8_avx2_bb161:
  mov rbx, r14
  mov rcx, r13
.L_mw_count_matching_lines_u8_avx2_bb175:
  mov r9, rbx
  jmp .L_mw_count_matching_lines_u8_avx2_bb176
.L_mw_count_matching_lines_u8_avx2_bb167:
  mov ecx, 0
  jmp .L_mw_count_matching_lines_u8_avx2_bb166
.L_mw_count_matching_lines_u8_avx2_bb149:
  mov ebx, 0
  jmp .L_mw_count_matching_lines_u8_avx2_bb148
.L_mw_count_matching_lines_u8_avx2_bb141:
  mov rbx, rcx
  mov rcx, rbp
  jmp .L_mw_count_matching_lines_u8_avx2_bb157
.L_mw_count_matching_lines_u8_avx2_bb139:
  mov rbx, rcx
  mov rcx, rbp
  jmp .L_mw_count_matching_lines_u8_avx2_bb157
.L_mw_count_matching_lines_u8_avx2_bb137:
  mov rbx, rcx
  mov rcx, rbp
  jmp .L_mw_count_matching_lines_u8_avx2_bb157
.L_mw_count_matching_lines_u8_avx2_bb135:
  mov rbx, rcx
  mov rcx, rbp
  jmp .L_mw_count_matching_lines_u8_avx2_bb157
.L_mw_count_matching_lines_u8_avx2_bb123:
  mov r12d, 0
  jmp .L_mw_count_matching_lines_u8_avx2_bb122
.L_mw_count_matching_lines_u8_avx2_bb109:
  mov r12d, 0
  jmp .L_mw_count_matching_lines_u8_avx2_bb108
.L_mw_count_matching_lines_u8_avx2_bb95:
  mov r12d, 0
  jmp .L_mw_count_matching_lines_u8_avx2_bb94
.L_mw_count_matching_lines_u8_avx2_bb81:
  mov r12d, 0
  jmp .L_mw_count_matching_lines_u8_avx2_bb80
.L_mw_count_matching_lines_u8_avx2_bb24:
  vzeroupper
  xor eax, eax
  add rsp, 48
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_matching_lines_u8_avx2_bb1:
  xor eax, eax
  add rsp, 48
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_count_matching_lines_u8_avx2, .-mw_count_matching_lines_u8_avx2

.section .note.GNU-stack,"",@progbits
