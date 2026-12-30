.intel_syntax noprefix
.text

.globl mw_memchr_u8_avx512
.type mw_memchr_u8_avx512, @function
mw_memchr_u8_avx512:
  movzx edx, dl
  test rsi, rsi
  je .L_mw_memchr_u8_avx512_bb1
  xor r9d, r9d
  mov edx, edx
  vmovd xmm0, edx
  vpbroadcastb ymm0, xmm0
.L_mw_memchr_u8_avx512_bb3:
  cmp r9, rsi
  jb .L_mw_memchr_u8_avx512_bb6
.L_mw_memchr_u8_avx512_bb27:
  cmp r9, rsi
  jae .L_mw_memchr_u8_avx512_bb29
  mov r8, rsi
  sub r8, r9
  cmp r8, 64
  jb .L_mw_memchr_u8_avx512_bb31
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpmovmskb r8d, ymm1
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb33
  vpmovmskb r8d, ymm5
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb35
  add r9, 64
  jmp .L_mw_memchr_u8_avx512_bb27
.L_mw_memchr_u8_avx512_bb35:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 32
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx512_bb33:
  tzcnt r8d, r8d
  vzeroupper
  add r8, r9
  mov rax, r8
  ret
.L_mw_memchr_u8_avx512_bb31:
  mov r8, r9
.L_mw_memchr_u8_avx512_bb28:
  cmp r8, rsi
  jae .L_mw_memchr_u8_avx512_bb44
  mov rcx, rsi
  sub rcx, r8
  cmp rcx, 64
  jae .L_mw_memchr_u8_avx512_bb44
  mov r11, -1
  bzhi r11, r11, rcx
  kmovq k1, r11
  vmovdqu8 zmm1{k1}{z}, zmmword ptr [rdi + r8]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpmovmskb r9d, ymm1
  vpmovmskb edx, ymm5
  shl rdx, 32
  or r9, rdx
  mov eax, 1
  shlx rcx, rax, rcx
  sub rcx, 1
  and r9, rcx
  test r9, r9
  je .L_mw_memchr_u8_avx512_bb44
  tzcnt r9, r9
  add r8, r9
  cmp r8, rsi
  jbe .L_mw_memchr_u8_avx512_bb40
.L_mw_memchr_u8_avx512_bb44:
  vzeroupper
  mov rax, rsi
  ret
.L_mw_memchr_u8_avx512_bb40:
  vzeroupper
  mov rax, r8
  ret
.L_mw_memchr_u8_avx512_bb29:
  mov r8, r9
  jmp .L_mw_memchr_u8_avx512_bb28
.L_mw_memchr_u8_avx512_bb6:
  mov r8, rsi
  sub r8, r9
  cmp r8, 256
  jb .L_mw_memchr_u8_avx512_bb27
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vmovdqu8 zmm2, zmmword ptr [rdi + r9 + 64]
  vmovdqu8 zmm3, zmmword ptr [rdi + r9 + 128]
  vmovdqu8 zmm4, zmmword ptr [rdi + r9 + 192]
  vextracti64x4 ymm5, zmm1, 1
  vextracti64x4 ymm6, zmm2, 1
  vextracti64x4 ymm7, zmm3, 1
  vextracti64x4 ymm8, zmm4, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm6, ymm6, ymm0
  vpcmpeqb ymm3, ymm3, ymm0
  vpcmpeqb ymm7, ymm7, ymm0
  vpcmpeqb ymm4, ymm4, ymm0
  vpcmpeqb ymm8, ymm8, ymm0
  vpor ymm9, ymm1, ymm5
  vpor ymm10, ymm2, ymm6
  vpor ymm9, ymm9, ymm10
  vpor ymm10, ymm3, ymm7
  vpor ymm9, ymm9, ymm10
  vpor ymm10, ymm4, ymm8
  vpor ymm9, ymm9, ymm10
  vpmovmskb r8d, ymm9
  test r8, r8
  je .L_mw_memchr_u8_avx512_bb26
  vpmovmskb r8d, ymm1
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb10
  vpmovmskb r8d, ymm5
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb12
  vpmovmskb r8d, ymm2
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb14
  vpmovmskb r8d, ymm6
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb16
  vpmovmskb r8d, ymm3
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb18
  vpmovmskb r8d, ymm7
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb20
  vpmovmskb r8d, ymm4
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb22
  vpmovmskb r8d, ymm8
  test r8, r8
  jne .L_mw_memchr_u8_avx512_bb24
.L_mw_memchr_u8_avx512_bb26:
  add r9, 256
  jmp .L_mw_memchr_u8_avx512_bb3
.L_mw_memchr_u8_avx512_bb24:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 224
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx512_bb22:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 192
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx512_bb20:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 160
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx512_bb18:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 128
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx512_bb16:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 96
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx512_bb14:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 64
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx512_bb12:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 32
  add r9, r8
  mov rax, r9
  ret
.L_mw_memchr_u8_avx512_bb10:
  tzcnt r8d, r8d
  vzeroupper
  add r8, r9
  mov rax, r8
  ret
.L_mw_memchr_u8_avx512_bb1:
  xor eax, eax
  ret
.size mw_memchr_u8_avx512, .-mw_memchr_u8_avx512

.globl mw_count_byte_u8_avx512
.type mw_count_byte_u8_avx512, @function
mw_count_byte_u8_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  movzx edx, dl
  test rsi, rsi
  je .L_mw_count_byte_u8_avx512_bb1
  xor r9d, r9d
  xor r8d, r8d
  mov edx, edx
  vmovd xmm0, edx
  vpbroadcastb ymm0, xmm0
.L_mw_count_byte_u8_avx512_bb3:
  cmp r9, rsi
  jb .L_mw_count_byte_u8_avx512_bb6
.L_mw_count_byte_u8_avx512_bb9:
  cmp r9, rsi
  jae .L_mw_count_byte_u8_avx512_bb10
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 64
  jb .L_mw_count_byte_u8_avx512_bb10
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpmovmskb ecx, ymm1
  vpmovmskb edx, ymm5
  shl rdx, 32
  or rcx, rdx
  popcnt rcx, rcx
  add r8, rcx
  add r9, 64
  jmp .L_mw_count_byte_u8_avx512_bb9
.L_mw_count_byte_u8_avx512_bb10:
  cmp r9, rsi
  jae .L_mw_count_byte_u8_avx512_bb18
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 64
  jae .L_mw_count_byte_u8_avx512_bb18
  mov r11, -1
  bzhi r11, r11, rcx
  kmovq k1, r11
  vmovdqu8 zmm1{k1}{z}, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpmovmskb r9d, ymm1
  vpmovmskb edx, ymm5
  shl rdx, 32
  or r9, rdx
  mov eax, 1
  shlx rcx, rax, rcx
  sub rcx, 1
  and r9, rcx
  popcnt r9, r9
  add r8, r9
.L_mw_count_byte_u8_avx512_bb18:
  vzeroupper
  mov rax, r8
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_byte_u8_avx512_bb6:
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 256
  jb .L_mw_count_byte_u8_avx512_bb9
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vmovdqu8 zmm2, zmmword ptr [rdi + r9 + 64]
  vmovdqu8 zmm3, zmmword ptr [rdi + r9 + 128]
  vmovdqu8 zmm4, zmmword ptr [rdi + r9 + 192]
  vextracti64x4 ymm5, zmm1, 1
  vextracti64x4 ymm6, zmm2, 1
  vextracti64x4 ymm7, zmm3, 1
  vextracti64x4 ymm8, zmm4, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm6, ymm6, ymm0
  vpcmpeqb ymm3, ymm3, ymm0
  vpcmpeqb ymm7, ymm7, ymm0
  vpcmpeqb ymm4, ymm4, ymm0
  vpcmpeqb ymm8, ymm8, ymm0
  vpmovmskb ecx, ymm1
  vpmovmskb edx, ymm5
  vpmovmskb ebx, ymm2
  vpmovmskb r12d, ymm6
  vpmovmskb r13d, ymm3
  vpmovmskb r14d, ymm7
  vpmovmskb r15d, ymm4
  vpmovmskb ebp, ymm8
  popcnt ecx, ecx
  popcnt edx, edx
  popcnt ebx, ebx
  popcnt r12d, r12d
  popcnt r13d, r13d
  popcnt r14d, r14d
  popcnt r15d, r15d
  popcnt ebp, ebp
  add ecx, edx
  add ecx, ebx
  add ecx, r12d
  add r13d, r14d
  add r13d, r15d
  add r13d, ebp
  add rcx, r13
  add r8, rcx
  add r9, 256
  jmp .L_mw_count_byte_u8_avx512_bb3
.L_mw_count_byte_u8_avx512_bb1:
  xor eax, eax
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_count_byte_u8_avx512, .-mw_count_byte_u8_avx512

.globl mw_find_literal_u8_avx512
.type mw_find_literal_u8_avx512, @function
mw_find_literal_u8_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  test rcx, rcx
  je .L_mw_find_literal_u8_avx512_bb1
  cmp rcx, rsi
  ja .L_mw_find_literal_u8_avx512_bb3
  xor r9d, r9d
  movzx rax, byte ptr [rdx + r9]
  mov qword ptr [rsp], rax
  sub rcx, 1
  xor r9d, r9d
  test rcx, rcx
  jne .L_mw_find_literal_u8_avx512_bb48
  mov rax, qword ptr [rsp]
  mov r8d, eax
  vmovd xmm0, r8d
  vpbroadcastb ymm0, xmm0
.L_mw_find_literal_u8_avx512_bb6:
  cmp r9, rsi
  jb .L_mw_find_literal_u8_avx512_bb9
.L_mw_find_literal_u8_avx512_bb30:
  cmp r9, rsi
  jae .L_mw_find_literal_u8_avx512_bb31
  mov r8, rsi
  sub r8, r9
  cmp r8, 64
  jb .L_mw_find_literal_u8_avx512_bb31
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpmovmskb r8d, ymm1
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb36
  vpmovmskb r8d, ymm5
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb38
  add r9, 64
  jmp .L_mw_find_literal_u8_avx512_bb30
.L_mw_find_literal_u8_avx512_bb38:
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
.L_mw_find_literal_u8_avx512_bb36:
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
.L_mw_find_literal_u8_avx512_bb31:
  cmp r9, rsi
  jae .L_mw_find_literal_u8_avx512_bb47
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 64
  jae .L_mw_find_literal_u8_avx512_bb47
  mov r11, -1
  bzhi r11, r11, rcx
  kmovq k1, r11
  vmovdqu8 zmm1{k1}{z}, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpmovmskb r8d, ymm1
  vpmovmskb edx, ymm5
  shl rdx, 32
  or r8, rdx
  mov eax, 1
  shlx rcx, rax, rcx
  sub rcx, 1
  and r8, rcx
  test r8, r8
  je .L_mw_find_literal_u8_avx512_bb47
  tzcnt r8, r8
  add r9, r8
  cmp r9, rsi
  jbe .L_mw_find_literal_u8_avx512_bb43
.L_mw_find_literal_u8_avx512_bb47:
  vzeroupper
  mov rax, rsi
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx512_bb43:
  vzeroupper
  mov rax, r9
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx512_bb9:
  mov r8, rsi
  sub r8, r9
  cmp r8, 256
  jb .L_mw_find_literal_u8_avx512_bb30
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vmovdqu8 zmm2, zmmword ptr [rdi + r9 + 64]
  vmovdqu8 zmm3, zmmword ptr [rdi + r9 + 128]
  vmovdqu8 zmm4, zmmword ptr [rdi + r9 + 192]
  vextracti64x4 ymm5, zmm1, 1
  vextracti64x4 ymm6, zmm2, 1
  vextracti64x4 ymm7, zmm3, 1
  vextracti64x4 ymm8, zmm4, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm6, ymm6, ymm0
  vpcmpeqb ymm3, ymm3, ymm0
  vpcmpeqb ymm7, ymm7, ymm0
  vpcmpeqb ymm4, ymm4, ymm0
  vpcmpeqb ymm8, ymm8, ymm0
  vpor ymm9, ymm1, ymm5
  vpor ymm10, ymm2, ymm6
  vpor ymm9, ymm9, ymm10
  vpor ymm10, ymm3, ymm7
  vpor ymm9, ymm9, ymm10
  vpor ymm10, ymm4, ymm8
  vpor ymm9, ymm9, ymm10
  vpmovmskb r8d, ymm9
  test r8, r8
  je .L_mw_find_literal_u8_avx512_bb29
  vpmovmskb r8d, ymm1
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb13
  vpmovmskb r8d, ymm5
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb15
  vpmovmskb r8d, ymm2
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb17
  vpmovmskb r8d, ymm6
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb19
  vpmovmskb r8d, ymm3
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb21
  vpmovmskb r8d, ymm7
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb23
  vpmovmskb r8d, ymm4
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb25
  vpmovmskb r8d, ymm8
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb27
.L_mw_find_literal_u8_avx512_bb29:
  add r9, 256
  jmp .L_mw_find_literal_u8_avx512_bb6
.L_mw_find_literal_u8_avx512_bb27:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 224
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
.L_mw_find_literal_u8_avx512_bb25:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 192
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
.L_mw_find_literal_u8_avx512_bb23:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 160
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
.L_mw_find_literal_u8_avx512_bb21:
  tzcnt r8d, r8d
  vzeroupper
  add r9, 128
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
.L_mw_find_literal_u8_avx512_bb19:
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
.L_mw_find_literal_u8_avx512_bb17:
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
.L_mw_find_literal_u8_avx512_bb15:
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
.L_mw_find_literal_u8_avx512_bb13:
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
.L_mw_find_literal_u8_avx512_bb48:
  movzx rax, byte ptr [rdx + rcx]
  mov qword ptr [rsp + 8], rax
  mov rbp, rsi
  sub rbp, rcx
  mov rax, qword ptr [rsp]
  mov r8d, eax
  mov rax, qword ptr [rsp + 8]
  mov ebx, eax
  vmovd xmm0, r8d
  vpbroadcastb ymm0, xmm0
  vmovd xmm11, ebx
  vpbroadcastb ymm11, xmm11
  mov r14, r9
.L_mw_find_literal_u8_avx512_bb49:
  cmp r14, rbp
  jae .L_mw_find_literal_u8_avx512_bb51
  mov r9, rbp
  sub r9, r14
  cmp r9, 128
  jb .L_mw_find_literal_u8_avx512_bb53
  mov r9, r14
  add r9, rcx
  mov r8, rsi
  sub r8, r14
  cmp r8, 128
  jb .L_mw_find_literal_u8_avx512_bb55
  mov r8, rsi
  sub r8, r9
  cmp r8, 128
  jb .L_mw_find_literal_u8_avx512_bb57
  vmovdqu ymm1, ymmword ptr [rdi + r14]
  vmovdqu ymm9, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm9, ymm9, ymm11
  vpand ymm1, ymm1, ymm9
  vmovdqu ymm5, ymmword ptr [rdi + r14 + 32]
  vmovdqu ymm9, ymmword ptr [rdi + r9 + 32]
  vpcmpeqb ymm5, ymm5, ymm0
  vpcmpeqb ymm9, ymm9, ymm11
  vpand ymm5, ymm5, ymm9
  vmovdqu ymm2, ymmword ptr [rdi + r14 + 64]
  vmovdqu ymm9, ymmword ptr [rdi + r9 + 64]
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm9, ymm9, ymm11
  vpand ymm2, ymm2, ymm9
  vmovdqu ymm6, ymmword ptr [rdi + r14 + 96]
  vmovdqu ymm9, ymmword ptr [rdi + r9 + 96]
  vpcmpeqb ymm6, ymm6, ymm0
  vpcmpeqb ymm9, ymm9, ymm11
  vpand ymm6, ymm6, ymm9
  vpor ymm9, ymm1, ymm5
  vpor ymm10, ymm2, ymm6
  vpor ymm9, ymm9, ymm10
  vpmovmskb r9d, ymm9
  test r9, r9
  je .L_mw_find_literal_u8_avx512_bb88
  vpmovmskb r9d, ymm1
  vpmovmskb r8d, ymm5
  shl r8, 32
  or r9, r8
.L_mw_find_literal_u8_avx512_bb60:
  test r9, r9
  je .L_mw_find_literal_u8_avx512_bb62
  tzcnt r8, r9
  mov rbx, r9
  sub rbx, 1
  and r9, rbx
  mov r15, r9
  mov r13, r14
  add r13, r8
  mov r8d, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx512_bb63:
  cmp r9, rcx
  jae .L_mw_find_literal_u8_avx512_bb65
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx512_bb66
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx512_bb68
  add r9, 1
  jmp .L_mw_find_literal_u8_avx512_bb63
.L_mw_find_literal_u8_avx512_bb68:
  xor r8d, r8d
.L_mw_find_literal_u8_avx512_bb65:
  test r8, r8
  je .L_mw_find_literal_u8_avx512_bb73
  cmp r13, rsi
  jbe .L_mw_find_literal_u8_avx512_bb71
.L_mw_find_literal_u8_avx512_bb73:
  mov r9, r15
  jmp .L_mw_find_literal_u8_avx512_bb60
.L_mw_find_literal_u8_avx512_bb71:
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
.L_mw_find_literal_u8_avx512_bb66:
  mov r8d, 0
  jmp .L_mw_find_literal_u8_avx512_bb65
.L_mw_find_literal_u8_avx512_bb62:
  vpmovmskb r9d, ymm2
  vpmovmskb r8d, ymm6
  shl r8, 32
  or r9, r8
.L_mw_find_literal_u8_avx512_bb74:
  test r9, r9
  je .L_mw_find_literal_u8_avx512_bb88
  tzcnt r8, r9
  mov rbx, r9
  sub rbx, 1
  and r9, rbx
  mov r15, r9
  mov r9, r14
  add r9, 64
  mov r13, r9
  add r13, r8
  mov r8d, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx512_bb77:
  cmp r9, rcx
  jae .L_mw_find_literal_u8_avx512_bb79
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx512_bb80
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx512_bb82
  add r9, 1
  jmp .L_mw_find_literal_u8_avx512_bb77
.L_mw_find_literal_u8_avx512_bb82:
  xor r8d, r8d
.L_mw_find_literal_u8_avx512_bb79:
  test r8, r8
  je .L_mw_find_literal_u8_avx512_bb87
  cmp r13, rsi
  jbe .L_mw_find_literal_u8_avx512_bb85
.L_mw_find_literal_u8_avx512_bb87:
  mov r9, r15
  jmp .L_mw_find_literal_u8_avx512_bb74
.L_mw_find_literal_u8_avx512_bb85:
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
.L_mw_find_literal_u8_avx512_bb80:
  mov r8d, 0
  jmp .L_mw_find_literal_u8_avx512_bb79
.L_mw_find_literal_u8_avx512_bb88:
  add r14, 128
  jmp .L_mw_find_literal_u8_avx512_bb49
.L_mw_find_literal_u8_avx512_bb57:
  mov r15, r14
.L_mw_find_literal_u8_avx512_bb89:
  cmp r15, rbp
  jae .L_mw_find_literal_u8_avx512_bb91
  mov r9, rbp
  sub r9, r15
  cmp r9, 64
  jb .L_mw_find_literal_u8_avx512_bb93
  mov r9, r15
  add r9, rcx
  mov r8, rsi
  sub r8, r15
  cmp r8, 64
  jb .L_mw_find_literal_u8_avx512_bb95
  mov r8, rsi
  sub r8, r9
  cmp r8, 64
  jb .L_mw_find_literal_u8_avx512_bb97
  vmovdqu8 zmm1, zmmword ptr [rdi + r15]
  vmovdqu8 zmm3, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vextracti64x4 ymm7, zmm3, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm3, ymm3, ymm11
  vpand ymm1, ymm1, ymm3
  vpcmpeqb ymm5, ymm5, ymm0
  vpcmpeqb ymm7, ymm7, ymm11
  vpand ymm5, ymm5, ymm7
  vpmovmskb r9d, ymm1
  vpmovmskb r8d, ymm5
  shl r8, 32
  or r9, r8
.L_mw_find_literal_u8_avx512_bb99:
  test r9, r9
  je .L_mw_find_literal_u8_avx512_bb101
  tzcnt r8, r9
  mov rbx, r9
  sub rbx, 1
  and r9, rbx
  mov r14, r9
  mov r13, r15
  add r13, r8
  mov r8d, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx512_bb102:
  cmp r9, rcx
  jae .L_mw_find_literal_u8_avx512_bb104
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx512_bb105
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx512_bb107
  add r9, 1
  jmp .L_mw_find_literal_u8_avx512_bb102
.L_mw_find_literal_u8_avx512_bb107:
  xor r8d, r8d
.L_mw_find_literal_u8_avx512_bb104:
  test r8, r8
  je .L_mw_find_literal_u8_avx512_bb112
  cmp r13, rsi
  jbe .L_mw_find_literal_u8_avx512_bb110
.L_mw_find_literal_u8_avx512_bb112:
  mov r9, r14
  jmp .L_mw_find_literal_u8_avx512_bb99
.L_mw_find_literal_u8_avx512_bb110:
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
.L_mw_find_literal_u8_avx512_bb105:
  mov r8d, 0
  jmp .L_mw_find_literal_u8_avx512_bb104
.L_mw_find_literal_u8_avx512_bb101:
  add r15, 64
  jmp .L_mw_find_literal_u8_avx512_bb89
.L_mw_find_literal_u8_avx512_bb97:
  mov r13, r15
.L_mw_find_literal_u8_avx512_bb90:
  vzeroupper
.L_mw_find_literal_u8_avx512_bb113:
  cmp r13, rbp
  jae .L_mw_find_literal_u8_avx512_bb115
  movzx r9, byte ptr [rdi + r13]
  mov r10, qword ptr [rsp]
  cmp r9, r10
  jne .L_mw_find_literal_u8_avx512_bb128
  mov r9, r13
  add r9, rcx
  movzx r9, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp + 8]
  cmp r9, r10
  jne .L_mw_find_literal_u8_avx512_bb128
  mov r8d, 1
  mov r9d, 1
.L_mw_find_literal_u8_avx512_bb118:
  cmp r9, rcx
  jae .L_mw_find_literal_u8_avx512_bb120
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_find_literal_u8_avx512_bb121
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_find_literal_u8_avx512_bb123
  add r9, 1
  jmp .L_mw_find_literal_u8_avx512_bb118
.L_mw_find_literal_u8_avx512_bb123:
  xor r8d, r8d
.L_mw_find_literal_u8_avx512_bb120:
  test r8, r8
  jne .L_mw_find_literal_u8_avx512_bb125
.L_mw_find_literal_u8_avx512_bb128:
  add r13, 1
  jmp .L_mw_find_literal_u8_avx512_bb113
.L_mw_find_literal_u8_avx512_bb125:
  mov rax, r13
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx512_bb121:
  mov r8d, 0
  jmp .L_mw_find_literal_u8_avx512_bb120
.L_mw_find_literal_u8_avx512_bb115:
  mov rax, rsi
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx512_bb95:
  mov r13, r15
  jmp .L_mw_find_literal_u8_avx512_bb90
.L_mw_find_literal_u8_avx512_bb93:
  mov r13, r15
  jmp .L_mw_find_literal_u8_avx512_bb90
.L_mw_find_literal_u8_avx512_bb91:
  mov r13, r15
  jmp .L_mw_find_literal_u8_avx512_bb90
.L_mw_find_literal_u8_avx512_bb55:
  mov r15, r14
  jmp .L_mw_find_literal_u8_avx512_bb89
.L_mw_find_literal_u8_avx512_bb53:
  mov r15, r14
  jmp .L_mw_find_literal_u8_avx512_bb89
.L_mw_find_literal_u8_avx512_bb51:
  mov r15, r14
  jmp .L_mw_find_literal_u8_avx512_bb89
.L_mw_find_literal_u8_avx512_bb3:
  mov rax, rsi
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_find_literal_u8_avx512_bb1:
  xor eax, eax
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_find_literal_u8_avx512, .-mw_find_literal_u8_avx512

.globl mw_count_matching_lines_u8_avx512
.type mw_count_matching_lines_u8_avx512, @function
mw_count_matching_lines_u8_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 48
  test rsi, rsi
  je .L_mw_count_matching_lines_u8_avx512_bb1
  xor r9d, r9d
  mov eax, 10
  mov r8d, eax
  vmovd xmm0, r8d
  vpbroadcastb ymm0, xmm0
  test rcx, rcx
  jne .L_mw_count_matching_lines_u8_avx512_bb22
  xor r8d, r8d
  mov r10, r8
  mov r8, r9
  mov r9, r10
.L_mw_count_matching_lines_u8_avx512_bb4:
  cmp r9, rsi
  jb .L_mw_count_matching_lines_u8_avx512_bb7
.L_mw_count_matching_lines_u8_avx512_bb10:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb12
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 64
  jb .L_mw_count_matching_lines_u8_avx512_bb14
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpmovmskb ecx, ymm1
  vpmovmskb edx, ymm5
  shl rdx, 32
  or rcx, rdx
  popcnt rcx, rcx
  add r8, rcx
  add r9, 64
  jmp .L_mw_count_matching_lines_u8_avx512_bb10
.L_mw_count_matching_lines_u8_avx512_bb14:
  mov rcx, r8
.L_mw_count_matching_lines_u8_avx512_bb11:
  cmp r9, rsi
  jb .L_mw_count_matching_lines_u8_avx512_bb16
  mov r9, rcx
  jmp .L_mw_count_matching_lines_u8_avx512_bb19
.L_mw_count_matching_lines_u8_avx512_bb16:
  mov rdx, rsi
  sub rdx, r9
  cmp rdx, 64
  jb .L_mw_count_matching_lines_u8_avx512_bb17
  mov r9, rcx
  jmp .L_mw_count_matching_lines_u8_avx512_bb19
.L_mw_count_matching_lines_u8_avx512_bb17:
  mov r11, -1
  bzhi r11, r11, rdx
  kmovq k1, r11
  vmovdqu8 zmm1{k1}{z}, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpmovmskb r9d, ymm1
  vpmovmskb r8d, ymm5
  shl r8, 32
  or r9, r8
  mov eax, 1
  shlx r8, rax, rdx
  sub r8, 1
  and r9, r8
  popcnt r9, r9
  add r9, rcx
.L_mw_count_matching_lines_u8_avx512_bb19:
  vzeroupper
  mov r8, rsi
  sub r8, 1
  movzx r8, byte ptr [rdi + r8]
  cmp r8, 10
  je .L_mw_count_matching_lines_u8_avx512_bb21
  add r9, 1
.L_mw_count_matching_lines_u8_avx512_bb21:
  mov rax, r9
  add rsp, 48
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_count_matching_lines_u8_avx512_bb12:
  mov rcx, r8
  jmp .L_mw_count_matching_lines_u8_avx512_bb11
.L_mw_count_matching_lines_u8_avx512_bb7:
  mov rcx, rsi
  sub rcx, r9
  cmp rcx, 256
  jb .L_mw_count_matching_lines_u8_avx512_bb10
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vmovdqu8 zmm2, zmmword ptr [rdi + r9 + 64]
  vmovdqu8 zmm3, zmmword ptr [rdi + r9 + 128]
  vmovdqu8 zmm4, zmmword ptr [rdi + r9 + 192]
  vextracti64x4 ymm5, zmm1, 1
  vextracti64x4 ymm6, zmm2, 1
  vextracti64x4 ymm7, zmm3, 1
  vextracti64x4 ymm8, zmm4, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpcmpeqb ymm2, ymm2, ymm0
  vpcmpeqb ymm6, ymm6, ymm0
  vpcmpeqb ymm3, ymm3, ymm0
  vpcmpeqb ymm7, ymm7, ymm0
  vpcmpeqb ymm4, ymm4, ymm0
  vpcmpeqb ymm8, ymm8, ymm0
  vpmovmskb ecx, ymm1
  vpmovmskb edx, ymm5
  vpmovmskb ebx, ymm2
  vpmovmskb r12d, ymm6
  vpmovmskb r13d, ymm3
  vpmovmskb r14d, ymm7
  vpmovmskb r15d, ymm4
  vpmovmskb ebp, ymm8
  shl rdx, 32
  or rcx, rdx
  shl r12, 32
  or rbx, r12
  shl r14, 32
  or r13, r14
  shl rbp, 32
  or r15, rbp
  popcnt rcx, rcx
  popcnt rdx, rbx
  popcnt rbx, r13
  popcnt r12, r15
  add rcx, rdx
  add rcx, rbx
  add rcx, r12
  add r8, rcx
  add r9, 256
  jmp .L_mw_count_matching_lines_u8_avx512_bb4
.L_mw_count_matching_lines_u8_avx512_bb22:
  cmp rcx, rsi
  ja .L_mw_count_matching_lines_u8_avx512_bb23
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
  vmovd xmm9, ecx
  vpbroadcastb ymm9, xmm9
  vmovd xmm10, ebx
  vpbroadcastb ymm10, xmm10
  xor eax, eax
  mov qword ptr [rsp + 24], rax
  mov qword ptr [rsp + 32], r9
.L_mw_count_matching_lines_u8_avx512_bb25:
  mov rax, qword ptr [rsp + 24]
  mov r10, qword ptr [rsp]
  cmp rax, r10
  jb .L_mw_count_matching_lines_u8_avx512_bb26
  mov r9, qword ptr [rsp + 32]
  jmp .L_mw_count_matching_lines_u8_avx512_bb27
.L_mw_count_matching_lines_u8_avx512_bb26:
  mov rcx, rsi
  mov r9, qword ptr [rsp + 24]
  test r8, r8
  jne .L_mw_count_matching_lines_u8_avx512_bb29
.L_mw_count_matching_lines_u8_avx512_bb30:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb31
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 256
  jb .L_mw_count_matching_lines_u8_avx512_bb31
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vmovdqu8 zmm2, zmmword ptr [rdi + r9 + 64]
  vmovdqu8 zmm3, zmmword ptr [rdi + r9 + 128]
  vmovdqu8 zmm4, zmmword ptr [rdi + r9 + 192]
  vextracti64x4 ymm5, zmm1, 1
  vextracti64x4 ymm6, zmm2, 1
  vextracti64x4 ymm7, zmm3, 1
  vextracti64x4 ymm8, zmm4, 1
  vpcmpeqb ymm1, ymm1, ymm9
  vpcmpeqb ymm5, ymm5, ymm9
  vpcmpeqb ymm2, ymm2, ymm9
  vpcmpeqb ymm6, ymm6, ymm9
  vpcmpeqb ymm3, ymm3, ymm9
  vpcmpeqb ymm7, ymm7, ymm9
  vpcmpeqb ymm4, ymm4, ymm9
  vpcmpeqb ymm8, ymm8, ymm9
  vpor ymm11, ymm1, ymm5
  vpor ymm12, ymm2, ymm6
  vpor ymm11, ymm11, ymm12
  vpor ymm12, ymm3, ymm7
  vpor ymm11, ymm11, ymm12
  vpor ymm12, ymm4, ymm8
  vpor ymm11, ymm11, ymm12
  vpmovmskb ebx, ymm11
  test rbx, rbx
  je .L_mw_count_matching_lines_u8_avx512_bb53
  vpmovmskb ebx, ymm1
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb37
  vpmovmskb ebx, ymm5
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb39
  vpmovmskb ebx, ymm2
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb41
  vpmovmskb ebx, ymm6
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb43
  vpmovmskb ebx, ymm3
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb45
  vpmovmskb ebx, ymm7
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb47
  vpmovmskb ebx, ymm4
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb49
  vpmovmskb ebx, ymm8
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb51
.L_mw_count_matching_lines_u8_avx512_bb53:
  add r9, 256
  jmp .L_mw_count_matching_lines_u8_avx512_bb30
.L_mw_count_matching_lines_u8_avx512_bb51:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 224
  add rbx, rcx
  mov rcx, rbx
.L_mw_count_matching_lines_u8_avx512_bb31:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx512_bb65
.L_mw_count_matching_lines_u8_avx512_bb55:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb65
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 64
  jb .L_mw_count_matching_lines_u8_avx512_bb65
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm9
  vpcmpeqb ymm5, ymm5, ymm9
  vpmovmskb ebx, ymm1
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb61
  vpmovmskb ebx, ymm5
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb63
  add r9, 64
  jmp .L_mw_count_matching_lines_u8_avx512_bb55
.L_mw_count_matching_lines_u8_avx512_bb63:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 32
  add rbx, rcx
  mov rcx, rbx
.L_mw_count_matching_lines_u8_avx512_bb65:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx512_bb72
.L_mw_count_matching_lines_u8_avx512_bb67:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb72
  movzx rbx, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp + 8]
  cmp rbx, r10
  je .L_mw_count_matching_lines_u8_avx512_bb70
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx512_bb67
.L_mw_count_matching_lines_u8_avx512_bb70:
  mov rcx, r9
.L_mw_count_matching_lines_u8_avx512_bb72:
  mov r12, r9
  mov r9, rcx
.L_mw_count_matching_lines_u8_avx512_bb157:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb158
  mov rax, qword ptr [rsp + 32]
  add rax, 1
  mov qword ptr [rsp + 32], rax
  mov rcx, rsi
.L_mw_count_matching_lines_u8_avx512_bb160:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb161
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 64
  jb .L_mw_count_matching_lines_u8_avx512_bb161
  vmovdqu8 zmm1, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vpcmpeqb ymm1, ymm1, ymm0
  vpcmpeqb ymm5, ymm5, ymm0
  vpmovmskb ebx, ymm1
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb166
  vpmovmskb ebx, ymm5
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb168
  add r9, 64
  jmp .L_mw_count_matching_lines_u8_avx512_bb160
.L_mw_count_matching_lines_u8_avx512_bb168:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 32
  add rbx, rcx
  mov rcx, rbx
.L_mw_count_matching_lines_u8_avx512_bb161:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx512_bb176
.L_mw_count_matching_lines_u8_avx512_bb171:
  cmp r9, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb176
  movzx rbx, byte ptr [rdi + r9]
  cmp rbx, 10
  je .L_mw_count_matching_lines_u8_avx512_bb174
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx512_bb171
.L_mw_count_matching_lines_u8_avx512_bb174:
  mov rcx, r9
.L_mw_count_matching_lines_u8_avx512_bb176:
  cmp rcx, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb177
  add rcx, 1
  mov qword ptr [rsp + 24], rcx
  jmp .L_mw_count_matching_lines_u8_avx512_bb25
.L_mw_count_matching_lines_u8_avx512_bb177:
  mov r9, qword ptr [rsp + 32]
.L_mw_count_matching_lines_u8_avx512_bb27:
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
.L_mw_count_matching_lines_u8_avx512_bb166:
  tzcnt ecx, ebx
  add rcx, r9
  jmp .L_mw_count_matching_lines_u8_avx512_bb161
.L_mw_count_matching_lines_u8_avx512_bb158:
  mov r9, qword ptr [rsp + 32]
  jmp .L_mw_count_matching_lines_u8_avx512_bb27
.L_mw_count_matching_lines_u8_avx512_bb61:
  tzcnt ecx, ebx
  add rcx, r9
  jmp .L_mw_count_matching_lines_u8_avx512_bb65
.L_mw_count_matching_lines_u8_avx512_bb49:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 192
  add rbx, rcx
  mov rcx, rbx
  jmp .L_mw_count_matching_lines_u8_avx512_bb31
.L_mw_count_matching_lines_u8_avx512_bb47:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 160
  add rbx, rcx
  mov rcx, rbx
  jmp .L_mw_count_matching_lines_u8_avx512_bb31
.L_mw_count_matching_lines_u8_avx512_bb45:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 128
  add rbx, rcx
  mov rcx, rbx
  jmp .L_mw_count_matching_lines_u8_avx512_bb31
.L_mw_count_matching_lines_u8_avx512_bb43:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 96
  add rbx, rcx
  mov rcx, rbx
  jmp .L_mw_count_matching_lines_u8_avx512_bb31
.L_mw_count_matching_lines_u8_avx512_bb41:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 64
  add rbx, rcx
  mov rcx, rbx
  jmp .L_mw_count_matching_lines_u8_avx512_bb31
.L_mw_count_matching_lines_u8_avx512_bb39:
  tzcnt ecx, ebx
  mov rbx, r9
  add rbx, 32
  add rbx, rcx
  mov rcx, rbx
  jmp .L_mw_count_matching_lines_u8_avx512_bb31
.L_mw_count_matching_lines_u8_avx512_bb37:
  tzcnt ecx, ebx
  add rcx, r9
  jmp .L_mw_count_matching_lines_u8_avx512_bb31
.L_mw_count_matching_lines_u8_avx512_bb29:
  mov r12, r9
.L_mw_count_matching_lines_u8_avx512_bb73:
  mov r10, qword ptr [rsp]
  cmp r12, r10
  jae .L_mw_count_matching_lines_u8_avx512_bb74
  mov r9, qword ptr [rsp]
  sub r9, r12
  cmp r9, 128
  jb .L_mw_count_matching_lines_u8_avx512_bb74
  mov r9, r12
  add r9, r8
  mov rbx, rsi
  sub rbx, r12
  cmp rbx, 128
  jb .L_mw_count_matching_lines_u8_avx512_bb74
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 128
  jb .L_mw_count_matching_lines_u8_avx512_bb74
  vmovdqu ymm1, ymmword ptr [rdi + r12]
  vmovdqu ymm11, ymmword ptr [rdi + r9]
  vpcmpeqb ymm1, ymm1, ymm9
  vpcmpeqb ymm11, ymm11, ymm10
  vpand ymm1, ymm1, ymm11
  vmovdqu ymm5, ymmword ptr [rdi + r12 + 32]
  vmovdqu ymm11, ymmword ptr [rdi + r9 + 32]
  vpcmpeqb ymm5, ymm5, ymm9
  vpcmpeqb ymm11, ymm11, ymm10
  vpand ymm5, ymm5, ymm11
  vmovdqu ymm2, ymmword ptr [rdi + r12 + 64]
  vmovdqu ymm11, ymmword ptr [rdi + r9 + 64]
  vpcmpeqb ymm2, ymm2, ymm9
  vpcmpeqb ymm11, ymm11, ymm10
  vpand ymm2, ymm2, ymm11
  vmovdqu ymm6, ymmword ptr [rdi + r12 + 96]
  vmovdqu ymm11, ymmword ptr [rdi + r9 + 96]
  vpcmpeqb ymm6, ymm6, ymm9
  vpcmpeqb ymm11, ymm11, ymm10
  vpand ymm6, ymm6, ymm11
  vpor ymm11, ymm1, ymm5
  vpor ymm12, ymm2, ymm6
  vpor ymm11, ymm11, ymm12
  vpmovmskb r9d, ymm11
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx512_bb112
  vpmovmskb r9d, ymm1
  vpmovmskb ebx, ymm5
  shl rbx, 32
  or r9, rbx
.L_mw_count_matching_lines_u8_avx512_bb84:
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx512_bb86
  tzcnt rbx, r9
  mov r13, r9
  sub r13, 1
  mov r14, r9
  and r14, r13
  mov r15, r12
  add r15, rbx
  mov ebx, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx512_bb87:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx512_bb89
  mov r13, r15
  add r13, r9
  cmp r13, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb90
  movzx r13, byte ptr [rdi + r13]
  movzx rbp, byte ptr [rdx + r9]
  cmp r13, rbp
  jne .L_mw_count_matching_lines_u8_avx512_bb92
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx512_bb87
.L_mw_count_matching_lines_u8_avx512_bb92:
  xor ebx, ebx
.L_mw_count_matching_lines_u8_avx512_bb89:
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb94
  mov r9, r14
  jmp .L_mw_count_matching_lines_u8_avx512_bb84
.L_mw_count_matching_lines_u8_avx512_bb94:
  mov rcx, r15
  mov r9, r14
.L_mw_count_matching_lines_u8_avx512_bb86:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx512_bb74
  vpmovmskb r9d, ymm2
  vpmovmskb ebx, ymm6
  shl rbx, 32
  or r9, rbx
.L_mw_count_matching_lines_u8_avx512_bb98:
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx512_bb100
  tzcnt rbx, r9
  mov r13, r9
  sub r13, 1
  mov r14, r9
  and r14, r13
  mov r9, r12
  add r9, 64
  mov r15, r9
  add r15, rbx
  mov ebx, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx512_bb101:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx512_bb103
  mov r13, r15
  add r13, r9
  cmp r13, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb104
  movzx r13, byte ptr [rdi + r13]
  movzx rbp, byte ptr [rdx + r9]
  cmp r13, rbp
  jne .L_mw_count_matching_lines_u8_avx512_bb106
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx512_bb101
.L_mw_count_matching_lines_u8_avx512_bb106:
  xor ebx, ebx
.L_mw_count_matching_lines_u8_avx512_bb103:
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb108
  mov r9, r14
  jmp .L_mw_count_matching_lines_u8_avx512_bb98
.L_mw_count_matching_lines_u8_avx512_bb108:
  mov rcx, r15
  mov r9, r14
.L_mw_count_matching_lines_u8_avx512_bb100:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx512_bb74
.L_mw_count_matching_lines_u8_avx512_bb112:
  add r12, 128
  jmp .L_mw_count_matching_lines_u8_avx512_bb73
.L_mw_count_matching_lines_u8_avx512_bb74:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx512_bb138
  mov rbp, r12
.L_mw_count_matching_lines_u8_avx512_bb114:
  mov r10, qword ptr [rsp]
  cmp rbp, r10
  jae .L_mw_count_matching_lines_u8_avx512_bb116
  mov r9, qword ptr [rsp]
  sub r9, rbp
  cmp r9, 64
  jb .L_mw_count_matching_lines_u8_avx512_bb118
  mov r9, rbp
  add r9, r8
  mov rbx, rsi
  sub rbx, rbp
  cmp rbx, 64
  jb .L_mw_count_matching_lines_u8_avx512_bb120
  mov rbx, rsi
  sub rbx, r9
  cmp rbx, 64
  jb .L_mw_count_matching_lines_u8_avx512_bb122
  vmovdqu8 zmm1, zmmword ptr [rdi + rbp]
  vmovdqu8 zmm3, zmmword ptr [rdi + r9]
  vextracti64x4 ymm5, zmm1, 1
  vextracti64x4 ymm7, zmm3, 1
  vpcmpeqb ymm1, ymm1, ymm9
  vpcmpeqb ymm3, ymm3, ymm10
  vpand ymm1, ymm1, ymm3
  vpcmpeqb ymm5, ymm5, ymm9
  vpcmpeqb ymm7, ymm7, ymm10
  vpand ymm5, ymm5, ymm7
  vpmovmskb r9d, ymm1
  vpmovmskb ebx, ymm5
  shl rbx, 32
  or r9, rbx
.L_mw_count_matching_lines_u8_avx512_bb124:
  test r9, r9
  je .L_mw_count_matching_lines_u8_avx512_bb126
  tzcnt rbx, r9
  mov r12, r9
  sub r12, 1
  mov r13, r9
  and r13, r12
  mov r14, rbp
  add r14, rbx
  mov ebx, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx512_bb127:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx512_bb129
  mov r12, r14
  add r12, r9
  cmp r12, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb130
  movzx r12, byte ptr [rdi + r12]
  movzx r15, byte ptr [rdx + r9]
  cmp r12, r15
  jne .L_mw_count_matching_lines_u8_avx512_bb132
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx512_bb127
.L_mw_count_matching_lines_u8_avx512_bb132:
  xor ebx, ebx
.L_mw_count_matching_lines_u8_avx512_bb129:
  test rbx, rbx
  jne .L_mw_count_matching_lines_u8_avx512_bb134
  mov r9, r13
  jmp .L_mw_count_matching_lines_u8_avx512_bb124
.L_mw_count_matching_lines_u8_avx512_bb134:
  mov rcx, r14
  mov r9, r13
.L_mw_count_matching_lines_u8_avx512_bb126:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx512_bb136
  add rbp, 64
  jmp .L_mw_count_matching_lines_u8_avx512_bb114
.L_mw_count_matching_lines_u8_avx512_bb136:
  mov r12, rbp
.L_mw_count_matching_lines_u8_avx512_bb138:
  cmp rcx, rsi
  jne .L_mw_count_matching_lines_u8_avx512_bb156
  mov r14, rcx
  mov r13, r12
.L_mw_count_matching_lines_u8_avx512_bb140:
  mov r10, qword ptr [rsp]
  cmp r13, r10
  jae .L_mw_count_matching_lines_u8_avx512_bb142
  movzx r9, byte ptr [rdi + r13]
  mov r10, qword ptr [rsp + 8]
  cmp r9, r10
  jne .L_mw_count_matching_lines_u8_avx512_bb155
  mov r9, r13
  add r9, r8
  movzx r9, byte ptr [rdi + r9]
  mov r10, qword ptr [rsp + 16]
  cmp r9, r10
  jne .L_mw_count_matching_lines_u8_avx512_bb155
  mov ecx, 1
  mov r9d, 1
.L_mw_count_matching_lines_u8_avx512_bb145:
  cmp r9, r8
  jae .L_mw_count_matching_lines_u8_avx512_bb147
  mov rbx, r13
  add rbx, r9
  cmp rbx, rsi
  jae .L_mw_count_matching_lines_u8_avx512_bb148
  movzx rbx, byte ptr [rdi + rbx]
  movzx r12, byte ptr [rdx + r9]
  cmp rbx, r12
  jne .L_mw_count_matching_lines_u8_avx512_bb150
  add r9, 1
  jmp .L_mw_count_matching_lines_u8_avx512_bb145
.L_mw_count_matching_lines_u8_avx512_bb150:
  xor ecx, ecx
.L_mw_count_matching_lines_u8_avx512_bb147:
  test rcx, rcx
  jne .L_mw_count_matching_lines_u8_avx512_bb152
.L_mw_count_matching_lines_u8_avx512_bb155:
  add r13, 1
  jmp .L_mw_count_matching_lines_u8_avx512_bb140
.L_mw_count_matching_lines_u8_avx512_bb152:
  mov r14, r13
.L_mw_count_matching_lines_u8_avx512_bb142:
  mov rcx, r14
  mov r12, r13
.L_mw_count_matching_lines_u8_avx512_bb156:
  mov r9, rcx
  jmp .L_mw_count_matching_lines_u8_avx512_bb157
.L_mw_count_matching_lines_u8_avx512_bb148:
  mov ecx, 0
  jmp .L_mw_count_matching_lines_u8_avx512_bb147
.L_mw_count_matching_lines_u8_avx512_bb130:
  mov ebx, 0
  jmp .L_mw_count_matching_lines_u8_avx512_bb129
.L_mw_count_matching_lines_u8_avx512_bb122:
  mov r12, rbp
  jmp .L_mw_count_matching_lines_u8_avx512_bb138
.L_mw_count_matching_lines_u8_avx512_bb120:
  mov r12, rbp
  jmp .L_mw_count_matching_lines_u8_avx512_bb138
.L_mw_count_matching_lines_u8_avx512_bb118:
  mov r12, rbp
  jmp .L_mw_count_matching_lines_u8_avx512_bb138
.L_mw_count_matching_lines_u8_avx512_bb116:
  mov r12, rbp
  jmp .L_mw_count_matching_lines_u8_avx512_bb138
.L_mw_count_matching_lines_u8_avx512_bb104:
  mov ebx, 0
  jmp .L_mw_count_matching_lines_u8_avx512_bb103
.L_mw_count_matching_lines_u8_avx512_bb90:
  mov ebx, 0
  jmp .L_mw_count_matching_lines_u8_avx512_bb89
.L_mw_count_matching_lines_u8_avx512_bb23:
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
.L_mw_count_matching_lines_u8_avx512_bb1:
  xor eax, eax
  add rsp, 48
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_count_matching_lines_u8_avx512, .-mw_count_matching_lines_u8_avx512

.section .note.GNU-stack,"",@progbits
