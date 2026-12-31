.intel_syntax noprefix
.section .rodata
.balign 32
cinema_avx2_consts:
  .byte 0, 0, 0, 0, 0, 0, 128, 63, 82, 184, 78, 65, 28, 46, 77, 59
  .byte 212, 98, 147, 189, 246, 174, 192, 62, 47, 138, 93, 191, 244, 178, 150, 63
  .byte 205, 176, 145, 191, 233, 89, 186, 63, 70, 13, 255, 61, 195, 171, 111, 189
  .byte 0, 0, 128, 51, 129, 128, 128, 59, 0, 0, 64, 63, 0, 0, 0, 63
  .byte 102, 102, 134, 63, 0, 0, 128, 191, 45, 53, 235, 127, 139, 166, 108, 132
  .byte 8, 0, 0, 0, 1, 0, 0, 0
.balign 32
cinema_avx2_iota:
  .byte 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0
  .byte 4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0
.text

.globl mw_cinema_encode_srgb_f32_avx2
.type mw_cinema_encode_srgb_f32_avx2, @function
mw_cinema_encode_srgb_f32_avx2:
  push rbx
  sub rsp, 48
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_cinema_encode_srgb_f32_avx2_bb2
  mov rbx, rcx
.L_mw_cinema_encode_srgb_f32_avx2_bb2:
  test rbx, rbx
  je .L_mw_cinema_encode_srgb_f32_avx2_bb5
  cmp rbx, rsi
  ja .L_mw_cinema_encode_srgb_f32_avx2_bb5
  cmp rbx, rcx
  ja .L_mw_cinema_encode_srgb_f32_avx2_bb5
  lea r8, [rip + cinema_avx2_consts]
  vbroadcastss ymm0, dword ptr [r8]
  vbroadcastss ymm1, dword ptr [r8 + 4]
  vbroadcastss ymm2, dword ptr [r8 + 8]
  vbroadcastss ymm3, dword ptr [r8 + 12]
  vbroadcastss ymm4, dword ptr [r8 + 16]
  vbroadcastss ymm5, dword ptr [r8 + 20]
  xor r9d, r9d
  cmp rbx, 8
  jb .L_mw_cinema_encode_srgb_f32_avx2_bb11
  mov rcx, rbx
  sub rcx, 8
  cmp r9, rcx
  ja .L_mw_cinema_encode_srgb_f32_avx2_bb11
.L_mw_cinema_encode_srgb_f32_avx2_bb9:
  vmovups ymm6, ymmword ptr [rdx + r9*4]
  vmaxps ymm6, ymm6, ymm0
  vminps ymm6, ymm6, ymm1
  vsqrtps ymm7, ymm6
  vsqrtps ymm7, ymm7
  vmovaps ymm8, ymm5
  vfmadd231ps ymm8, ymm4, ymm7
  vbroadcastss ymm9, dword ptr [r8 + 24]
  vfmadd231ps ymm9, ymm8, ymm7
  vbroadcastss ymm8, dword ptr [r8 + 28]
  vfmadd231ps ymm8, ymm9, ymm7
  vbroadcastss ymm9, dword ptr [r8 + 32]
  vfmadd231ps ymm9, ymm8, ymm7
  vbroadcastss ymm8, dword ptr [r8 + 36]
  vfmadd231ps ymm8, ymm9, ymm7
  vbroadcastss ymm9, dword ptr [r8 + 40]
  vfmadd231ps ymm9, ymm8, ymm7
  vbroadcastss ymm8, dword ptr [r8 + 44]
  vfmadd231ps ymm8, ymm9, ymm7
  vmaxps ymm8, ymm8, ymm0
  vminps ymm8, ymm8, ymm1
  vmulps ymm9, ymm6, ymm2
  vpsubd ymm7, ymm6, ymm3
  vpsrad ymm7, ymm7, 31
  vpxor ymm9, ymm9, ymm8
  vpand ymm9, ymm9, ymm7
  vpxor ymm8, ymm8, ymm9
  vmovups ymmword ptr [rdi + r9*4], ymm8
  add r9, 8
  cmp r9, rcx
  jbe .L_mw_cinema_encode_srgb_f32_avx2_bb9
.L_mw_cinema_encode_srgb_f32_avx2_bb11:
  vzeroupper
.L_mw_cinema_encode_srgb_f32_avx2_bb12:
  cmp r9, rbx
  jae .L_mw_cinema_encode_srgb_f32_avx2_bb14
  vmovss xmm10, dword ptr [rdx + r9*4]
  mov eax, 0
  movq xmm11, rax
  mov eax, 0
  movq xmm12, rax
  ucomiss xmm10, xmm12
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  jne .L_mw_cinema_encode_srgb_f32_avx2_bb15
  vmovsd xmm10, xmm10, xmm11
  jmp .L_mw_cinema_encode_srgb_f32_avx2_bb19
.L_mw_cinema_encode_srgb_f32_avx2_bb15:
  mov eax, 1065353216
  movq xmm11, rax
  ucomiss xmm11, xmm10
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  je .L_mw_cinema_encode_srgb_f32_avx2_bb17
.L_mw_cinema_encode_srgb_f32_avx2_bb19:
  mov eax, 0
  movq xmm11, rax
  mov eax, 994913820
  movq xmm12, rax
  ucomiss xmm12, xmm10
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  je .L_mw_cinema_encode_srgb_f32_avx2_bb21
  mov eax, 1095678034
  movq xmm11, rax
  vmulss xmm10, xmm10, xmm11
.L_mw_cinema_encode_srgb_f32_avx2_bb27:
  vmovss dword ptr [rdi + r9*4], xmm10
  add r9, 1
  jmp .L_mw_cinema_encode_srgb_f32_avx2_bb12
.L_mw_cinema_encode_srgb_f32_avx2_bb21:
  sqrtss xmm14, xmm10
  vmovsd xmm10, xmm10, xmm14
  sqrtss xmm14, xmm10
  vmovsd xmm10, xmm10, xmm14
  mov rax, 3180552916
  movq xmm12, rax
  vmulss xmm12, xmm12, xmm10
  mov eax, 1052815094
  mov qword ptr [rsp], rax
  mov rax, qword ptr [rsp]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1063094831
  mov qword ptr [rsp + 8], rax
  mov rax, qword ptr [rsp + 8]
  movq xmm15, rax
  vsubss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1066840820
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 16]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1066512589
  mov qword ptr [rsp + 24], rax
  mov rax, qword ptr [rsp + 24]
  movq xmm15, rax
  vsubss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1069177321
  mov qword ptr [rsp + 32], rax
  mov rax, qword ptr [rsp + 32]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1040125254
  mov qword ptr [rsp + 40], rax
  mov rax, qword ptr [rsp + 40]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  vmulss xmm10, xmm12, xmm10
  mov eax, 1030728643
  movq xmm12, rax
  vsubss xmm10, xmm10, xmm12
  mov eax, 0
  movq xmm12, rax
  ucomiss xmm10, xmm12
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  jne .L_mw_cinema_encode_srgb_f32_avx2_bb22
  vmovsd xmm10, xmm10, xmm11
  jmp .L_mw_cinema_encode_srgb_f32_avx2_bb26
.L_mw_cinema_encode_srgb_f32_avx2_bb22:
  mov eax, 1065353216
  movq xmm11, rax
  ucomiss xmm11, xmm10
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  je .L_mw_cinema_encode_srgb_f32_avx2_bb24
.L_mw_cinema_encode_srgb_f32_avx2_bb26:
  jmp .L_mw_cinema_encode_srgb_f32_avx2_bb27
.L_mw_cinema_encode_srgb_f32_avx2_bb24:
  mov eax, 1065353216
  movq xmm10, rax
  jmp .L_mw_cinema_encode_srgb_f32_avx2_bb26
.L_mw_cinema_encode_srgb_f32_avx2_bb17:
  mov eax, 1065353216
  movq xmm10, rax
  jmp .L_mw_cinema_encode_srgb_f32_avx2_bb19
.L_mw_cinema_encode_srgb_f32_avx2_bb14:
  add rsp, 48
  pop rbx
  ret
.L_mw_cinema_encode_srgb_f32_avx2_bb5:
  add rsp, 48
  pop rbx
  ret
.size mw_cinema_encode_srgb_f32_avx2, .-mw_cinema_encode_srgb_f32_avx2

.globl mw_cinema_grade_vig_srgb_f32_avx2
.type mw_cinema_grade_vig_srgb_f32_avx2, @function
mw_cinema_grade_vig_srgb_f32_avx2:
  push rbx
  sub rsp, 48
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_avx2_bb2
  mov rbx, rcx
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb2:
  cmp r9, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_avx2_bb4
  mov rbx, r9
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb4:
  mov rax, qword ptr [rsp + 72]
  cmp rax, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_avx2_bb6
  mov rbx, qword ptr [rsp + 72]
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb6:
  test rbx, rbx
  je .L_mw_cinema_grade_vig_srgb_f32_avx2_bb11
  cmp rbx, rsi
  ja .L_mw_cinema_grade_vig_srgb_f32_avx2_bb11
  cmp rbx, rcx
  ja .L_mw_cinema_grade_vig_srgb_f32_avx2_bb11
  cmp rbx, r9
  ja .L_mw_cinema_grade_vig_srgb_f32_avx2_bb11
  mov r10, qword ptr [rsp + 72]
  cmp rbx, r10
  ja .L_mw_cinema_grade_vig_srgb_f32_avx2_bb11
  lea rcx, [rip + cinema_avx2_consts]
  vbroadcastss ymm0, dword ptr [rcx]
  vbroadcastss ymm1, dword ptr [rcx + 4]
  vbroadcastss ymm2, dword ptr [rcx + 8]
  vbroadcastss ymm3, dword ptr [rcx + 12]
  vbroadcastss ymm4, dword ptr [rcx + 16]
  vbroadcastss ymm5, dword ptr [rcx + 20]
  xor r9d, r9d
  cmp rbx, 8
  jb .L_mw_cinema_grade_vig_srgb_f32_avx2_bb17
  mov rsi, rbx
  sub rsi, 8
  cmp r9, rsi
  ja .L_mw_cinema_grade_vig_srgb_f32_avx2_bb17
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb15:
  vmovups ymm6, ymmword ptr [rdx + r9*4]
  vaddps ymm6, ymm6, ymmword ptr [r8 + r9*4]
  mov r10, qword ptr [rsp + 64]
  vmulps ymm6, ymm6, ymmword ptr [r10 + r9*4]
  vmaxps ymm6, ymm6, ymm0
  vminps ymm6, ymm6, ymm1
  vsqrtps ymm7, ymm6
  vsqrtps ymm7, ymm7
  vmovaps ymm8, ymm5
  vfmadd231ps ymm8, ymm4, ymm7
  vbroadcastss ymm9, dword ptr [rcx + 24]
  vfmadd231ps ymm9, ymm8, ymm7
  vbroadcastss ymm8, dword ptr [rcx + 28]
  vfmadd231ps ymm8, ymm9, ymm7
  vbroadcastss ymm9, dword ptr [rcx + 32]
  vfmadd231ps ymm9, ymm8, ymm7
  vbroadcastss ymm8, dword ptr [rcx + 36]
  vfmadd231ps ymm8, ymm9, ymm7
  vbroadcastss ymm9, dword ptr [rcx + 40]
  vfmadd231ps ymm9, ymm8, ymm7
  vbroadcastss ymm8, dword ptr [rcx + 44]
  vfmadd231ps ymm8, ymm9, ymm7
  vmaxps ymm8, ymm8, ymm0
  vminps ymm8, ymm8, ymm1
  vmulps ymm9, ymm6, ymm2
  vpsubd ymm7, ymm6, ymm3
  vpsrad ymm7, ymm7, 31
  vpxor ymm9, ymm9, ymm8
  vpand ymm9, ymm9, ymm7
  vpxor ymm8, ymm8, ymm9
  vmovups ymmword ptr [rdi + r9*4], ymm8
  add r9, 8
  cmp r9, rsi
  jbe .L_mw_cinema_grade_vig_srgb_f32_avx2_bb15
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb17:
  vzeroupper
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb18:
  cmp r9, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_avx2_bb20
  vmovss xmm10, dword ptr [rdx + r9*4]
  vmovss xmm11, dword ptr [r8 + r9*4]
  vaddss xmm10, xmm10, xmm11
  mov r10, qword ptr [rsp + 64]
  vmovss xmm11, dword ptr [r10 + r9*4]
  vmulss xmm10, xmm10, xmm11
  mov eax, 0
  movq xmm11, rax
  mov eax, 0
  movq xmm12, rax
  ucomiss xmm10, xmm12
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  jne .L_mw_cinema_grade_vig_srgb_f32_avx2_bb21
  vmovsd xmm10, xmm10, xmm11
  jmp .L_mw_cinema_grade_vig_srgb_f32_avx2_bb25
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb21:
  mov eax, 1065353216
  movq xmm11, rax
  ucomiss xmm11, xmm10
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  je .L_mw_cinema_grade_vig_srgb_f32_avx2_bb23
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb25:
  mov eax, 0
  movq xmm11, rax
  mov eax, 994913820
  movq xmm12, rax
  ucomiss xmm12, xmm10
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  je .L_mw_cinema_grade_vig_srgb_f32_avx2_bb27
  mov eax, 1095678034
  movq xmm11, rax
  vmulss xmm10, xmm10, xmm11
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb33:
  vmovss dword ptr [rdi + r9*4], xmm10
  add r9, 1
  jmp .L_mw_cinema_grade_vig_srgb_f32_avx2_bb18
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb27:
  sqrtss xmm14, xmm10
  vmovsd xmm10, xmm10, xmm14
  sqrtss xmm14, xmm10
  vmovsd xmm10, xmm10, xmm14
  mov rax, 3180552916
  movq xmm12, rax
  vmulss xmm12, xmm12, xmm10
  mov eax, 1052815094
  mov qword ptr [rsp], rax
  mov rax, qword ptr [rsp]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1063094831
  mov qword ptr [rsp + 8], rax
  mov rax, qword ptr [rsp + 8]
  movq xmm15, rax
  vsubss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1066840820
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 16]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1066512589
  mov qword ptr [rsp + 24], rax
  mov rax, qword ptr [rsp + 24]
  movq xmm15, rax
  vsubss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1069177321
  mov qword ptr [rsp + 32], rax
  mov rax, qword ptr [rsp + 32]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  vmulss xmm12, xmm12, xmm10
  mov eax, 1040125254
  mov qword ptr [rsp + 40], rax
  mov rax, qword ptr [rsp + 40]
  movq xmm15, rax
  vaddss xmm12, xmm12, xmm15
  vmulss xmm10, xmm12, xmm10
  mov eax, 1030728643
  movq xmm12, rax
  vsubss xmm10, xmm10, xmm12
  mov eax, 0
  movq xmm12, rax
  ucomiss xmm10, xmm12
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  jne .L_mw_cinema_grade_vig_srgb_f32_avx2_bb28
  vmovsd xmm10, xmm10, xmm11
  jmp .L_mw_cinema_grade_vig_srgb_f32_avx2_bb32
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb28:
  mov eax, 1065353216
  movq xmm11, rax
  ucomiss xmm11, xmm10
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  je .L_mw_cinema_grade_vig_srgb_f32_avx2_bb30
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb32:
  jmp .L_mw_cinema_grade_vig_srgb_f32_avx2_bb33
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb30:
  mov eax, 1065353216
  movq xmm10, rax
  jmp .L_mw_cinema_grade_vig_srgb_f32_avx2_bb32
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb23:
  mov eax, 1065353216
  movq xmm10, rax
  jmp .L_mw_cinema_grade_vig_srgb_f32_avx2_bb25
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb20:
  add rsp, 48
  pop rbx
  ret
.L_mw_cinema_grade_vig_srgb_f32_avx2_bb11:
  add rsp, 48
  pop rbx
  ret
.size mw_cinema_grade_vig_srgb_f32_avx2, .-mw_cinema_grade_vig_srgb_f32_avx2

.globl mw_cinema_grain_dither_row_f32_avx2
.type mw_cinema_grain_dither_row_f32_avx2, @function
mw_cinema_grain_dither_row_f32_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 112
  mov r8d, r8d
  mov r9d, r9d
  mov ebx, dword ptr [rsp + 168]
  mov r12d, dword ptr [rsp + 176]
  mov r14d, dword ptr [rsp + 184]
  mov r15d, dword ptr [rsp + 192]
  mov r13, rsi
  cmp rcx, r13
  jb .L_mw_cinema_grain_dither_row_f32_avx2_bb1
  mov qword ptr [rsp + 104], r13
  jmp .L_mw_cinema_grain_dither_row_f32_avx2_bb2
.L_mw_cinema_grain_dither_row_f32_avx2_bb1:
  mov qword ptr [rsp + 104], rcx
.L_mw_cinema_grain_dither_row_f32_avx2_bb2:
  mov rax, qword ptr [rsp + 104]
  test rax, rax
  je .L_mw_cinema_grain_dither_row_f32_avx2_bb5
  mov rax, qword ptr [rsp + 104]
  cmp rax, rsi
  ja .L_mw_cinema_grain_dither_row_f32_avx2_bb5
  mov rax, qword ptr [rsp + 104]
  cmp rax, rcx
  ja .L_mw_cinema_grain_dither_row_f32_avx2_bb5
  lea rcx, [rip + cinema_avx2_consts]
  lea rsi, [rip + cinema_avx2_iota]
  vmovdqu ymm0, ymmword ptr [rsi]
  vpbroadcastd ymm1, dword ptr [rcx + 72]
  vpbroadcastd ymm2, dword ptr [rcx + 76]
  xor esi, esi
  mov rax, qword ptr [rsp + 104]
  cmp rax, 8
  jb .L_mw_cinema_grain_dither_row_f32_avx2_bb11
  mov r13, qword ptr [rsp + 104]
  sub r13, 8
  cmp rsi, r13
  ja .L_mw_cinema_grain_dither_row_f32_avx2_bb11
.L_mw_cinema_grain_dither_row_f32_avx2_bb9:
  vpbroadcastd ymm3, dword ptr [rcx + 84]
  vpaddd ymm4, ymm0, ymm3
  vmovd xmm5, r8d
  vpbroadcastd ymm5, xmm5
  vpaddd ymm6, ymm0, ymm5
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm1
  vpsrld ymm7, ymm6, 15
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm2
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpsrld ymm6, ymm6, 8
  vcvtdq2ps ymm8, ymm6
  vmovd xmm5, r9d
  vpbroadcastd ymm5, xmm5
  vpaddd ymm6, ymm0, ymm5
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm1
  vpsrld ymm7, ymm6, 15
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm2
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpsrld ymm6, ymm6, 8
  vcvtdq2ps ymm3, ymm6
  vaddps ymm8, ymm8, ymm3
  vbroadcastss ymm3, dword ptr [rcx + 48]
  vmulps ymm8, ymm8, ymm3
  vbroadcastss ymm3, dword ptr [rcx + 68]
  vaddps ymm8, ymm8, ymm3
  vbroadcastss ymm3, dword ptr [rcx + 56]
  vmulps ymm8, ymm8, ymm3
  vmovd xmm5, ebx
  vpbroadcastd ymm5, xmm5
  vpaddd ymm6, ymm0, ymm5
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm1
  vpsrld ymm7, ymm6, 15
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm2
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpsrld ymm6, ymm6, 8
  vcvtdq2ps ymm9, ymm6
  vpaddd ymm6, ymm4, ymm5
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm1
  vpsrld ymm7, ymm6, 15
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm2
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpsrld ymm6, ymm6, 8
  vcvtdq2ps ymm3, ymm6
  vaddps ymm9, ymm9, ymm3
  vmovd xmm5, r12d
  vpbroadcastd ymm5, xmm5
  vpaddd ymm6, ymm0, ymm5
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm1
  vpsrld ymm7, ymm6, 15
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm2
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpsrld ymm6, ymm6, 8
  vcvtdq2ps ymm3, ymm6
  vaddps ymm9, ymm9, ymm3
  vpaddd ymm6, ymm4, ymm5
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm1
  vpsrld ymm7, ymm6, 15
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm2
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpsrld ymm6, ymm6, 8
  vcvtdq2ps ymm3, ymm6
  vaddps ymm9, ymm9, ymm3
  vbroadcastss ymm3, dword ptr [rcx + 48]
  vmulps ymm9, ymm9, ymm3
  vbroadcastss ymm3, dword ptr [rcx + 60]
  vmulps ymm9, ymm9, ymm3
  vbroadcastss ymm3, dword ptr [rcx + 68]
  vaddps ymm9, ymm9, ymm3
  vbroadcastss ymm3, dword ptr [rcx + 64]
  vfmadd231ps ymm8, ymm9, ymm3
  vmovups ymmword ptr [rdi + rsi*4], ymm8
  vmovd xmm5, r14d
  vpbroadcastd ymm5, xmm5
  vpaddd ymm6, ymm0, ymm5
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm1
  vpsrld ymm7, ymm6, 15
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm2
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpsrld ymm6, ymm6, 8
  vcvtdq2ps ymm8, ymm6
  vmovd xmm5, r15d
  vpbroadcastd ymm5, xmm5
  vpaddd ymm6, ymm0, ymm5
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm1
  vpsrld ymm7, ymm6, 15
  vpxor ymm6, ymm6, ymm7
  vpmulld ymm6, ymm6, ymm2
  vpsrld ymm7, ymm6, 16
  vpxor ymm6, ymm6, ymm7
  vpsrld ymm6, ymm6, 8
  vcvtdq2ps ymm3, ymm6
  vsubps ymm8, ymm8, ymm3
  vbroadcastss ymm3, dword ptr [rcx + 48]
  vmulps ymm8, ymm8, ymm3
  vbroadcastss ymm3, dword ptr [rcx + 52]
  vmulps ymm8, ymm8, ymm3
  vmovups ymmword ptr [rdx + rsi*4], ymm8
  vpbroadcastd ymm3, dword ptr [rcx + 80]
  vpaddd ymm0, ymm0, ymm3
  add rsi, 8
  cmp rsi, r13
  jbe .L_mw_cinema_grain_dither_row_f32_avx2_bb9
.L_mw_cinema_grain_dither_row_f32_avx2_bb11:
  vzeroupper
.L_mw_cinema_grain_dither_row_f32_avx2_bb12:
  mov r10, qword ptr [rsp + 104]
  cmp rsi, r10
  jae .L_mw_cinema_grain_dither_row_f32_avx2_bb14
  mov ecx, esi
  mov r13, rcx
  add r13d, r8d
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  mov eax, 2146121005
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 15
  xor r13d, ebp
  mov rax, 2221713035
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  shr r13d, 8
  mov rax, r13
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm10, xmm10, xmm14
  mov eax, 864026624
  movq xmm11, rax
  vmulss xmm10, xmm10, xmm11
  mov r13, rcx
  add r13d, r9d
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  mov eax, 2146121005
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 15
  xor r13d, ebp
  mov rax, 2221713035
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  shr r13d, 8
  mov rax, r13
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm11, xmm11, xmm14
  mov eax, 864026624
  movq xmm12, rax
  vmulss xmm11, xmm11, xmm12
  mov r13, rcx
  add r13d, ebx
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  mov eax, 2146121005
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 15
  xor r13d, ebp
  mov rax, 2221713035
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  shr r13d, 8
  mov rax, r13
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm12, xmm12, xmm14
  mov eax, 864026624
  mov qword ptr [rsp], rax
  mov rax, qword ptr [rsp]
  movq xmm15, rax
  vmulss xmm12, xmm12, xmm15
  mov eax, 1
  mov r13d, eax
  add r13d, ecx
  add r13d, ebx
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  mov eax, 2146121005
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 15
  xor r13d, ebp
  mov rax, 2221713035
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  shr r13d, 8
  mov rax, r13
  mov eax, eax
  cvtsi2ss xmm14, rax
  movq rax, xmm14
  mov qword ptr [rsp + 8], rax
  mov eax, 864026624
  mov qword ptr [rsp + 16], rax
  mov rax, qword ptr [rsp + 8]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 16]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 24], rax
  mov rax, qword ptr [rsp + 24]
  mov qword ptr [rsp + 32], rax
  mov r13, rcx
  add r13d, r12d
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  mov eax, 2146121005
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 15
  xor r13d, ebp
  mov rax, 2221713035
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  shr r13d, 8
  mov rax, r13
  mov eax, eax
  cvtsi2ss xmm14, rax
  movq rax, xmm14
  mov qword ptr [rsp + 40], rax
  mov eax, 864026624
  mov qword ptr [rsp + 48], rax
  mov rax, qword ptr [rsp + 40]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 48]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 56], rax
  mov rax, qword ptr [rsp + 56]
  mov qword ptr [rsp + 64], rax
  mov eax, 1
  mov r13d, eax
  add r13d, ecx
  add r13d, r12d
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  mov eax, 2146121005
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 15
  xor r13d, ebp
  mov rax, 2221713035
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  shr r13d, 8
  mov rax, r13
  mov eax, eax
  cvtsi2ss xmm14, rax
  movq rax, xmm14
  mov qword ptr [rsp + 72], rax
  mov eax, 864026624
  mov qword ptr [rsp + 80], rax
  mov rax, qword ptr [rsp + 72]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 80]
  movq xmm15, rax
  vmulss xmm14, xmm14, xmm15
  movq rax, xmm14
  mov qword ptr [rsp + 88], rax
  mov rax, qword ptr [rsp + 88]
  mov qword ptr [rsp + 96], rax
  vaddss xmm10, xmm10, xmm11
  mov eax, 1065353216
  movq xmm11, rax
  vsubss xmm10, xmm10, xmm11
  mov rax, qword ptr [rsp + 32]
  movq xmm15, rax
  vaddss xmm11, xmm12, xmm15
  mov rax, qword ptr [rsp + 64]
  movq xmm14, rax
  mov rax, qword ptr [rsp + 96]
  movq xmm15, rax
  vaddss xmm12, xmm14, xmm15
  vaddss xmm11, xmm11, xmm12
  mov eax, 1061158912
  movq xmm12, rax
  vmulss xmm10, xmm10, xmm12
  mov eax, 1056964608
  movq xmm12, rax
  vmulss xmm11, xmm11, xmm12
  mov eax, 1065353216
  movq xmm12, rax
  vsubss xmm11, xmm11, xmm12
  mov eax, 1065772646
  movq xmm12, rax
  vmulss xmm11, xmm11, xmm12
  vaddss xmm10, xmm10, xmm11
  vmovss dword ptr [rdi + rsi*4], xmm10
  mov r13, rcx
  add r13d, r14d
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  mov eax, 2146121005
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 15
  xor r13d, ebp
  mov rax, 2221713035
  mov ebp, eax
  imul r13d, ebp
  mov rbp, r13
  shr ebp, 16
  xor r13d, ebp
  shr r13d, 8
  mov rax, r13
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm10, xmm10, xmm14
  mov eax, 864026624
  movq xmm11, rax
  vmulss xmm10, xmm10, xmm11
  add ecx, r15d
  mov r13, rcx
  shr r13d, 16
  xor ecx, r13d
  mov eax, 2146121005
  mov r13d, eax
  imul ecx, r13d
  mov r13, rcx
  shr r13d, 15
  xor ecx, r13d
  mov rax, 2221713035
  mov r13d, eax
  imul ecx, r13d
  mov r13, rcx
  shr r13d, 16
  xor ecx, r13d
  shr ecx, 8
  mov rax, rcx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm11, xmm11, xmm14
  mov eax, 864026624
  movq xmm12, rax
  vmulss xmm11, xmm11, xmm12
  vsubss xmm10, xmm10, xmm11
  mov eax, 998277249
  movq xmm11, rax
  vmulss xmm10, xmm10, xmm11
  vmovss dword ptr [rdx + rsi*4], xmm10
  add rsi, 1
  jmp .L_mw_cinema_grain_dither_row_f32_avx2_bb12
.L_mw_cinema_grain_dither_row_f32_avx2_bb14:
  add rsp, 112
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_cinema_grain_dither_row_f32_avx2_bb5:
  add rsp, 112
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_cinema_grain_dither_row_f32_avx2, .-mw_cinema_grain_dither_row_f32_avx2

.globl mw_cinema_load_bgra_srgb_f32_avx2
.type mw_cinema_load_bgra_srgb_f32_avx2, @function
mw_cinema_load_bgra_srgb_f32_avx2:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  cmp r9, 256
  jb .L_mw_cinema_load_bgra_srgb_f32_avx2_bb2
  cmp rsi, 4
  jb .L_mw_cinema_load_bgra_srgb_f32_avx2_bb2
  mov r14, rcx
  mov r9, rsi
  shr r9, 2
  cmp r9, r14
  jae .L_mw_cinema_load_bgra_srgb_f32_avx2_bb5
  mov r14, r9
.L_mw_cinema_load_bgra_srgb_f32_avx2_bb5:
  test r14, r14
  je .L_mw_cinema_load_bgra_srgb_f32_avx2_bb7
  cmp r14, rcx
  ja .L_mw_cinema_load_bgra_srgb_f32_avx2_bb7
  xor ecx, ecx
  xor r9d, r9d
  cmp r14, 2
  jb .L_mw_cinema_load_bgra_srgb_f32_avx2_bb14
  cmp rsi, 8
  jb .L_mw_cinema_load_bgra_srgb_f32_avx2_bb14
  mov r15, r14
  sub r15, 2
  mov rbp, rsi
  sub rbp, 8
.L_mw_cinema_load_bgra_srgb_f32_avx2_bb11:
  cmp rcx, r15
  ja .L_mw_cinema_load_bgra_srgb_f32_avx2_bb14
  cmp r9, rbp
  ja .L_mw_cinema_load_bgra_srgb_f32_avx2_bb14
  mov ebx, dword ptr [rdx + rcx*4]
  mov r12d, dword ptr [rdx + rcx*4 + 4]
  mov r13, rbx
  shr r13d, 16
  and r13d, 255
  vmovss xmm0, dword ptr [r8 + r13*4]
  vmovss dword ptr [rdi + r9*4], xmm0
  mov r13, rbx
  shr r13d, 8
  and r13d, 255
  vmovss xmm0, dword ptr [r8 + r13*4]
  vmovss dword ptr [rdi + r9*4 + 4], xmm0
  mov r13, rbx
  and r13d, 255
  vmovss xmm0, dword ptr [r8 + r13*4]
  vmovss dword ptr [rdi + r9*4 + 8], xmm0
  shr ebx, 24
  and ebx, 255
  mov rax, rbx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm0, xmm0, xmm14
  mov eax, 998277249
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + r9*4 + 12], xmm0
  mov rbx, r12
  shr ebx, 16
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 16], xmm0
  mov rbx, r12
  shr ebx, 8
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 20], xmm0
  mov rbx, r12
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 24], xmm0
  shr r12d, 24
  and r12d, 255
  mov rax, r12
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm0, xmm0, xmm14
  mov eax, 998277249
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + r9*4 + 28], xmm0
  add rcx, 2
  add r9, 8
  jmp .L_mw_cinema_load_bgra_srgb_f32_avx2_bb11
.L_mw_cinema_load_bgra_srgb_f32_avx2_bb14:
  mov r12, rsi
  sub r12, 4
.L_mw_cinema_load_bgra_srgb_f32_avx2_bb15:
  cmp rcx, r14
  jae .L_mw_cinema_load_bgra_srgb_f32_avx2_bb17
  cmp r9, r12
  ja .L_mw_cinema_load_bgra_srgb_f32_avx2_bb17
  mov esi, dword ptr [rdx + rcx*4]
  mov rbx, rsi
  shr ebx, 16
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4], xmm0
  mov rbx, rsi
  shr ebx, 8
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 4], xmm0
  mov rbx, rsi
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 8], xmm0
  shr esi, 24
  and esi, 255
  mov rax, rsi
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm0, xmm0, xmm14
  mov eax, 998277249
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + r9*4 + 12], xmm0
  add rcx, 1
  add r9, 4
  jmp .L_mw_cinema_load_bgra_srgb_f32_avx2_bb15
.L_mw_cinema_load_bgra_srgb_f32_avx2_bb17:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_cinema_load_bgra_srgb_f32_avx2_bb7:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_cinema_load_bgra_srgb_f32_avx2_bb2:
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_cinema_load_bgra_srgb_f32_avx2, .-mw_cinema_load_bgra_srgb_f32_avx2

.section .note.GNU-stack,"",@progbits
