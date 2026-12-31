.intel_syntax noprefix
.section .rodata
.balign 64
cinema_avx512_consts:
  .byte 0, 0, 0, 0, 0, 0, 128, 63, 82, 184, 78, 65, 28, 46, 77, 59
  .byte 212, 98, 147, 189, 246, 174, 192, 62, 47, 138, 93, 191, 244, 178, 150, 63
  .byte 205, 176, 145, 191, 233, 89, 186, 63, 70, 13, 255, 61, 195, 171, 111, 189
  .byte 0, 0, 128, 51, 129, 128, 128, 59, 0, 0, 64, 63, 0, 0, 0, 63
  .byte 102, 102, 134, 63, 0, 0, 128, 191, 45, 53, 235, 127, 139, 166, 108, 132
  .byte 16, 0, 0, 0, 1, 0, 0, 0
.balign 64
cinema_avx512_iota:
  .byte 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0
  .byte 4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0
  .byte 8, 0, 0, 0, 9, 0, 0, 0, 10, 0, 0, 0, 11, 0, 0, 0
  .byte 12, 0, 0, 0, 13, 0, 0, 0, 14, 0, 0, 0, 15, 0, 0, 0
.text

.globl mw_cinema_encode_srgb_f32_avx512
.type mw_cinema_encode_srgb_f32_avx512, @function
mw_cinema_encode_srgb_f32_avx512:
  mov r8, rsi
  cmp rcx, r8
  jae .L_mw_cinema_encode_srgb_f32_avx512_bb2
  mov r8, rcx
.L_mw_cinema_encode_srgb_f32_avx512_bb2:
  test r8, r8
  je .L_mw_cinema_encode_srgb_f32_avx512_bb5
  cmp r8, rsi
  ja .L_mw_cinema_encode_srgb_f32_avx512_bb5
  cmp r8, rcx
  ja .L_mw_cinema_encode_srgb_f32_avx512_bb5
  lea r9, [rip + cinema_avx512_consts]
  vbroadcastss zmm0, dword ptr [r9]
  vbroadcastss zmm1, dword ptr [r9 + 4]
  vbroadcastss zmm2, dword ptr [r9 + 8]
  vbroadcastss zmm3, dword ptr [r9 + 12]
  vbroadcastss zmm4, dword ptr [r9 + 16]
  vbroadcastss zmm5, dword ptr [r9 + 20]
  vbroadcastss zmm6, dword ptr [r9 + 24]
  vbroadcastss zmm7, dword ptr [r9 + 28]
  vbroadcastss zmm8, dword ptr [r9 + 32]
  vbroadcastss zmm9, dword ptr [r9 + 36]
  vbroadcastss zmm10, dword ptr [r9 + 40]
  vbroadcastss zmm11, dword ptr [r9 + 44]
  xor r9d, r9d
  cmp r8, 16
  jb .L_mw_cinema_encode_srgb_f32_avx512_bb11
  mov rcx, r8
  sub rcx, 16
  cmp r9, rcx
  ja .L_mw_cinema_encode_srgb_f32_avx512_bb11
.L_mw_cinema_encode_srgb_f32_avx512_bb9:
  vmovups zmm12, zmmword ptr [rdx + r9*4]
  vmaxps zmm12, zmm12, zmm0
  vminps zmm12, zmm12, zmm1
  vsqrtps zmm13, zmm12
  vsqrtps zmm13, zmm13
  vmovaps zmm14, zmm5
  vfmadd231ps zmm14, zmm4, zmm13
  vmovaps zmm15, zmm6
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm7
  vfmadd231ps zmm14, zmm15, zmm13
  vmovaps zmm15, zmm8
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm9
  vfmadd231ps zmm14, zmm15, zmm13
  vmovaps zmm15, zmm10
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm11
  vfmadd231ps zmm14, zmm15, zmm13
  vmaxps zmm14, zmm14, zmm0
  vminps zmm14, zmm14, zmm1
  vmulps zmm15, zmm12, zmm2
  vpsubd zmm13, zmm12, zmm3
  vpsrad zmm13, zmm13, 31
  vpxord zmm15, zmm15, zmm14
  vpandd zmm15, zmm15, zmm13
  vpxord zmm14, zmm14, zmm15
  vmovups zmmword ptr [rdi + r9*4], zmm14
  add r9, 16
  cmp r9, rcx
  jbe .L_mw_cinema_encode_srgb_f32_avx512_bb9
.L_mw_cinema_encode_srgb_f32_avx512_bb11:
  cmp r9, r8
  jae .L_mw_cinema_encode_srgb_f32_avx512_bb15
  sub r8, r9
  cmp r8, 16
  jae .L_mw_cinema_encode_srgb_f32_avx512_bb15
  mov r11, -1
  bzhi r11, r11, r8
  kmovw k1, r11d
  vmovups zmm12{k1}{z}, zmmword ptr [rdx + r9*4]
  vmaxps zmm12, zmm12, zmm0
  vminps zmm12, zmm12, zmm1
  vsqrtps zmm13, zmm12
  vsqrtps zmm13, zmm13
  vmovaps zmm14, zmm5
  vfmadd231ps zmm14, zmm4, zmm13
  vmovaps zmm15, zmm6
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm7
  vfmadd231ps zmm14, zmm15, zmm13
  vmovaps zmm15, zmm8
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm9
  vfmadd231ps zmm14, zmm15, zmm13
  vmovaps zmm15, zmm10
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm11
  vfmadd231ps zmm14, zmm15, zmm13
  vmaxps zmm14, zmm14, zmm0
  vminps zmm14, zmm14, zmm1
  vmulps zmm15, zmm12, zmm2
  vpsubd zmm13, zmm12, zmm3
  vpsrad zmm13, zmm13, 31
  vpxord zmm15, zmm15, zmm14
  vpandd zmm15, zmm15, zmm13
  vpxord zmm14, zmm14, zmm15
  vmovups zmmword ptr [rdi + r9*4]{k1}, zmm14
.L_mw_cinema_encode_srgb_f32_avx512_bb15:
  vzeroupper
  ret
.L_mw_cinema_encode_srgb_f32_avx512_bb5:
  ret
.size mw_cinema_encode_srgb_f32_avx512, .-mw_cinema_encode_srgb_f32_avx512

.globl mw_cinema_grade_vig_srgb_f32_avx512
.type mw_cinema_grade_vig_srgb_f32_avx512, @function
mw_cinema_grade_vig_srgb_f32_avx512:
  push rbx
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_avx512_bb2
  mov rbx, rcx
.L_mw_cinema_grade_vig_srgb_f32_avx512_bb2:
  cmp r9, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_avx512_bb4
  mov rbx, r9
.L_mw_cinema_grade_vig_srgb_f32_avx512_bb4:
  mov rax, qword ptr [rsp + 24]
  cmp rax, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_avx512_bb6
  mov rbx, qword ptr [rsp + 24]
.L_mw_cinema_grade_vig_srgb_f32_avx512_bb6:
  test rbx, rbx
  je .L_mw_cinema_grade_vig_srgb_f32_avx512_bb11
  cmp rbx, rsi
  ja .L_mw_cinema_grade_vig_srgb_f32_avx512_bb11
  cmp rbx, rcx
  ja .L_mw_cinema_grade_vig_srgb_f32_avx512_bb11
  cmp rbx, r9
  ja .L_mw_cinema_grade_vig_srgb_f32_avx512_bb11
  mov r10, qword ptr [rsp + 24]
  cmp rbx, r10
  ja .L_mw_cinema_grade_vig_srgb_f32_avx512_bb11
  lea r9, [rip + cinema_avx512_consts]
  vbroadcastss zmm0, dword ptr [r9]
  vbroadcastss zmm1, dword ptr [r9 + 4]
  vbroadcastss zmm2, dword ptr [r9 + 8]
  vbroadcastss zmm3, dword ptr [r9 + 12]
  vbroadcastss zmm4, dword ptr [r9 + 16]
  vbroadcastss zmm5, dword ptr [r9 + 20]
  vbroadcastss zmm6, dword ptr [r9 + 24]
  vbroadcastss zmm7, dword ptr [r9 + 28]
  vbroadcastss zmm8, dword ptr [r9 + 32]
  vbroadcastss zmm9, dword ptr [r9 + 36]
  vbroadcastss zmm10, dword ptr [r9 + 40]
  vbroadcastss zmm11, dword ptr [r9 + 44]
  xor r9d, r9d
  cmp rbx, 16
  jb .L_mw_cinema_grade_vig_srgb_f32_avx512_bb17
  mov rcx, rbx
  sub rcx, 16
  cmp r9, rcx
  ja .L_mw_cinema_grade_vig_srgb_f32_avx512_bb17
.L_mw_cinema_grade_vig_srgb_f32_avx512_bb15:
  vmovups zmm12, zmmword ptr [rdx + r9*4]
  vaddps zmm12, zmm12, zmmword ptr [r8 + r9*4]
  mov r10, qword ptr [rsp + 16]
  vmulps zmm12, zmm12, zmmword ptr [r10 + r9*4]
  vmaxps zmm12, zmm12, zmm0
  vminps zmm12, zmm12, zmm1
  vsqrtps zmm13, zmm12
  vsqrtps zmm13, zmm13
  vmovaps zmm14, zmm5
  vfmadd231ps zmm14, zmm4, zmm13
  vmovaps zmm15, zmm6
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm7
  vfmadd231ps zmm14, zmm15, zmm13
  vmovaps zmm15, zmm8
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm9
  vfmadd231ps zmm14, zmm15, zmm13
  vmovaps zmm15, zmm10
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm11
  vfmadd231ps zmm14, zmm15, zmm13
  vmaxps zmm14, zmm14, zmm0
  vminps zmm14, zmm14, zmm1
  vmulps zmm15, zmm12, zmm2
  vpsubd zmm13, zmm12, zmm3
  vpsrad zmm13, zmm13, 31
  vpxord zmm15, zmm15, zmm14
  vpandd zmm15, zmm15, zmm13
  vpxord zmm14, zmm14, zmm15
  vmovups zmmword ptr [rdi + r9*4], zmm14
  add r9, 16
  cmp r9, rcx
  jbe .L_mw_cinema_grade_vig_srgb_f32_avx512_bb15
.L_mw_cinema_grade_vig_srgb_f32_avx512_bb17:
  cmp r9, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_avx512_bb21
  sub rbx, r9
  cmp rbx, 16
  jae .L_mw_cinema_grade_vig_srgb_f32_avx512_bb21
  mov r11, -1
  bzhi r11, r11, rbx
  kmovw k1, r11d
  vmovups zmm12{k1}{z}, zmmword ptr [rdx + r9*4]
  vmovups zmm13{k1}{z}, zmmword ptr [r8 + r9*4]
  mov r10, qword ptr [rsp + 16]
  vmovups zmm14{k1}{z}, zmmword ptr [r10 + r9*4]
  vaddps zmm12, zmm12, zmm13
  vmulps zmm12, zmm12, zmm14
  vmaxps zmm12, zmm12, zmm0
  vminps zmm12, zmm12, zmm1
  vsqrtps zmm13, zmm12
  vsqrtps zmm13, zmm13
  vmovaps zmm14, zmm5
  vfmadd231ps zmm14, zmm4, zmm13
  vmovaps zmm15, zmm6
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm7
  vfmadd231ps zmm14, zmm15, zmm13
  vmovaps zmm15, zmm8
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm9
  vfmadd231ps zmm14, zmm15, zmm13
  vmovaps zmm15, zmm10
  vfmadd231ps zmm15, zmm14, zmm13
  vmovaps zmm14, zmm11
  vfmadd231ps zmm14, zmm15, zmm13
  vmaxps zmm14, zmm14, zmm0
  vminps zmm14, zmm14, zmm1
  vmulps zmm15, zmm12, zmm2
  vpsubd zmm13, zmm12, zmm3
  vpsrad zmm13, zmm13, 31
  vpxord zmm15, zmm15, zmm14
  vpandd zmm15, zmm15, zmm13
  vpxord zmm14, zmm14, zmm15
  vmovups zmmword ptr [rdi + r9*4]{k1}, zmm14
.L_mw_cinema_grade_vig_srgb_f32_avx512_bb21:
  vzeroupper
  pop rbx
  ret
.L_mw_cinema_grade_vig_srgb_f32_avx512_bb11:
  pop rbx
  ret
.size mw_cinema_grade_vig_srgb_f32_avx512, .-mw_cinema_grade_vig_srgb_f32_avx512

.globl mw_cinema_grain_dither_row_f32_avx512
.type mw_cinema_grain_dither_row_f32_avx512, @function
mw_cinema_grain_dither_row_f32_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  mov r8d, r8d
  mov r9d, r9d
  mov r12d, dword ptr [rsp + 48]
  mov r13d, dword ptr [rsp + 56]
  mov r14d, dword ptr [rsp + 64]
  mov r15d, dword ptr [rsp + 72]
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_cinema_grain_dither_row_f32_avx512_bb2
  mov rbx, rcx
.L_mw_cinema_grain_dither_row_f32_avx512_bb2:
  test rbx, rbx
  je .L_mw_cinema_grain_dither_row_f32_avx512_bb5
  cmp rbx, rsi
  ja .L_mw_cinema_grain_dither_row_f32_avx512_bb5
  cmp rbx, rcx
  ja .L_mw_cinema_grain_dither_row_f32_avx512_bb5
  lea rcx, [rip + cinema_avx512_consts]
  lea rsi, [rip + cinema_avx512_iota]
  vmovdqu32 zmm6, zmmword ptr [rsi]
  vpbroadcastd zmm7, dword ptr [rcx + 80]
  vpbroadcastd zmm8, dword ptr [rcx + 84]
  vpbroadcastd zmm9, dword ptr [rcx + 72]
  vpbroadcastd zmm10, dword ptr [rcx + 76]
  vbroadcastss zmm11, dword ptr [rcx + 48]
  vbroadcastss zmm12, dword ptr [rcx + 52]
  vbroadcastss zmm13, dword ptr [rcx + 56]
  vbroadcastss zmm14, dword ptr [rcx + 60]
  vbroadcastss zmm15, dword ptr [rcx + 64]
  vbroadcastss zmm16, dword ptr [rcx + 68]
  vmovd xmm0, r8d
  vpbroadcastd zmm0, xmm0
  vmovd xmm1, r9d
  vpbroadcastd zmm1, xmm1
  vmovd xmm2, r12d
  vpbroadcastd zmm2, xmm2
  vmovd xmm3, r13d
  vpbroadcastd zmm3, xmm3
  vmovd xmm4, r14d
  vpbroadcastd zmm4, xmm4
  vmovd xmm5, r15d
  vpbroadcastd zmm5, xmm5
  xor r9d, r9d
  cmp rbx, 16
  jb .L_mw_cinema_grain_dither_row_f32_avx512_bb11
  mov r8, rbx
  sub r8, 16
  cmp r9, r8
  ja .L_mw_cinema_grain_dither_row_f32_avx512_bb11
.L_mw_cinema_grain_dither_row_f32_avx512_bb9:
  vpaddd zmm17, zmm6, zmm8
  vpaddd zmm18, zmm6, zmm0
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm20, zmm18
  vpaddd zmm18, zmm6, zmm1
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vaddps zmm20, zmm20, zmm21
  vmulps zmm20, zmm20, zmm11
  vaddps zmm20, zmm20, zmm16
  vmulps zmm20, zmm20, zmm13
  vpaddd zmm18, zmm6, zmm2
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm22, zmm18
  vpaddd zmm18, zmm17, zmm2
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vaddps zmm22, zmm22, zmm21
  vpaddd zmm18, zmm6, zmm3
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vaddps zmm22, zmm22, zmm21
  vpaddd zmm18, zmm17, zmm3
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vaddps zmm22, zmm22, zmm21
  vmulps zmm22, zmm22, zmm11
  vmulps zmm22, zmm22, zmm14
  vaddps zmm22, zmm22, zmm16
  vfmadd231ps zmm20, zmm22, zmm15
  vmovups zmmword ptr [rdi + r9*4], zmm20
  vpaddd zmm18, zmm6, zmm4
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm20, zmm18
  vpaddd zmm18, zmm6, zmm5
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vsubps zmm20, zmm20, zmm21
  vmulps zmm20, zmm20, zmm11
  vmulps zmm20, zmm20, zmm12
  vmovups zmmword ptr [rdx + r9*4], zmm20
  vpaddd zmm6, zmm6, zmm7
  add r9, 16
  cmp r9, r8
  jbe .L_mw_cinema_grain_dither_row_f32_avx512_bb9
.L_mw_cinema_grain_dither_row_f32_avx512_bb11:
  cmp r9, rbx
  jae .L_mw_cinema_grain_dither_row_f32_avx512_bb15
  sub rbx, r9
  cmp rbx, 16
  jae .L_mw_cinema_grain_dither_row_f32_avx512_bb15
  mov r11, -1
  bzhi r11, r11, rbx
  kmovw k1, r11d
  vpaddd zmm17, zmm6, zmm8
  vpaddd zmm18, zmm6, zmm0
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm20, zmm18
  vpaddd zmm18, zmm6, zmm1
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vaddps zmm20, zmm20, zmm21
  vmulps zmm20, zmm20, zmm11
  vaddps zmm20, zmm20, zmm16
  vmulps zmm20, zmm20, zmm13
  vpaddd zmm18, zmm6, zmm2
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm22, zmm18
  vpaddd zmm18, zmm17, zmm2
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vaddps zmm22, zmm22, zmm21
  vpaddd zmm18, zmm6, zmm3
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vaddps zmm22, zmm22, zmm21
  vpaddd zmm18, zmm17, zmm3
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vaddps zmm22, zmm22, zmm21
  vmulps zmm22, zmm22, zmm11
  vmulps zmm22, zmm22, zmm14
  vaddps zmm22, zmm22, zmm16
  vfmadd231ps zmm20, zmm22, zmm15
  vmovups zmmword ptr [rdi + r9*4]{k1}, zmm20
  vpaddd zmm18, zmm6, zmm4
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm20, zmm18
  vpaddd zmm18, zmm6, zmm5
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm9
  vpsrld zmm19, zmm18, 15
  vpxord zmm18, zmm18, zmm19
  vpmulld zmm18, zmm18, zmm10
  vpsrld zmm19, zmm18, 16
  vpxord zmm18, zmm18, zmm19
  vpsrld zmm18, zmm18, 8
  vcvtdq2ps zmm21, zmm18
  vsubps zmm20, zmm20, zmm21
  vmulps zmm20, zmm20, zmm11
  vmulps zmm20, zmm20, zmm12
  vmovups zmmword ptr [rdx + r9*4]{k1}, zmm20
.L_mw_cinema_grain_dither_row_f32_avx512_bb15:
  vzeroupper
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_cinema_grain_dither_row_f32_avx512_bb5:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_cinema_grain_dither_row_f32_avx512, .-mw_cinema_grain_dither_row_f32_avx512

.globl mw_cinema_load_bgra_srgb_f32_avx512
.type mw_cinema_load_bgra_srgb_f32_avx512, @function
mw_cinema_load_bgra_srgb_f32_avx512:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  cmp r9, 256
  jb .L_mw_cinema_load_bgra_srgb_f32_avx512_bb2
  cmp rsi, 4
  jb .L_mw_cinema_load_bgra_srgb_f32_avx512_bb2
  mov rbp, rcx
  mov r9, rsi
  shr r9, 2
  cmp r9, rbp
  jae .L_mw_cinema_load_bgra_srgb_f32_avx512_bb5
  mov rbp, r9
.L_mw_cinema_load_bgra_srgb_f32_avx512_bb5:
  test rbp, rbp
  je .L_mw_cinema_load_bgra_srgb_f32_avx512_bb7
  cmp rbp, rcx
  ja .L_mw_cinema_load_bgra_srgb_f32_avx512_bb7
  xor ecx, ecx
  xor r9d, r9d
  cmp rbp, 4
  jb .L_mw_cinema_load_bgra_srgb_f32_avx512_bb14
  cmp rsi, 16
  jb .L_mw_cinema_load_bgra_srgb_f32_avx512_bb14
  mov rax, rbp
  sub rax, 4
  mov qword ptr [rsp], rax
  mov rax, rsi
  sub rax, 16
  mov qword ptr [rsp + 8], rax
.L_mw_cinema_load_bgra_srgb_f32_avx512_bb11:
  mov r10, qword ptr [rsp]
  cmp rcx, r10
  ja .L_mw_cinema_load_bgra_srgb_f32_avx512_bb14
  mov r10, qword ptr [rsp + 8]
  cmp r9, r10
  ja .L_mw_cinema_load_bgra_srgb_f32_avx512_bb14
  mov ebx, dword ptr [rdx + rcx*4]
  mov r12d, dword ptr [rdx + rcx*4 + 4]
  mov r13d, dword ptr [rdx + rcx*4 + 8]
  mov r14d, dword ptr [rdx + rcx*4 + 12]
  mov r15, rbx
  shr r15d, 16
  and r15d, 255
  vmovss xmm0, dword ptr [r8 + r15*4]
  vmovss dword ptr [rdi + r9*4], xmm0
  mov r15, rbx
  shr r15d, 8
  and r15d, 255
  vmovss xmm0, dword ptr [r8 + r15*4]
  vmovss dword ptr [rdi + r9*4 + 4], xmm0
  mov r15, rbx
  and r15d, 255
  vmovss xmm0, dword ptr [r8 + r15*4]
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
  mov rbx, r13
  shr ebx, 16
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 32], xmm0
  mov rbx, r13
  shr ebx, 8
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 36], xmm0
  mov rbx, r13
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 40], xmm0
  shr r13d, 24
  and r13d, 255
  mov rax, r13
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm0, xmm0, xmm14
  mov eax, 998277249
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + r9*4 + 44], xmm0
  mov rbx, r14
  shr ebx, 16
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 48], xmm0
  mov rbx, r14
  shr ebx, 8
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 52], xmm0
  mov rbx, r14
  and ebx, 255
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 56], xmm0
  shr r14d, 24
  and r14d, 255
  mov rax, r14
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm0, xmm0, xmm14
  mov eax, 998277249
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + r9*4 + 60], xmm0
  add rcx, 4
  add r9, 16
  jmp .L_mw_cinema_load_bgra_srgb_f32_avx512_bb11
.L_mw_cinema_load_bgra_srgb_f32_avx512_bb14:
  mov r12, rsi
  sub r12, 4
.L_mw_cinema_load_bgra_srgb_f32_avx512_bb15:
  cmp rcx, rbp
  jae .L_mw_cinema_load_bgra_srgb_f32_avx512_bb17
  cmp r9, r12
  ja .L_mw_cinema_load_bgra_srgb_f32_avx512_bb17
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
  jmp .L_mw_cinema_load_bgra_srgb_f32_avx512_bb15
.L_mw_cinema_load_bgra_srgb_f32_avx512_bb17:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_cinema_load_bgra_srgb_f32_avx512_bb7:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_cinema_load_bgra_srgb_f32_avx512_bb2:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_cinema_load_bgra_srgb_f32_avx512, .-mw_cinema_load_bgra_srgb_f32_avx512

.section .note.GNU-stack,"",@progbits
