.intel_syntax noprefix
.text

.globl add_bytes_avx512_masked
.type add_bytes_avx512_masked, @function
add_bytes_avx512_masked:
  cmp rsi, rcx
  ja .L_add_bytes_avx512_masked_bb1
  xor r9d, r9d
  cmp rsi, 64
  jb .L_add_bytes_avx512_masked_bb7
  mov r8, rsi
  sub r8, 64
  cmp r9, r8
  ja .L_add_bytes_avx512_masked_bb7
.L_add_bytes_avx512_masked_bb5:
  vmovdqu8 zmm0, zmmword ptr [rdi + r9]
  vpaddb zmm0, zmm0, zmmword ptr [rdx + r9]
  vmovdqu8 zmmword ptr [rdi + r9], zmm0
  add r9, 64
  cmp r9, r8
  jbe .L_add_bytes_avx512_masked_bb5
.L_add_bytes_avx512_masked_bb7:
  cmp r9, rsi
  ja .L_add_bytes_avx512_masked_bb11
  mov r8, rsi
  sub r8, r9
  cmp r8, 64
  jae .L_add_bytes_avx512_masked_bb11
  mov r11, -1
  bzhi r11, r11, r8
  kmovq k1, r11
  vmovdqu8 zmm0{k1}{z}, zmmword ptr [rdi + r9]
  vmovdqu8 zmm1{k1}{z}, zmmword ptr [rdx + r9]
  vpaddb zmm0, zmm0, zmm1
  vmovdqu8 zmmword ptr [rdi + r9]{k1}, zmm0
.L_add_bytes_avx512_masked_bb11:
  vzeroupper
  ret
.L_add_bytes_avx512_masked_bb1:
  ret
.size add_bytes_avx512_masked, .-add_bytes_avx512_masked

.section .note.GNU-stack,"",@progbits
