.intel_syntax noprefix
.text

.globl mw_add_bytes_avx2
.type mw_add_bytes_avx2, @function
mw_add_bytes_avx2:
  cmp rsi, rcx
  ja .L_mw_add_bytes_avx2_bb1
  xor r9d, r9d
  cmp rsi, 16
  jb .L_mw_add_bytes_avx2_bb19
  cmp rsi, 128
  jb .L_mw_add_bytes_avx2_bb8
  mov r8, rsi
  sub r8, 128
  cmp r9, r8
  ja .L_mw_add_bytes_avx2_bb8
.L_mw_add_bytes_avx2_bb6:
  vmovdqu ymm0, ymmword ptr [rdi + r9]
  vmovdqu ymm1, ymmword ptr [rdi + r9 + 32]
  vmovdqu ymm2, ymmword ptr [rdi + r9 + 64]
  vmovdqu ymm3, ymmword ptr [rdi + r9 + 96]
  vpaddb ymm0, ymm0, ymmword ptr [rdx + r9]
  vpaddb ymm1, ymm1, ymmword ptr [rdx + r9 + 32]
  vpaddb ymm2, ymm2, ymmword ptr [rdx + r9 + 64]
  vpaddb ymm3, ymm3, ymmword ptr [rdx + r9 + 96]
  vmovdqu ymmword ptr [rdi + r9], ymm0
  vmovdqu ymmword ptr [rdi + r9 + 32], ymm1
  vmovdqu ymmword ptr [rdi + r9 + 64], ymm2
  vmovdqu ymmword ptr [rdi + r9 + 96], ymm3
  add r9, 128
  cmp r9, r8
  jbe .L_mw_add_bytes_avx2_bb6
.L_mw_add_bytes_avx2_bb8:
  cmp rsi, 32
  jb .L_mw_add_bytes_avx2_bb13
  mov r8, rsi
  sub r8, 32
  cmp r9, r8
  ja .L_mw_add_bytes_avx2_bb13
.L_mw_add_bytes_avx2_bb11:
  vmovdqu ymm0, ymmword ptr [rdi + r9]
  vpaddb ymm0, ymm0, ymmword ptr [rdx + r9]
  vmovdqu ymmword ptr [rdi + r9], ymm0
  add r9, 32
  cmp r9, r8
  jbe .L_mw_add_bytes_avx2_bb11
.L_mw_add_bytes_avx2_bb13:
  cmp r9, rsi
  jae .L_mw_add_bytes_avx2_bb17
  mov r8, rsi
  sub r8, r9
  cmp r8, 16
  jb .L_mw_add_bytes_avx2_bb17
  vmovdqu xmm0, xmmword ptr [rdi + r9]
  vpaddb xmm0, xmm0, xmmword ptr [rdx + r9]
  vmovdqu xmmword ptr [rdi + r9], xmm0
  add r9, 16
.L_mw_add_bytes_avx2_bb17:
  vzeroupper
.L_mw_add_bytes_avx2_bb19:
  cmp r9, rsi
  jae .L_mw_add_bytes_avx2_bb21
.L_mw_add_bytes_avx2_bb20:
  movzx r8, byte ptr [rdi + r9]
  movzx rcx, byte ptr [rdx + r9]
  add r8, rcx
  mov byte ptr [rdi + r9], r8b
  add r9, 1
  cmp r9, rsi
  jb .L_mw_add_bytes_avx2_bb20
.L_mw_add_bytes_avx2_bb21:
  ret
.L_mw_add_bytes_avx2_bb1:
  ret
.size mw_add_bytes_avx2, .-mw_add_bytes_avx2

.section .note.GNU-stack,"",@progbits
