.intel_syntax noprefix
.text

.globl mw_cinema_encode_srgb_f32_base
.type mw_cinema_encode_srgb_f32_base, @function
mw_cinema_encode_srgb_f32_base:
  cmp rcx, rsi
  jae .L_mw_cinema_encode_srgb_f32_base_bb2
  mov rsi, rcx
.L_mw_cinema_encode_srgb_f32_base_bb2:
  xor r9d, r9d
.L_mw_cinema_encode_srgb_f32_base_bb3:
  cmp r9, rsi
  jae .L_mw_cinema_encode_srgb_f32_base_bb5
  vmovss xmm0, dword ptr [rdx + r9*4]
  mov eax, 0
  movq xmm1, rax
  mov eax, 0
  movq xmm2, rax
  ucomiss xmm0, xmm2
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  jne .L_mw_cinema_encode_srgb_f32_base_bb6
  vmovsd xmm0, xmm0, xmm1
  jmp .L_mw_cinema_encode_srgb_f32_base_bb10
.L_mw_cinema_encode_srgb_f32_base_bb6:
  mov eax, 1065353216
  movq xmm1, rax
  ucomiss xmm1, xmm0
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  je .L_mw_cinema_encode_srgb_f32_base_bb8
.L_mw_cinema_encode_srgb_f32_base_bb10:
  mov eax, 0
  movq xmm1, rax
  mov eax, 994913820
  movq xmm2, rax
  ucomiss xmm2, xmm0
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  je .L_mw_cinema_encode_srgb_f32_base_bb12
  mov eax, 1095678034
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
.L_mw_cinema_encode_srgb_f32_base_bb18:
  vmovss dword ptr [rdi + r9*4], xmm0
  add r9, 1
  jmp .L_mw_cinema_encode_srgb_f32_base_bb3
.L_mw_cinema_encode_srgb_f32_base_bb12:
  sqrtss xmm14, xmm0
  vmovsd xmm0, xmm0, xmm14
  sqrtss xmm14, xmm0
  vmovsd xmm0, xmm0, xmm14
  mov rax, 3180552916
  movq xmm2, rax
  vmulss xmm2, xmm2, xmm0
  mov eax, 1052815094
  movq xmm3, rax
  vaddss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1063094831
  movq xmm3, rax
  vsubss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1066840820
  movq xmm3, rax
  vaddss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1066512589
  movq xmm3, rax
  vsubss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1069177321
  movq xmm3, rax
  vaddss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1040125254
  movq xmm3, rax
  vaddss xmm2, xmm2, xmm3
  vmulss xmm0, xmm2, xmm0
  mov eax, 1030728643
  movq xmm2, rax
  vsubss xmm0, xmm0, xmm2
  mov eax, 0
  movq xmm2, rax
  ucomiss xmm0, xmm2
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  jne .L_mw_cinema_encode_srgb_f32_base_bb13
  vmovsd xmm0, xmm0, xmm1
  jmp .L_mw_cinema_encode_srgb_f32_base_bb17
.L_mw_cinema_encode_srgb_f32_base_bb13:
  mov eax, 1065353216
  movq xmm1, rax
  ucomiss xmm1, xmm0
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov r8, rax
  test r8, r8
  je .L_mw_cinema_encode_srgb_f32_base_bb15
.L_mw_cinema_encode_srgb_f32_base_bb17:
  jmp .L_mw_cinema_encode_srgb_f32_base_bb18
.L_mw_cinema_encode_srgb_f32_base_bb15:
  mov eax, 1065353216
  movq xmm0, rax
  jmp .L_mw_cinema_encode_srgb_f32_base_bb17
.L_mw_cinema_encode_srgb_f32_base_bb8:
  mov eax, 1065353216
  movq xmm0, rax
  jmp .L_mw_cinema_encode_srgb_f32_base_bb10
.L_mw_cinema_encode_srgb_f32_base_bb5:
  ret
.size mw_cinema_encode_srgb_f32_base, .-mw_cinema_encode_srgb_f32_base

.globl mw_cinema_grade_vig_srgb_f32_base
.type mw_cinema_grade_vig_srgb_f32_base, @function
mw_cinema_grade_vig_srgb_f32_base:
  push rbx
  mov rbx, rsi
  cmp rcx, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_base_bb2
  mov rbx, rcx
.L_mw_cinema_grade_vig_srgb_f32_base_bb2:
  cmp r9, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_base_bb4
  mov rbx, r9
.L_mw_cinema_grade_vig_srgb_f32_base_bb4:
  mov rax, qword ptr [rsp + 24]
  cmp rax, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_base_bb6
  mov rbx, qword ptr [rsp + 24]
.L_mw_cinema_grade_vig_srgb_f32_base_bb6:
  test rbx, rbx
  je .L_mw_cinema_grade_vig_srgb_f32_base_bb11
  cmp rbx, rsi
  ja .L_mw_cinema_grade_vig_srgb_f32_base_bb11
  cmp rbx, rcx
  ja .L_mw_cinema_grade_vig_srgb_f32_base_bb11
  cmp rbx, r9
  ja .L_mw_cinema_grade_vig_srgb_f32_base_bb11
  mov r10, qword ptr [rsp + 24]
  cmp rbx, r10
  ja .L_mw_cinema_grade_vig_srgb_f32_base_bb11
  xor r9d, r9d
.L_mw_cinema_grade_vig_srgb_f32_base_bb13:
  cmp r9, rbx
  jae .L_mw_cinema_grade_vig_srgb_f32_base_bb15
  vmovss xmm0, dword ptr [rdx + r9*4]
  vmovss xmm1, dword ptr [r8 + r9*4]
  vaddss xmm0, xmm0, xmm1
  mov r10, qword ptr [rsp + 16]
  vmovss xmm1, dword ptr [r10 + r9*4]
  vmulss xmm0, xmm0, xmm1
  mov eax, 0
  movq xmm1, rax
  mov eax, 0
  movq xmm2, rax
  ucomiss xmm0, xmm2
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  jne .L_mw_cinema_grade_vig_srgb_f32_base_bb16
  vmovsd xmm0, xmm0, xmm1
  jmp .L_mw_cinema_grade_vig_srgb_f32_base_bb20
.L_mw_cinema_grade_vig_srgb_f32_base_bb16:
  mov eax, 1065353216
  movq xmm1, rax
  ucomiss xmm1, xmm0
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  je .L_mw_cinema_grade_vig_srgb_f32_base_bb18
.L_mw_cinema_grade_vig_srgb_f32_base_bb20:
  mov eax, 0
  movq xmm1, rax
  mov eax, 994913820
  movq xmm2, rax
  ucomiss xmm2, xmm0
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  je .L_mw_cinema_grade_vig_srgb_f32_base_bb22
  mov eax, 1095678034
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
.L_mw_cinema_grade_vig_srgb_f32_base_bb28:
  vmovss dword ptr [rdi + r9*4], xmm0
  add r9, 1
  jmp .L_mw_cinema_grade_vig_srgb_f32_base_bb13
.L_mw_cinema_grade_vig_srgb_f32_base_bb22:
  sqrtss xmm14, xmm0
  vmovsd xmm0, xmm0, xmm14
  sqrtss xmm14, xmm0
  vmovsd xmm0, xmm0, xmm14
  mov rax, 3180552916
  movq xmm2, rax
  vmulss xmm2, xmm2, xmm0
  mov eax, 1052815094
  movq xmm3, rax
  vaddss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1063094831
  movq xmm3, rax
  vsubss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1066840820
  movq xmm3, rax
  vaddss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1066512589
  movq xmm3, rax
  vsubss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1069177321
  movq xmm3, rax
  vaddss xmm2, xmm2, xmm3
  vmulss xmm2, xmm2, xmm0
  mov eax, 1040125254
  movq xmm3, rax
  vaddss xmm2, xmm2, xmm3
  vmulss xmm0, xmm2, xmm0
  mov eax, 1030728643
  movq xmm2, rax
  vsubss xmm0, xmm0, xmm2
  mov eax, 0
  movq xmm2, rax
  ucomiss xmm0, xmm2
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  jne .L_mw_cinema_grade_vig_srgb_f32_base_bb23
  vmovsd xmm0, xmm0, xmm1
  jmp .L_mw_cinema_grade_vig_srgb_f32_base_bb27
.L_mw_cinema_grade_vig_srgb_f32_base_bb23:
  mov eax, 1065353216
  movq xmm1, rax
  ucomiss xmm1, xmm0
  mov eax, 0
  mov r10d, 1
  cmova eax, r10d
  mov rcx, rax
  test rcx, rcx
  je .L_mw_cinema_grade_vig_srgb_f32_base_bb25
.L_mw_cinema_grade_vig_srgb_f32_base_bb27:
  jmp .L_mw_cinema_grade_vig_srgb_f32_base_bb28
.L_mw_cinema_grade_vig_srgb_f32_base_bb25:
  mov eax, 1065353216
  movq xmm0, rax
  jmp .L_mw_cinema_grade_vig_srgb_f32_base_bb27
.L_mw_cinema_grade_vig_srgb_f32_base_bb18:
  mov eax, 1065353216
  movq xmm0, rax
  jmp .L_mw_cinema_grade_vig_srgb_f32_base_bb20
.L_mw_cinema_grade_vig_srgb_f32_base_bb15:
  pop rbx
  ret
.L_mw_cinema_grade_vig_srgb_f32_base_bb11:
  pop rbx
  ret
.size mw_cinema_grade_vig_srgb_f32_base, .-mw_cinema_grade_vig_srgb_f32_base

.globl mw_cinema_grain_dither_row_f32_base
.type mw_cinema_grain_dither_row_f32_base, @function
mw_cinema_grain_dither_row_f32_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  push rbp
  sub rsp, 16
  mov r8d, r8d
  mov r9d, r9d
  mov r12d, dword ptr [rsp + 72]
  mov r13d, dword ptr [rsp + 80]
  mov ebp, dword ptr [rsp + 88]
  mov eax, dword ptr [rsp + 96]
  mov qword ptr [rsp], rax
  mov r15, rsi
  cmp rcx, r15
  jae .L_mw_cinema_grain_dither_row_f32_base_bb2
  mov r15, rcx
.L_mw_cinema_grain_dither_row_f32_base_bb2:
  xor esi, esi
  cmp rsi, r15
  jae .L_mw_cinema_grain_dither_row_f32_base_bb5
.L_mw_cinema_grain_dither_row_f32_base_bb4:
  mov ecx, esi
  mov rbx, rcx
  add ebx, r8d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  mov eax, 2146121005
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 15
  xor ebx, r14d
  mov rax, 2221713035
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  shr ebx, 8
  mov rax, rbx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm0, xmm0, xmm14
  mov eax, 864026624
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  mov rbx, rcx
  add ebx, r9d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  mov eax, 2146121005
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 15
  xor ebx, r14d
  mov rax, 2221713035
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  shr ebx, 8
  mov rax, rbx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm1, xmm1, xmm14
  mov eax, 864026624
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  mov rbx, rcx
  add ebx, r12d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  mov eax, 2146121005
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 15
  xor ebx, r14d
  mov rax, 2221713035
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  shr ebx, 8
  mov rax, rbx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm2, xmm2, xmm14
  mov eax, 864026624
  movq xmm3, rax
  vmulss xmm2, xmm2, xmm3
  mov eax, 1
  mov ebx, eax
  add ebx, ecx
  add ebx, r12d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  mov eax, 2146121005
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 15
  xor ebx, r14d
  mov rax, 2221713035
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  shr ebx, 8
  mov rax, rbx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm3, xmm3, xmm14
  mov eax, 864026624
  movq xmm4, rax
  vmulss xmm3, xmm3, xmm4
  mov rbx, rcx
  add ebx, r13d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  mov eax, 2146121005
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 15
  xor ebx, r14d
  mov rax, 2221713035
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  shr ebx, 8
  mov rax, rbx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm4, xmm4, xmm14
  mov eax, 864026624
  movq xmm5, rax
  vmulss xmm4, xmm4, xmm5
  mov eax, 1
  mov ebx, eax
  add ebx, ecx
  add ebx, r13d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  mov eax, 2146121005
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 15
  xor ebx, r14d
  mov rax, 2221713035
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  shr ebx, 8
  mov rax, rbx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm5, xmm5, xmm14
  mov eax, 864026624
  movq xmm6, rax
  vmulss xmm5, xmm5, xmm6
  vaddss xmm0, xmm0, xmm1
  mov eax, 1065353216
  movq xmm1, rax
  vsubss xmm0, xmm0, xmm1
  vaddss xmm1, xmm2, xmm3
  vaddss xmm2, xmm4, xmm5
  vaddss xmm1, xmm1, xmm2
  mov eax, 1061158912
  movq xmm2, rax
  vmulss xmm0, xmm0, xmm2
  mov eax, 1056964608
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  mov eax, 1065353216
  movq xmm2, rax
  vsubss xmm1, xmm1, xmm2
  mov eax, 1065772646
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vaddss xmm0, xmm0, xmm1
  vmovss dword ptr [rdi + rsi*4], xmm0
  mov rbx, rcx
  add ebx, ebp
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  mov eax, 2146121005
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 15
  xor ebx, r14d
  mov rax, 2221713035
  mov r14d, eax
  imul ebx, r14d
  mov r14, rbx
  shr r14d, 16
  xor ebx, r14d
  shr ebx, 8
  mov rax, rbx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm0, xmm0, xmm14
  mov eax, 864026624
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  mov r10, qword ptr [rsp]
  add ecx, r10d
  mov rbx, rcx
  shr ebx, 16
  xor ecx, ebx
  mov eax, 2146121005
  mov ebx, eax
  imul ecx, ebx
  mov rbx, rcx
  shr ebx, 15
  xor ecx, ebx
  mov rax, 2221713035
  mov ebx, eax
  imul ecx, ebx
  mov rbx, rcx
  shr ebx, 16
  xor ecx, ebx
  shr ecx, 8
  mov rax, rcx
  mov eax, eax
  cvtsi2ss xmm14, rax
  vmovsd xmm1, xmm1, xmm14
  mov eax, 864026624
  movq xmm2, rax
  vmulss xmm1, xmm1, xmm2
  vsubss xmm0, xmm0, xmm1
  mov eax, 998277249
  movq xmm1, rax
  vmulss xmm0, xmm0, xmm1
  vmovss dword ptr [rdx + rsi*4], xmm0
  add rsi, 1
  cmp rsi, r15
  jb .L_mw_cinema_grain_dither_row_f32_base_bb4
.L_mw_cinema_grain_dither_row_f32_base_bb5:
  add rsp, 16
  pop rbp
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_cinema_grain_dither_row_f32_base, .-mw_cinema_grain_dither_row_f32_base

.globl mw_cinema_load_bgra_srgb_f32_base
.type mw_cinema_load_bgra_srgb_f32_base, @function
mw_cinema_load_bgra_srgb_f32_base:
  push rbx
  push r12
  push r13
  push r14
  push r15
  cmp r9, 256
  jb .L_mw_cinema_load_bgra_srgb_f32_base_bb2
  cmp rsi, 4
  jb .L_mw_cinema_load_bgra_srgb_f32_base_bb2
  mov r14, rcx
  mov r9, rsi
  shr r9, 2
  cmp r9, r14
  jae .L_mw_cinema_load_bgra_srgb_f32_base_bb5
  mov r14, r9
.L_mw_cinema_load_bgra_srgb_f32_base_bb5:
  test r14, r14
  je .L_mw_cinema_load_bgra_srgb_f32_base_bb7
  cmp r14, rcx
  ja .L_mw_cinema_load_bgra_srgb_f32_base_bb7
  mov r15, rsi
  sub r15, 4
  xor ecx, ecx
  xor r9d, r9d
.L_mw_cinema_load_bgra_srgb_f32_base_bb9:
  cmp rcx, r14
  jae .L_mw_cinema_load_bgra_srgb_f32_base_bb11
  cmp r9, r15
  ja .L_mw_cinema_load_bgra_srgb_f32_base_bb11
  mov esi, dword ptr [rdx + rcx*4]
  mov rbx, rsi
  and ebx, 255
  mov r12, rsi
  shr r12d, 8
  and r12d, 255
  mov r13, rsi
  shr r13d, 16
  and r13d, 255
  shr esi, 24
  and esi, 255
  vmovss xmm0, dword ptr [r8 + r13*4]
  vmovss dword ptr [rdi + r9*4], xmm0
  vmovss xmm0, dword ptr [r8 + r12*4]
  vmovss dword ptr [rdi + r9*4 + 4], xmm0
  vmovss xmm0, dword ptr [r8 + rbx*4]
  vmovss dword ptr [rdi + r9*4 + 8], xmm0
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
  jmp .L_mw_cinema_load_bgra_srgb_f32_base_bb9
.L_mw_cinema_load_bgra_srgb_f32_base_bb11:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_cinema_load_bgra_srgb_f32_base_bb7:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.L_mw_cinema_load_bgra_srgb_f32_base_bb2:
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  ret
.size mw_cinema_load_bgra_srgb_f32_base, .-mw_cinema_load_bgra_srgb_f32_base

.section .note.GNU-stack,"",@progbits
