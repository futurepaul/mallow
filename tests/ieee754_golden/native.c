// Keep NaN priority and signed-zero tie breaking observable. No C floating casts
// on out-of-range inputs. Inputs and outputs travel as unsigned integer words.
#include <stdint.h>
#include <stdio.h>
#include <fenv.h>
#pragma STDC FENV_ACCESS ON

typedef union { uint32_t u; float f; } F32;
typedef union { uint64_t u; double f; } F64;
#define OUT(v) printf("%llx ", (unsigned long long)(v))
#define FP(op) do { op; OUT(r.u); } while (0)

#ifdef __aarch64__
#define UN(op) __asm__ volatile(op " %" S "0, %" S "1" : "=w"(r.f) : "w"(x.f))
#define BIN(op) __asm__ volatile("f" op " %" S "0, %" S "1, %" S "2" : "=w"(r.f) : "w"(x.f), "w"(y.f))
#define FMA() __asm__ volatile("fmadd %" S "0, %" S "1, %" S "2, %" S "3" : "=w"(r.f) : "w"(x.f), "w"(y.f), "w"(z.f))
#define FROM(op,reg,val) FP(__asm__ volatile(op " %" S "0, %" reg "1" : "=w"(r.f) : "r"(val)))
#define TO(op,reg,T) do { T v; __asm__ volatile(op " %" reg "0, %" S "1" : "=r"(v) : "w"(x.f)); OUT(v); } while (0)
#define EXTRA() do { \
  FP(BIN("minnm")); FP(BIN("maxnm")); \
  __asm__ volatile("msr fpcr, %0" :: "r"((uint64_t)1<<25)); \
  FP(BIN("add")); FP(BIN("sub")); FP(BIN("mul")); FP(BIN("div")); FP(ROOT()); FP(FMA()); \
  FP(BIN("min")); FP(BIN("max")); \
  __asm__ volatile("msr fpcr, xzr"); \
} while (0)
#define ROOT() UN("fsqrt")
#define W "w"
#define X "x"
#else
#define BIN(op) __asm__ volatile("v" op S " %2, %1, %0" : "=x"(r.f) : "x"(x.f), "x"(y.f))
#define ROOT() __asm__ volatile("vsqrt" S " %1, %1, %0" : "=x"(r.f) : "x"(x.f))
#define FMA() do { r=z; __asm__ volatile("vfmadd231" S " %2, %1, %0" : "+x"(r.f) : "x"(x.f), "x"(y.f)); } while (0)
#define FROM(op,reg,val) FP(__asm__ volatile("v" op "2" S " %1, %0, %0" : "=x"(r.f) : "r"(val)))
#define TO(op,reg,T) do { T v; __asm__ volatile("vcvtt" S "2" op " %1, %0" : "=r"(v) : "x"(x.f)); OUT(v); } while (0)
#define EXTRA()
#endif
#ifdef __aarch64__
#define SIGNED_FROM "scvtf"
#define UNSIGNED_FROM "ucvtf"
#define SIGNED_TO "fcvtzs"
#define TO_U32(N) TO("fcvtzu",W,uint32_t)
#define TO_U64(N) TO("fcvtzu",X,uint64_t)
#else
#define SIGNED_FROM "cvtsi"
#define UNSIGNED_FROM "cvtusi"
#define SIGNED_TO "si"
// Run the baseline SSE2 sequences emitted for scalar.mlw, including on AVX-512 hosts.
#include "kernel.h"
#define TO_U32(N) OUT(u32_f##N(x.f))
#define TO_U64(N) OUT(u64_f##N(x.f))
#endif

#define RUN(T,F,U,G,N) do { \
  T x={.u=a}, y={.u=b}, z={.u=c}, r; \
  r.f=-x.f; OUT(r.u); r.f=__builtin_fabs##F(x.f); OUT(r.u); \
  FP(BIN("add")); FP(BIN("sub")); FP(BIN("mul")); FP(BIN("div")); FP(ROOT()); FP(FMA()); \
  FP(BIN("min")); FP(BIN("max")); \
  OUT(x.f==y.f); OUT(x.f<y.f); OUT(x.f<=y.f); OUT(__builtin_isunordered(x.f,y.f)); \
  U other={.f=(G)x.f}; OUT(other.u); \
  FROM(SIGNED_FROM,W,(uint32_t)a); FROM(UNSIGNED_FROM,W,(uint32_t)a); \
  FROM(SIGNED_FROM,X,(uint64_t)a); FROM(UNSIGNED_FROM,X,(uint64_t)a); \
  TO(SIGNED_TO,W,uint32_t); TO_U32(N); \
  TO(SIGNED_TO,X,uint64_t); TO_U64(N); \
  EXTRA(); \
  for (int j=0;j<3;j++) { \
    fesetround(modes[j]); FP(BIN("add")); FP(BIN("sub")); FP(BIN("mul")); FP(BIN("div")); FP(ROOT()); FP(FMA()); \
  } \
  fesetround(FE_TONEAREST); feclearexcept(FE_ALL_EXCEPT); \
  BIN("mul"); OUT(!!fetestexcept(FE_UNDERFLOW)); puts(""); \
} while (0)

int main(void) {
  unsigned w;
  unsigned long long a,b,c;
  int modes[]={FE_TOWARDZERO,FE_DOWNWARD,FE_UPWARD};
#ifdef __aarch64__
  __asm__ volatile("msr fpcr, xzr");
#endif
  while (scanf("%u %llu %llu %llu",&w,&a,&b,&c)==4) {
    if (w==32) {
#ifdef __aarch64__
#define S "s"
#else
#define S "ss"
#endif
      RUN(F32,f,F64,double,32);
#undef S
    } else {
#ifdef __aarch64__
#define S "d"
#else
#define S "sd"
#endif
      RUN(F64,,F32,float,64);
    }
  }
  return ferror(stdin) || ferror(stdout);
}
