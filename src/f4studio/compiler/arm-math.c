// arm-math.c - the functions for double and for 64-bit numbers that the chip of the F4 has no instructions for.
// Made by make_arm_math.js from compiler-rt, a part of LLVM 23.1.5 (https://llvm.org).
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception. The licence is in licences/LLVM-LICENSE.TXT.

// ---- fp_mode, adddf3, subdf3, muldf3, divdf3, comparedf2, floatsidf, floatunsidf, fixdfdi, fixunsdfdi, extendsfdf2, fixdfsi, fixunsdfsi ----

typedef enum {
  CRT_FE_TONEAREST,
  CRT_FE_DOWNWARD,
  CRT_FE_UPWARD,
  CRT_FE_TOWARDZERO
} CRT_FE_ROUND_MODE_1;
CRT_FE_ROUND_MODE_1 __fe_getround(void);
int __fe_raise_inexact(void);
CRT_FE_ROUND_MODE_1 __fe_getround(void) { return CRT_FE_TONEAREST; }
int __fe_raise_inexact(void) {
  return 0;
}
typedef long long int int64_t_1;
typedef long long unsigned int uint64_t_1;
typedef int64_t_1 int_least64_t_1;
typedef uint64_t_1 uint_least64_t_1;
typedef int64_t_1 int_fast64_t_1;
typedef uint64_t_1 uint_fast64_t_1;
typedef int int32_t_1;
typedef unsigned int uint32_t_1;
typedef int32_t_1 int_least32_t_1;
typedef uint32_t_1 uint_least32_t_1;
typedef int32_t_1 int_fast32_t_1;
typedef uint32_t_1 uint_fast32_t_1;
typedef short int16_t_1;
typedef unsigned short uint16_t_1;
typedef int16_t_1 int_least16_t_1;
typedef uint16_t_1 uint_least16_t_1;
typedef int16_t_1 int_fast16_t_1;
typedef uint16_t_1 uint_fast16_t_1;
typedef signed char int8_t_1;
typedef unsigned char uint8_t_1;
typedef int8_t_1 int_least8_t_1;
typedef uint8_t_1 uint_least8_t_1;
typedef int8_t_1 int_fast8_t_1;
typedef uint8_t_1 uint_fast8_t_1;
typedef int intptr_t_1;
typedef unsigned int uintptr_t_1;
typedef long long int intmax_t_1;
typedef long long unsigned int uintmax_t_1;
typedef int32_t_1 si_int_1;
typedef uint32_t_1 su_int_1;
typedef int64_t_1 di_int_1;
typedef uint64_t_1 du_int_1;
typedef union {
  di_int_1 all;
  struct {
    su_int_1 low;
    si_int_1 high;
  } s;
} dwords_1;
typedef union {
  du_int_1 all;
  struct {
    su_int_1 low;
    su_int_1 high;
  } s;
} udwords_1;
typedef union {
  su_int_1 u;
  float f;
} float_bits_1;
typedef union {
  udwords_1 u;
  double f;
} double_bits_1;
typedef struct {
  udwords_1 low;
  udwords_1 high;
} uqwords_1;
typedef float _Complex Fcomplex_1;
typedef double _Complex Dcomplex_1;
typedef long double _Complex Lcomplex_1;
__attribute__((noreturn)) void __compilerrt_abort_impl(const char *file, int line,
                                      const char *function);

                int __paritysi2(si_int_1 a);
                int __paritydi2(di_int_1 a);
                di_int_1 __divdi3(di_int_1 a, di_int_1 b);
                si_int_1 __divsi3(si_int_1 a, si_int_1 b);
                su_int_1 __udivsi3(su_int_1 n, su_int_1 d);
                su_int_1 __udivmodsi4(su_int_1 a, su_int_1 b, su_int_1 *rem);
                du_int_1 __udivmoddi4(du_int_1 a, du_int_1 b, du_int_1 *rem);
typedef uint32_t_1 half_rep_t_1;
typedef uint64_t_1 rep_t_1;
typedef int64_t_1 srep_t_1;
typedef double fp_t_1;
static inline int rep_clz_1(rep_t_1 a) { return __builtin_clzll(a); }
static __inline void wideMultiply_1(rep_t_1 a, rep_t_1 b, rep_t_1 *hi, rep_t_1 *lo) {
  const uint64_t_1 plolo = (a & 0xffffffffU) * (b & 0xffffffffU);
  const uint64_t_1 plohi = (a & 0xffffffffU) * (b >> 32);
  const uint64_t_1 philo = (a >> 32) * (b & 0xffffffffU);
  const uint64_t_1 phihi = (a >> 32) * (b >> 32);
  const uint64_t_1 r0 = (plolo & 0xffffffffU);
  const uint64_t_1 r1 = (plolo >> 32) + (plohi & 0xffffffffU) + (philo & 0xffffffffU);
  *lo = r0 + (r1 << 32);
  *hi = (plohi >> 32) + (philo >> 32) + (r1 >> 32) + phihi;
}
                fp_t_1 __adddf3(fp_t_1 a, fp_t_1 b);
static __inline rep_t_1 toRep_1(fp_t_1 x) {
  const union {
    fp_t_1 f;
    rep_t_1 i;
  } rep = {.f = x};
  return rep.i;
}
static __inline fp_t_1 fromRep_1(rep_t_1 x) {
  const union {
    fp_t_1 f;
    rep_t_1 i;
  } rep = {.i = x};
  return rep.f;
}
static __inline int normalize_1(rep_t_1 *significand) {
  const int shift = rep_clz_1(*significand) - rep_clz_1((1ULL << 52));
  *significand <<= shift;
  return 1 - shift;
}
static __inline void wideLeftShift_1(rep_t_1 *hi, rep_t_1 *lo, unsigned int count) {
  *hi = *hi << count | *lo >> ((sizeof(rep_t_1) * 8) - count);
  *lo = *lo << count;
}
static __inline void wideRightShiftWithSticky_1(rep_t_1 *hi, rep_t_1 *lo,
                                              unsigned int count) {
  if (count < (sizeof(rep_t_1) * 8)) {
    const _Bool sticky = (*lo << ((sizeof(rep_t_1) * 8) - count)) != 0;
    *lo = *hi << ((sizeof(rep_t_1) * 8) - count) | *lo >> count | sticky;
    *hi = *hi >> count;
  } else if (count < 2 * (sizeof(rep_t_1) * 8)) {
    const _Bool sticky = *hi << (2 * (sizeof(rep_t_1) * 8) - count) | *lo;
    *lo = *hi >> (count - (sizeof(rep_t_1) * 8)) | sticky;
    *hi = 0;
  } else {
    const _Bool sticky = *hi | *lo;
    *lo = sticky;
    *hi = 0;
  }
}
static __inline fp_t_1 __compiler_rt_logbX_1(fp_t_1 x) {
  rep_t_1 rep = toRep_1(x);
  int exp = (rep & (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U))) >> 52;
  if (exp == ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1)) {
    if (((rep & (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1)))) == 0) || (x != x)) {
      return x;
    } else {
      return -x;
    }
  } else if (x == 0.0) {
    return fromRep_1((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))));
  }
  if (exp != 0) {
    return exp - (((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) >> 1);
  } else {
    rep &= ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
    const int shift = 1 - normalize_1(&rep);
    exp = (rep & (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U))) >> 52;
    return exp - (((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) >> 1) - shift;
  }
}
static __inline fp_t_1 __compiler_rt_scalbnX_1(fp_t_1 x, int y) {
  const rep_t_1 rep = toRep_1(x);
  int exp = (rep & (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U))) >> 52;
  if (x == 0.0 || exp == ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1))
    return x;
  rep_t_1 sig = rep & ((1ULL << 52) - 1U);
  if (exp == 0) {
    exp += normalize_1(&sig);
    sig &= ~(1ULL << 52);
  }
  if (__builtin_sadd_overflow(exp, y, &exp)) {
    exp = (y >= 0) ? 2147483647 : (-2147483647 -1);
  }
  const rep_t_1 sign = rep & (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1)));
  if (exp >= ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1)) {
    return fromRep_1(sign | ((rep_t_1)(((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) - 1) << 52)) * 2.0f;
  } else if (exp <= 0) {
    fp_t_1 tmp = fromRep_1(sign | (1ULL << 52) | sig);
    exp += (((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) >> 1) - 1;
    if (exp < 1)
      exp = 1;
    tmp *= fromRep_1((rep_t_1)exp << 52);
    return tmp;
  } else
    return fromRep_1(sign | ((rep_t_1)exp << 52) | sig);
}
static __inline fp_t_1 __compiler_rt_fmaxX_1(fp_t_1 x, fp_t_1 y) {
  return (__builtin_isnan((x)) || x < y) ? y : x;
}
static __inline fp_t_1 __compiler_rt_logb_1(fp_t_1 x) {
  return __compiler_rt_logbX_1(x);
}
static __inline fp_t_1 __compiler_rt_scalbn_1(fp_t_1 x, int y) {
  return __compiler_rt_scalbnX_1(x, y);
}
static __inline fp_t_1 __compiler_rt_fmax_1(fp_t_1 x, fp_t_1 y) {
  return __compiler_rt_fmaxX_1(x, y);
}
static __inline fp_t_1 __addXf3___1(fp_t_1 a, fp_t_1 b) {
  rep_t_1 aRep = toRep_1(a);
  rep_t_1 bRep = toRep_1(b);
  const rep_t_1 aAbs = aRep & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  const rep_t_1 bAbs = bRep & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  if (aAbs - 1ULL >= (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) - 1ULL ||
      bAbs - 1ULL >= (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) - 1ULL) {
    if (aAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
      return fromRep_1(toRep_1(a) | ((1ULL << 52) >> 1));
    if (bAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
      return fromRep_1(toRep_1(b) | ((1ULL << 52) >> 1));
    if (aAbs == (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U))) {
      if ((toRep_1(a) ^ toRep_1(b)) == (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))))
        return fromRep_1(((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | ((1ULL << 52) >> 1)));
      else
        return a;
    }
    if (bAbs == (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
      return b;
    if (!aAbs) {
      if (!bAbs)
        return fromRep_1(toRep_1(a) & toRep_1(b));
      else
        return b;
    }
    if (!bAbs)
      return a;
  }
  if (bAbs > aAbs) {
    const rep_t_1 temp = aRep;
    aRep = bRep;
    bRep = temp;
  }
  int aExponent = aRep >> 52 & ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1);
  int bExponent = bRep >> 52 & ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1);
  rep_t_1 aSignificand = aRep & ((1ULL << 52) - 1U);
  rep_t_1 bSignificand = bRep & ((1ULL << 52) - 1U);
  if (aExponent == 0)
    aExponent = normalize_1(&aSignificand);
  if (bExponent == 0)
    bExponent = normalize_1(&bSignificand);
  const rep_t_1 resultSign = aRep & (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1)));
  const _Bool subtraction = (aRep ^ bRep) & (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1)));
  aSignificand = (aSignificand | (1ULL << 52)) << 3;
  bSignificand = (bSignificand | (1ULL << 52)) << 3;
  const unsigned int align = (unsigned int)(aExponent - bExponent);
  if (align) {
    if (align < (sizeof(rep_t_1) * 8)) {
      const _Bool sticky = (bSignificand << ((sizeof(rep_t_1) * 8) - align)) != 0;
      bSignificand = bSignificand >> align | sticky;
    } else {
      bSignificand = 1;
    }
  }
  if (subtraction) {
    aSignificand -= bSignificand;
    if (aSignificand == 0)
      return fromRep_1(0);
    if (aSignificand < (1ULL << 52) << 3) {
      const int shift = rep_clz_1(aSignificand) - rep_clz_1((1ULL << 52) << 3);
      aSignificand <<= shift;
      aExponent -= shift;
    }
  } else {
    aSignificand += bSignificand;
    if (aSignificand & (1ULL << 52) << 4) {
      const _Bool sticky = aSignificand & 1;
      aSignificand = aSignificand >> 1 | sticky;
      aExponent += 1;
    }
  }
  if (aExponent >= ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1))
    return fromRep_1((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | resultSign);
  if (aExponent <= 0) {
    const int shift = 1 - aExponent;
    const _Bool sticky = (aSignificand << ((sizeof(rep_t_1) * 8) - shift)) != 0;
    aSignificand = aSignificand >> shift | sticky;
    aExponent = 0;
  }
  const int roundGuardSticky = aSignificand & 0x7;
  rep_t_1 result = aSignificand >> 3 & ((1ULL << 52) - 1U);
  result |= (rep_t_1)aExponent << 52;
  result |= resultSign;
  switch (__fe_getround()) {
  case CRT_FE_TONEAREST:
    if (roundGuardSticky > 0x4)
      result++;
    if (roundGuardSticky == 0x4)
      result += result & 1;
    break;
  case CRT_FE_DOWNWARD:
    if (resultSign && roundGuardSticky) result++;
    break;
  case CRT_FE_UPWARD:
    if (!resultSign && roundGuardSticky) result++;
    break;
  case CRT_FE_TOWARDZERO:
    break;
  }
  if (roundGuardSticky)
    __fe_raise_inexact();
  return fromRep_1(result);
}

                double __adddf3(double a, double b) { return __addXf3___1(a, b); }
__attribute__((__pcs__("aapcs"))) double __aeabi_dadd(double a, double b) { return __adddf3(a, b); }
 fp_t_1 __subdf3(fp_t_1 a, fp_t_1 b) {
  return __adddf3(a, fromRep_1(toRep_1(b) ^ (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1)))));
}
__attribute__((__pcs__("aapcs"))) fp_t_1 __aeabi_dsub(fp_t_1 a, fp_t_1 b) { return __subdf3(a, b); }
static __inline fp_t_1 __mulXf3___1(fp_t_1 a, fp_t_1 b) {
  const unsigned int aExponent = toRep_1(a) >> 52 & ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1);
  const unsigned int bExponent = toRep_1(b) >> 52 & ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1);
  const rep_t_1 productSign = (toRep_1(a) ^ toRep_1(b)) & (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1)));
  rep_t_1 aSignificand = toRep_1(a) & ((1ULL << 52) - 1U);
  rep_t_1 bSignificand = toRep_1(b) & ((1ULL << 52) - 1U);
  int scale = 0;
  if (aExponent - 1U >= ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) - 1U ||
      bExponent - 1U >= ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) - 1U) {
    const rep_t_1 aAbs = toRep_1(a) & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
    const rep_t_1 bAbs = toRep_1(b) & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
    if (aAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
      return fromRep_1(toRep_1(a) | ((1ULL << 52) >> 1));
    if (bAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
      return fromRep_1(toRep_1(b) | ((1ULL << 52) >> 1));
    if (aAbs == (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U))) {
      if (bAbs)
        return fromRep_1(aAbs | productSign);
      else
        return fromRep_1(((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | ((1ULL << 52) >> 1)));
    }
    if (bAbs == (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U))) {
      if (aAbs)
        return fromRep_1(bAbs | productSign);
      else
        return fromRep_1(((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | ((1ULL << 52) >> 1)));
    }
    if (!aAbs)
      return fromRep_1(productSign);
    if (!bAbs)
      return fromRep_1(productSign);
    if (aAbs < (1ULL << 52))
      scale += normalize_1(&aSignificand);
    if (bAbs < (1ULL << 52))
      scale += normalize_1(&bSignificand);
  }
  aSignificand |= (1ULL << 52);
  bSignificand |= (1ULL << 52);
  rep_t_1 productHi, productLo;
  wideMultiply_1(aSignificand, bSignificand << ((sizeof(rep_t_1) * 8) - 52 - 1), &productHi,
               &productLo);
  int productExponent = aExponent + bExponent - (((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) >> 1) + scale;
  if (productHi & (1ULL << 52))
    productExponent++;
  else
    wideLeftShift_1(&productHi, &productLo, 1);
  if (productExponent >= ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1))
    return fromRep_1((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | productSign);
  if (productExponent <= 0) {
    const unsigned int shift = 1ULL - (unsigned int)productExponent;
    if (shift >= (sizeof(rep_t_1) * 8))
      return fromRep_1(productSign);
    wideRightShiftWithSticky_1(&productHi, &productLo, shift);
  } else {
    productHi &= ((1ULL << 52) - 1U);
    productHi |= (rep_t_1)productExponent << 52;
  }
  productHi |= productSign;
  if (productLo > (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))))
    productHi++;
  if (productLo == (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))))
    productHi += productHi & 1;
  return fromRep_1(productHi);
}

                fp_t_1 __muldf3(fp_t_1 a, fp_t_1 b) { return __mulXf3___1(a, b); }
__attribute__((__pcs__("aapcs"))) fp_t_1 __aeabi_dmul(fp_t_1 a, fp_t_1 b) { return __muldf3(a, b); }
static __inline fp_t_1 __divXf3___1(fp_t_1 a, fp_t_1 b) {
  const unsigned int aExponent = toRep_1(a) >> 52 & ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1);
  const unsigned int bExponent = toRep_1(b) >> 52 & ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1);
  const rep_t_1 quotientSign = (toRep_1(a) ^ toRep_1(b)) & (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1)));
  rep_t_1 aSignificand = toRep_1(a) & ((1ULL << 52) - 1U);
  rep_t_1 bSignificand = toRep_1(b) & ((1ULL << 52) - 1U);
  int scale = 0;
  if (aExponent - 1U >= ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) - 1U ||
      bExponent - 1U >= ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) - 1U) {
    const rep_t_1 aAbs = toRep_1(a) & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
    const rep_t_1 bAbs = toRep_1(b) & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
    if (aAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
      return fromRep_1(toRep_1(a) | ((1ULL << 52) >> 1));
    if (bAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
      return fromRep_1(toRep_1(b) | ((1ULL << 52) >> 1));
    if (aAbs == (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U))) {
      if (bAbs == (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
        return fromRep_1(((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | ((1ULL << 52) >> 1)));
      else
        return fromRep_1(aAbs | quotientSign);
    }
    if (bAbs == (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
      return fromRep_1(quotientSign);
    if (!aAbs) {
      if (!bAbs)
        return fromRep_1(((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | ((1ULL << 52) >> 1)));
      else
        return fromRep_1(quotientSign);
    }
    if (!bAbs)
      return fromRep_1((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | quotientSign);
    if (aAbs < (1ULL << 52))
      scale += normalize_1(&aSignificand);
    if (bAbs < (1ULL << 52))
      scale -= normalize_1(&bSignificand);
  }
  aSignificand |= (1ULL << 52);
  bSignificand |= (1ULL << 52);
  int writtenExponent = (aExponent - bExponent + scale) + (((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) >> 1);
  const rep_t_1 b_UQ1 = bSignificand << ((sizeof(rep_t_1) * 8) - 52 - 1);
  const half_rep_t_1 b_UQ1_hw = bSignificand >> (52 + 1 - ((sizeof(rep_t_1) * 8) / 2));
  const half_rep_t_1 C_hw = 0x7504F333U << (((sizeof(rep_t_1) * 8) / 2) - 32);
  half_rep_t_1 x_UQ0_hw = C_hw - (b_UQ1_hw );
  { half_rep_t_1 corr_UQ1_hw = 0 - ((rep_t_1)x_UQ0_hw * b_UQ1_hw >> ((sizeof(rep_t_1) * 8) / 2)); x_UQ0_hw = (rep_t_1)x_UQ0_hw * corr_UQ1_hw >> (((sizeof(rep_t_1) * 8) / 2) - 1); } { half_rep_t_1 corr_UQ1_hw = 0 - ((rep_t_1)x_UQ0_hw * b_UQ1_hw >> ((sizeof(rep_t_1) * 8) / 2)); x_UQ0_hw = (rep_t_1)x_UQ0_hw * corr_UQ1_hw >> (((sizeof(rep_t_1) * 8) / 2) - 1); } { half_rep_t_1 corr_UQ1_hw = 0 - ((rep_t_1)x_UQ0_hw * b_UQ1_hw >> ((sizeof(rep_t_1) * 8) / 2)); x_UQ0_hw = (rep_t_1)x_UQ0_hw * corr_UQ1_hw >> (((sizeof(rep_t_1) * 8) / 2) - 1); }
  x_UQ0_hw -= 1U;
  rep_t_1 x_UQ0 = (rep_t_1)x_UQ0_hw << ((sizeof(rep_t_1) * 8) / 2);
  x_UQ0 -= 1U;
  rep_t_1 blo = b_UQ1 & (-1ULL >> ((sizeof(rep_t_1) * 8) / 2));
  rep_t_1 corr_UQ1 = 0U - ( (rep_t_1)x_UQ0_hw * b_UQ1_hw
                         + ((rep_t_1)x_UQ0_hw * blo >> ((sizeof(rep_t_1) * 8) / 2))
                         - 1ULL);
  rep_t_1 lo_corr = corr_UQ1 & (-1ULL >> ((sizeof(rep_t_1) * 8) / 2));
  rep_t_1 hi_corr = corr_UQ1 >> ((sizeof(rep_t_1) * 8) / 2);
  x_UQ0 = ((rep_t_1)x_UQ0_hw * hi_corr << 1)
          + ((rep_t_1)x_UQ0_hw * lo_corr >> (((sizeof(rep_t_1) * 8) / 2) - 1))
          - 2ULL;
  x_UQ0 -= 1U;
  x_UQ0 -= 2U;
  x_UQ0 -= 220ULL;
  rep_t_1 quotient_UQ1, dummy;
  wideMultiply_1(x_UQ0, aSignificand << 1, &quotient_UQ1, &dummy);
  rep_t_1 residualLo;
  if (quotient_UQ1 < ((1ULL << 52) << 1)) {
    if (quotient_UQ1 < (1ULL << 52)) {
      quotient_UQ1 <<= 1;
      writtenExponent -= 1;
    }
    residualLo = (aSignificand << (52 + 1)) - quotient_UQ1 * bSignificand;
    writtenExponent -= 1;
    aSignificand <<= 1;
  } else {
    quotient_UQ1 >>= 1;
    residualLo = (aSignificand << 52) - quotient_UQ1 * bSignificand;
  }
  if (writtenExponent >= ((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1))
    return fromRep_1((((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) | quotientSign);
  rep_t_1 absResult;
  if (writtenExponent > 0) {
    absResult = quotient_UQ1 & ((1ULL << 52) - 1U);
    absResult |= (rep_t_1)writtenExponent << 52;
    residualLo <<= 1;
  } else {
    if (52 + writtenExponent < 0)
      return fromRep_1(quotientSign);
    absResult = quotient_UQ1 >> (-writtenExponent + 1);
    residualLo = (aSignificand << (52 + writtenExponent)) - (absResult * bSignificand << 1);
  }
  residualLo += absResult & 1;
  absResult += residualLo > bSignificand;
  return fromRep_1(absResult | quotientSign);
}

                fp_t_1 __divdf3(fp_t_1 a, fp_t_1 b) { return __divXf3___1(a, b); }
__attribute__((__pcs__("aapcs"))) fp_t_1 __aeabi_ddiv(fp_t_1 a, fp_t_1 b) { return __divdf3(a, b); }
typedef long CMP_RESULT_1;
enum {
  LE_LESS_1 = -1,
  LE_EQUAL_1 = 0,
  LE_GREATER_1 = 1,
  LE_UNORDERED_1 = 1,
};
static inline CMP_RESULT_1 __leXf2___1(fp_t_1 a, fp_t_1 b) {
  const srep_t_1 aInt = toRep_1(a);
  const srep_t_1 bInt = toRep_1(b);
  const rep_t_1 aAbs = aInt & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  const rep_t_1 bAbs = bInt & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  if (aAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) || bAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
    return LE_UNORDERED_1;
  if ((aAbs | bAbs) == 0)
    return LE_EQUAL_1;
  if ((aInt & bInt) >= 0) {
    if (aInt < bInt)
      return LE_LESS_1;
    else if (aInt == bInt)
      return LE_EQUAL_1;
    else
      return LE_GREATER_1;
  } else {
    if (aInt > bInt)
      return LE_LESS_1;
    else if (aInt == bInt)
      return LE_EQUAL_1;
    else
      return LE_GREATER_1;
  }
}
enum {
  GE_LESS_1 = -1,
  GE_EQUAL_1 = 0,
  GE_GREATER_1 = 1,
  GE_UNORDERED_1 = -1
};
static inline CMP_RESULT_1 __geXf2___1(fp_t_1 a, fp_t_1 b) {
  const srep_t_1 aInt = toRep_1(a);
  const srep_t_1 bInt = toRep_1(b);
  const rep_t_1 aAbs = aInt & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  const rep_t_1 bAbs = bInt & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  if (aAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) || bAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)))
    return GE_UNORDERED_1;
  if ((aAbs | bAbs) == 0)
    return GE_EQUAL_1;
  if ((aInt & bInt) >= 0) {
    if (aInt < bInt)
      return GE_LESS_1;
    else if (aInt == bInt)
      return GE_EQUAL_1;
    else
      return GE_GREATER_1;
  } else {
    if (aInt > bInt)
      return GE_LESS_1;
    else if (aInt == bInt)
      return GE_EQUAL_1;
    else
      return GE_GREATER_1;
  }
}
static inline CMP_RESULT_1 __unordXf2___1(fp_t_1 a, fp_t_1 b) {
  const rep_t_1 aAbs = toRep_1(a) & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  const rep_t_1 bAbs = toRep_1(b) & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  return aAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U)) || bAbs > (((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U) ^ ((1ULL << 52) - 1U));
}

                CMP_RESULT_1 __ledf2(fp_t_1 a, fp_t_1 b) { return __leXf2___1(a, b); }
 __typeof(__ledf2) __cmpdf2 __attribute__((__alias__("__ledf2")));
 __typeof(__ledf2) __eqdf2 __attribute__((__alias__("__ledf2")));
 __typeof(__ledf2) __ltdf2 __attribute__((__alias__("__ledf2")));
 __typeof(__ledf2) __nedf2 __attribute__((__alias__("__ledf2")));
                CMP_RESULT_1 __gedf2(fp_t_1 a, fp_t_1 b) { return __geXf2___1(a, b); }
 __typeof(__gedf2) __gtdf2 __attribute__((__alias__("__gedf2")));
                CMP_RESULT_1 __unorddf2(fp_t_1 a, fp_t_1 b) {
  return __unordXf2___1(a, b);
}
__attribute__((__pcs__("aapcs"))) int __aeabi_dcmpun(fp_t_1 a, fp_t_1 b) { return __unorddf2(a, b); }
 fp_t_1 __floatsidf(si_int_1 a) {
  const int aWidth = sizeof a * 8;
  if (a == 0)
    return fromRep_1(0);
  rep_t_1 sign = 0;
  su_int_1 aAbs = (su_int_1)a;
  if (a < 0) {
    sign = (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1)));
    aAbs = -aAbs;
  }
  const int exponent = (aWidth - 1) - __builtin_clz(aAbs);
  rep_t_1 result;
  const int shift = 52 - exponent;
  result = (rep_t_1)aAbs << shift ^ (1ULL << 52);
  result += (rep_t_1)(exponent + (((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) >> 1)) << 52;
  return fromRep_1(result | sign);
}
__attribute__((__pcs__("aapcs"))) fp_t_1 __aeabi_i2d(si_int_1 a) { return __floatsidf(a); }
 fp_t_1 __floatunsidf(su_int_1 a) {
  const int aWidth = sizeof a * 8;
  if (a == 0)
    return fromRep_1(0);
  const int exponent = (aWidth - 1) - __builtin_clz(a);
  rep_t_1 result;
  const int shift = 52 - exponent;
  result = (rep_t_1)a << shift ^ (1ULL << 52);
  result += (rep_t_1)(exponent + (((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) >> 1)) << 52;
  return fromRep_1(result);
}
__attribute__((__pcs__("aapcs"))) fp_t_1 __aeabi_ui2d(su_int_1 a) { return __floatunsidf(a); }
 du_int_1 __fixunsdfdi(double a);
                di_int_1 __fixdfdi(double a) {
  if (a < 0.0) {
    return -__fixunsdfdi(-a);
  }
  return __fixunsdfdi(a);
}
__attribute__((__pcs__("aapcs"))) di_int_1 __aeabi_d2lz(fp_t_1 a) { return __fixdfdi(a); }
 du_int_1 __fixunsdfdi(double a) {
  if (a <= 0.0)
    return 0;
  su_int_1 high = a / 4294967296.f;
  su_int_1 low = a - (double)high * 4294967296.f;
  return ((du_int_1)high << 32) | low;
}
__attribute__((__pcs__("aapcs"))) du_int_1 __aeabi_d2ulz(fp_t_1 a) { return __fixunsdfdi(a); }
typedef float src_t_1;
typedef uint32_t_1 src_rep_t_1;
static const int srcBits_1 = sizeof(src_t_1) * 8;
static const int srcSigFracBits_1 = 23;
static const int srcExpBits_1 = 8;
typedef double dst_t_1;
typedef uint64_t_1 dst_rep_t_1;
static const int dstBits_1 = sizeof(dst_t_1) * 8;
static const int dstSigFracBits_1 = 52;
static const int dstExpBits_1 = 11;
static inline src_rep_t_1 extract_sign_from_src_1(src_rep_t_1 x) {
  const src_rep_t_1 srcSignMask = 1U << (srcBits_1 - 1);
  return (x & srcSignMask) >> (srcBits_1 - 1);
}
static inline src_rep_t_1 extract_exp_from_src_1(src_rep_t_1 x) {
  const int srcSigBits = srcBits_1 - 1 - srcExpBits_1;
  const src_rep_t_1 srcExpMask = ((1U << srcExpBits_1) - 1) << srcSigBits;
  return (x & srcExpMask) >> srcSigBits;
}
static inline src_rep_t_1 extract_sig_frac_from_src_1(src_rep_t_1 x) {
  const src_rep_t_1 srcSigFracMask = (1U << srcSigFracBits_1) - 1;
  return x & srcSigFracMask;
}
static inline int clz_in_sig_frac_1(src_rep_t_1 sigFrac) {
      const int skip = 1 + srcExpBits_1;
      return __builtin_clz(sigFrac) - skip;
}
static inline dst_rep_t_1 construct_dst_rep_1(dst_rep_t_1 sign, dst_rep_t_1 exp, dst_rep_t_1 sigFrac) {
  return (sign << (dstBits_1 - 1)) | (exp << (dstBits_1 - 1 - dstExpBits_1)) | sigFrac;
}
static inline src_rep_t_1 srcToRep_1(src_t_1 x) {
  const union {
    src_t_1 f;
    src_rep_t_1 i;
  } rep = {.f = x};
  return rep.i;
}
static inline dst_t_1 dstFromRep_1(dst_rep_t_1 x) {
  const union {
    dst_t_1 f;
    dst_rep_t_1 i;
  } rep = {.i = x};
  return rep.f;
}
static __inline dst_t_1 __extendXfYf2___1(src_t_1 a) {
  const int srcInfExp = (1 << srcExpBits_1) - 1;
  const int srcExpBias = srcInfExp >> 1;
  const int dstInfExp = (1 << dstExpBits_1) - 1;
  const int dstExpBias = dstInfExp >> 1;
  const src_rep_t_1 aRep = srcToRep_1(a);
  const src_rep_t_1 srcSign = extract_sign_from_src_1(aRep);
  const src_rep_t_1 srcExp = extract_exp_from_src_1(aRep);
  const src_rep_t_1 srcSigFrac = extract_sig_frac_from_src_1(aRep);
  dst_rep_t_1 dstSign = srcSign;
  dst_rep_t_1 dstExp;
  dst_rep_t_1 dstSigFrac;
  if (srcExp >= 1 && srcExp < (src_rep_t_1)srcInfExp) {
    dstExp = (dst_rep_t_1)srcExp + (dst_rep_t_1)(dstExpBias - srcExpBias);
    dstSigFrac = (dst_rep_t_1)srcSigFrac << (dstSigFracBits_1 - srcSigFracBits_1);
  }
  else if (srcExp == srcInfExp) {
    dstExp = dstInfExp;
    dstSigFrac = (dst_rep_t_1)srcSigFrac << (dstSigFracBits_1 - srcSigFracBits_1);
  }
  else if (srcSigFrac) {
    if (srcExpBits_1 == dstExpBits_1) {
      dstExp = 0;
      dstSigFrac = ((dst_rep_t_1)srcSigFrac) << (dstSigFracBits_1 - srcSigFracBits_1);
    } else {
      const int scale = clz_in_sig_frac_1(srcSigFrac) + 1;
      dstExp = dstExpBias - srcExpBias - scale + 1;
      dstSigFrac = (dst_rep_t_1)srcSigFrac
                   << (dstSigFracBits_1 - srcSigFracBits_1 + scale);
      const dst_rep_t_1 dstMinNormal = 1ULL << (dstBits_1 - 1 - dstExpBits_1);
      dstSigFrac ^= dstMinNormal;
    }
  }
  else {
    dstExp = 0;
    dstSigFrac = 0;
  }
  const dst_rep_t_1 result = construct_dst_rep_1(dstSign, dstExp, dstSigFrac);
  return dstFromRep_1(result);
}

                double __extendsfdf2(float a) { return __extendXfYf2___1(a); }
__attribute__((__pcs__("aapcs"))) double __aeabi_f2d(float a) { return __extendsfdf2(a); }
typedef si_int_1 fixint_fixdfsi_1;
typedef su_int_1 fixuint_fixdfsi_1;
static __inline fixint_fixdfsi_1 fixdfsi_signed_1(fp_t_1 a) {
  const fixint_fixdfsi_1 fixint_max = (fixint_fixdfsi_1)((~(fixuint_fixdfsi_1)0) / 2);
  const fixint_fixdfsi_1 fixint_min = -fixint_max - 1;
  const rep_t_1 aRep = toRep_1(a);
  const rep_t_1 aAbs = aRep & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  const fixint_fixdfsi_1 sign = aRep & (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) ? -1 : 1;
  const int exponent = (aAbs >> 52) - (((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) >> 1);
  const rep_t_1 significand = (aAbs & ((1ULL << 52) - 1U)) | (1ULL << 52);
  if (exponent < 0)
    return 0;
  if ((unsigned)exponent >= sizeof(fixint_fixdfsi_1) * 8)
    return sign == 1 ? fixint_max : fixint_min;
  if (exponent < 52)
    return (fixint_fixdfsi_1)(sign * (significand >> (52 - exponent)));
  else
    return (fixint_fixdfsi_1)(sign * ((fixuint_fixdfsi_1)significand << (exponent - 52)));
}

                si_int_1 __fixdfsi(fp_t_1 a) { return fixdfsi_signed_1(a); }
__attribute__((__pcs__("aapcs"))) si_int_1 __aeabi_d2iz(fp_t_1 a) { return __fixdfsi(a); }
typedef su_int_1 fixuint_fixunsdfsi_1;
static __inline fixuint_fixunsdfsi_1 fixunsdfsi_unsigned_1(fp_t_1 a) {
  const rep_t_1 aRep = toRep_1(a);
  const rep_t_1 aAbs = aRep & ((1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) - 1U);
  const int sign = aRep & (1ULL << (52 + ((sizeof(rep_t_1) * 8) - 52 - 1))) ? -1 : 1;
  const int exponent = (aAbs >> 52) - (((1 << ((sizeof(rep_t_1) * 8) - 52 - 1)) - 1) >> 1);
  const rep_t_1 significand = (aAbs & ((1ULL << 52) - 1U)) | (1ULL << 52);
  if (sign == -1 || exponent < 0)
    return 0;
  if ((unsigned)exponent >= sizeof(fixuint_fixunsdfsi_1) * 8)
    return ~(fixuint_fixunsdfsi_1)0;
  if (exponent < 52)
    return significand >> (52 - exponent);
  else
    return (fixuint_fixunsdfsi_1)significand << (exponent - 52);
}

                su_int_1 __fixunsdfsi(fp_t_1 a) { return fixunsdfsi_unsigned_1(a); }
__attribute__((__pcs__("aapcs"))) su_int_1 __aeabi_d2uiz(fp_t_1 a) { return __fixunsdfsi(a); }
__attribute__((__pcs__("aapcs"))) int __aeabi_dcmpeq(fp_t_1 a, fp_t_1 b) { return __eqdf2(a, b) == 0; }
__attribute__((__pcs__("aapcs"))) int __aeabi_dcmplt(fp_t_1 a, fp_t_1 b) { return __ltdf2(a, b) < 0; }
__attribute__((__pcs__("aapcs"))) int __aeabi_dcmple(fp_t_1 a, fp_t_1 b) { return __ledf2(a, b) <= 0; }
__attribute__((__pcs__("aapcs"))) int __aeabi_dcmpge(fp_t_1 a, fp_t_1 b) { return __gedf2(a, b) >= 0; }
__attribute__((__pcs__("aapcs"))) int __aeabi_dcmpgt(fp_t_1 a, fp_t_1 b) { return __gtdf2(a, b) > 0; }

// ---- floatdidf, floatundidf, truncdfsf2 ----

typedef long long int int64_t_2;
typedef long long unsigned int uint64_t_2;
typedef int64_t_2 int_least64_t_2;
typedef uint64_t_2 uint_least64_t_2;
typedef int64_t_2 int_fast64_t_2;
typedef uint64_t_2 uint_fast64_t_2;
typedef int int32_t_2;
typedef unsigned int uint32_t_2;
typedef int32_t_2 int_least32_t_2;
typedef uint32_t_2 uint_least32_t_2;
typedef int32_t_2 int_fast32_t_2;
typedef uint32_t_2 uint_fast32_t_2;
typedef short int16_t_2;
typedef unsigned short uint16_t_2;
typedef int16_t_2 int_least16_t_2;
typedef uint16_t_2 uint_least16_t_2;
typedef int16_t_2 int_fast16_t_2;
typedef uint16_t_2 uint_fast16_t_2;
typedef signed char int8_t_2;
typedef unsigned char uint8_t_2;
typedef int8_t_2 int_least8_t_2;
typedef uint8_t_2 uint_least8_t_2;
typedef int8_t_2 int_fast8_t_2;
typedef uint8_t_2 uint_fast8_t_2;
typedef int intptr_t_2;
typedef unsigned int uintptr_t_2;
typedef long long int intmax_t_2;
typedef long long unsigned int uintmax_t_2;
typedef int32_t_2 si_int_2;
typedef uint32_t_2 su_int_2;
typedef int64_t_2 di_int_2;
typedef uint64_t_2 du_int_2;
typedef union {
  di_int_2 all;
  struct {
    su_int_2 low;
    si_int_2 high;
  } s;
} dwords_2;
typedef union {
  du_int_2 all;
  struct {
    su_int_2 low;
    su_int_2 high;
  } s;
} udwords_2;
typedef union {
  su_int_2 u;
  float f;
} float_bits_2;
typedef union {
  udwords_2 u;
  double f;
} double_bits_2;
typedef struct {
  udwords_2 low;
  udwords_2 high;
} uqwords_2;
typedef float _Complex Fcomplex_2;
typedef double _Complex Dcomplex_2;
typedef long double _Complex Lcomplex_2;
__attribute__((noreturn)) void __compilerrt_abort_impl(const char *file, int line,
                                      const char *function);

                int __paritysi2(si_int_2 a);
                int __paritydi2(di_int_2 a);
                di_int_2 __divdi3(di_int_2 a, di_int_2 b);
                si_int_2 __divsi3(si_int_2 a, si_int_2 b);
                su_int_2 __udivsi3(su_int_2 n, su_int_2 d);
                su_int_2 __udivmodsi4(su_int_2 a, su_int_2 b, su_int_2 *rem);
                du_int_2 __udivmoddi4(du_int_2 a, du_int_2 b, du_int_2 *rem);
 double __floatdidf(di_int_2 a) {
  static const double twop52_2 = 4503599627370496.0;
  static const double twop32_2 = 4294967296.0;
  union {
    int64_t_2 x;
    double d;
  } low = {.d = twop52_2};
  const double high = (int32_t_2)(a >> 32) * twop32_2;
  low.x |= a & 0x00000000ffffffffLL;
  const double result = (high - twop52_2) + low.d;
  return result;
}
__attribute__((__pcs__("aapcs"))) double __aeabi_l2d(di_int_2 a) { return __floatdidf(a); }
 double __floatundidf(du_int_2 a) {
  static const double twop52_2 = 4503599627370496.0;
  static const double twop84_2 = 19342813113834066795298816.0;
  static const double twop84_plus_twop52_2 =
      19342813118337666422669312.0;
  union {
    uint64_t_2 x;
    double d;
  } high = {.d = twop84_2};
  union {
    uint64_t_2 x;
    double d;
  } low = {.d = twop52_2};
  high.x |= a >> 32;
  low.x |= a & 0x00000000ffffffffULL;
  const double result = (high.d - twop84_plus_twop52_2) + low.d;
  return result;
}
__attribute__((__pcs__("aapcs"))) double __aeabi_ul2d(du_int_2 a) { return __floatundidf(a); }
typedef double src_t_2;
typedef uint64_t_2 src_rep_t_2;
static const int srcBits_2 = sizeof(src_t_2) * 8;
static const int srcSigFracBits_2 = 52;
static const int srcExpBits_2 = 11;
typedef float dst_t_2;
typedef uint32_t_2 dst_rep_t_2;
static const int dstBits_2 = sizeof(dst_t_2) * 8;
static const int dstSigFracBits_2 = 23;
static const int dstExpBits_2 = 8;
static inline src_rep_t_2 extract_sign_from_src_2(src_rep_t_2 x) {
  const src_rep_t_2 srcSignMask = 1ULL << (srcBits_2 - 1);
  return (x & srcSignMask) >> (srcBits_2 - 1);
}
static inline src_rep_t_2 extract_exp_from_src_2(src_rep_t_2 x) {
  const int srcSigBits = srcBits_2 - 1 - srcExpBits_2;
  const src_rep_t_2 srcExpMask = ((1ULL << srcExpBits_2) - 1) << srcSigBits;
  return (x & srcExpMask) >> srcSigBits;
}
static inline src_rep_t_2 extract_sig_frac_from_src_2(src_rep_t_2 x) {
  const src_rep_t_2 srcSigFracMask = (1ULL << srcSigFracBits_2) - 1;
  return x & srcSigFracMask;
}
static inline dst_rep_t_2 construct_dst_rep_2(dst_rep_t_2 sign, dst_rep_t_2 exp, dst_rep_t_2 sigFrac) {
  dst_rep_t_2 result = (sign << (dstBits_2 - 1)) | (exp << (dstBits_2 - 1 - dstExpBits_2)) | sigFrac;
  if (dstBits_2 == 80 && exp) {
    result |= (1U << dstSigFracBits_2);
  }
  return result;
}
static inline src_rep_t_2 srcToRep_2(src_t_2 x) {
  const union {
    src_t_2 f;
    src_rep_t_2 i;
  } rep = {.f = x};
  return rep.i;
}
static inline dst_t_2 dstFromRep_2(dst_rep_t_2 x) {
  const union {
    dst_t_2 f;
    dst_rep_t_2 i;
  } rep = {.i = x};
  return rep.f;
}
static __inline dst_t_2 __truncXfYf2___2(src_t_2 a) {
  const int srcInfExp = (1 << srcExpBits_2) - 1;
  const int srcExpBias = srcInfExp >> 1;
  const src_rep_t_2 srcMinNormal = 1ULL << srcSigFracBits_2;
  const src_rep_t_2 roundMask =
      (1ULL << (srcSigFracBits_2 - dstSigFracBits_2)) - 1;
  const src_rep_t_2 halfway = 1ULL
                            << (srcSigFracBits_2 - dstSigFracBits_2 - 1);
  const src_rep_t_2 srcQNaN = 1ULL << (srcSigFracBits_2 - 1);
  const src_rep_t_2 srcNaNCode = srcQNaN - 1;
  const int dstInfExp = (1 << dstExpBits_2) - 1;
  const int dstExpBias = dstInfExp >> 1;
  const int overflowExponent = srcExpBias + dstInfExp - dstExpBias;
  const dst_rep_t_2 dstQNaN = 1U << (dstSigFracBits_2 - 1);
  const dst_rep_t_2 dstNaNCode = dstQNaN - 1;
  const src_rep_t_2 aRep = srcToRep_2(a);
  const src_rep_t_2 srcSign = extract_sign_from_src_2(aRep);
  const src_rep_t_2 srcExp = extract_exp_from_src_2(aRep);
  const src_rep_t_2 srcSigFrac = extract_sig_frac_from_src_2(aRep);
  dst_rep_t_2 dstSign = srcSign;
  dst_rep_t_2 dstExp;
  dst_rep_t_2 dstSigFrac;
  const int sigFracTailBits = srcSigFracBits_2 - dstSigFracBits_2;
  if (srcExpBits_2 == dstExpBits_2 &&
      ((aRep >> sigFracTailBits) << sigFracTailBits) == aRep) {
    dstExp = srcExp;
    dstSigFrac = (dst_rep_t_2)(srcSigFrac >> sigFracTailBits);
    return dstFromRep_2(construct_dst_rep_2(dstSign, dstExp, dstSigFrac));
  }
  const int dstExpCandidate = ((int)srcExp - srcExpBias) + dstExpBias;
  if (dstExpCandidate >= 1 && dstExpCandidate < dstInfExp) {
    dstExp = dstExpCandidate;
    dstSigFrac = (dst_rep_t_2)(srcSigFrac >> sigFracTailBits);
    const src_rep_t_2 roundBits = srcSigFrac & roundMask;
    if (roundBits > halfway)
      dstSigFrac++;
    else if (roundBits == halfway)
      dstSigFrac += dstSigFrac & 1;
    if (dstSigFrac >= (1U << dstSigFracBits_2)) {
      dstExp += 1;
      dstSigFrac ^= (1U << dstSigFracBits_2);
    }
  } else if (srcExp == srcInfExp && srcSigFrac) {
    dstExp = dstInfExp;
    dstSigFrac = dstQNaN;
    dstSigFrac |= ((srcSigFrac & srcNaNCode) >> sigFracTailBits) & dstNaNCode;
  } else if ((int)srcExp >= overflowExponent) {
    dstExp = dstInfExp;
    dstSigFrac = 0;
  } else {
    src_rep_t_2 significand = srcSigFrac;
    int shift = srcExpBias - dstExpBias - srcExp;
    if (srcExp) {
      significand |= srcMinNormal;
      shift += 1;
    }
    if (shift > srcSigFracBits_2) {
      dstExp = 0;
      dstSigFrac = 0;
    } else {
      dstExp = 0;
      const _Bool sticky = shift && ((significand << (srcBits_2 - shift)) != 0);
      src_rep_t_2 denormalizedSignificand = significand >> shift | sticky;
      dstSigFrac = denormalizedSignificand >> sigFracTailBits;
      const src_rep_t_2 roundBits = denormalizedSignificand & roundMask;
      if (roundBits > halfway)
        dstSigFrac++;
      else if (roundBits == halfway)
        dstSigFrac += dstSigFrac & 1;
      if (dstSigFrac >= (1U << dstSigFracBits_2)) {
        dstExp += 1;
        dstSigFrac ^= (1U << dstSigFracBits_2);
      }
    }
  }
  return dstFromRep_2(construct_dst_rep_2(dstSign, dstExp, dstSigFrac));
}

                float __truncdfsf2(double a) { return __truncXfYf2___2(a); }
__attribute__((__pcs__("aapcs"))) float __aeabi_d2f(double a) { return __truncdfsf2(a); }

// ---- fixsfdi, fixunssfdi ----

typedef long long int int64_t_3;
typedef long long unsigned int uint64_t_3;
typedef int64_t_3 int_least64_t_3;
typedef uint64_t_3 uint_least64_t_3;
typedef int64_t_3 int_fast64_t_3;
typedef uint64_t_3 uint_fast64_t_3;
typedef int int32_t_3;
typedef unsigned int uint32_t_3;
typedef int32_t_3 int_least32_t_3;
typedef uint32_t_3 uint_least32_t_3;
typedef int32_t_3 int_fast32_t_3;
typedef uint32_t_3 uint_fast32_t_3;
typedef short int16_t_3;
typedef unsigned short uint16_t_3;
typedef int16_t_3 int_least16_t_3;
typedef uint16_t_3 uint_least16_t_3;
typedef int16_t_3 int_fast16_t_3;
typedef uint16_t_3 uint_fast16_t_3;
typedef signed char int8_t_3;
typedef unsigned char uint8_t_3;
typedef int8_t_3 int_least8_t_3;
typedef uint8_t_3 uint_least8_t_3;
typedef int8_t_3 int_fast8_t_3;
typedef uint8_t_3 uint_fast8_t_3;
typedef int intptr_t_3;
typedef unsigned int uintptr_t_3;
typedef long long int intmax_t_3;
typedef long long unsigned int uintmax_t_3;
typedef int32_t_3 si_int_3;
typedef uint32_t_3 su_int_3;
typedef int64_t_3 di_int_3;
typedef uint64_t_3 du_int_3;
typedef union {
  di_int_3 all;
  struct {
    su_int_3 low;
    si_int_3 high;
  } s;
} dwords_3;
typedef union {
  du_int_3 all;
  struct {
    su_int_3 low;
    su_int_3 high;
  } s;
} udwords_3;
typedef union {
  su_int_3 u;
  float f;
} float_bits_3;
typedef union {
  udwords_3 u;
  double f;
} double_bits_3;
typedef struct {
  udwords_3 low;
  udwords_3 high;
} uqwords_3;
typedef float _Complex Fcomplex_3;
typedef double _Complex Dcomplex_3;
typedef long double _Complex Lcomplex_3;
__attribute__((noreturn)) void __compilerrt_abort_impl(const char *file, int line,
                                      const char *function);

                int __paritysi2(si_int_3 a);
                int __paritydi2(di_int_3 a);
                di_int_3 __divdi3(di_int_3 a, di_int_3 b);
                si_int_3 __divsi3(si_int_3 a, si_int_3 b);
                su_int_3 __udivsi3(su_int_3 n, su_int_3 d);
                su_int_3 __udivmodsi4(su_int_3 a, su_int_3 b, su_int_3 *rem);
                du_int_3 __udivmoddi4(du_int_3 a, du_int_3 b, du_int_3 *rem);
typedef uint16_t_3 half_rep_t_3;
typedef uint32_t_3 rep_t_3;
typedef uint64_t_3 twice_rep_t_3;
typedef int32_t_3 srep_t_3;
typedef float fp_t_3;
static __inline int rep_clz_3(rep_t_3 a) { return __builtin_clz(a); }
static __inline void wideMultiply_3(rep_t_3 a, rep_t_3 b, rep_t_3 *hi, rep_t_3 *lo) {
  const uint64_t_3 product = (uint64_t_3)a * b;
  *hi = (rep_t_3)(product >> 32);
  *lo = (rep_t_3)product;
}
                fp_t_3 __addsf3(fp_t_3 a, fp_t_3 b);
static __inline rep_t_3 toRep_3(fp_t_3 x) {
  const union {
    fp_t_3 f;
    rep_t_3 i;
  } rep = {.f = x};
  return rep.i;
}
static __inline fp_t_3 fromRep_3(rep_t_3 x) {
  const union {
    fp_t_3 f;
    rep_t_3 i;
  } rep = {.i = x};
  return rep.f;
}
static __inline int normalize_3(rep_t_3 *significand) {
  const int shift = rep_clz_3(*significand) - rep_clz_3((1U << 23));
  *significand <<= shift;
  return 1 - shift;
}
static __inline void wideLeftShift_3(rep_t_3 *hi, rep_t_3 *lo, unsigned int count) {
  *hi = *hi << count | *lo >> ((sizeof(rep_t_3) * 8) - count);
  *lo = *lo << count;
}
static __inline void wideRightShiftWithSticky_3(rep_t_3 *hi, rep_t_3 *lo,
                                              unsigned int count) {
  if (count < (sizeof(rep_t_3) * 8)) {
    const _Bool sticky = (*lo << ((sizeof(rep_t_3) * 8) - count)) != 0;
    *lo = *hi << ((sizeof(rep_t_3) * 8) - count) | *lo >> count | sticky;
    *hi = *hi >> count;
  } else if (count < 2 * (sizeof(rep_t_3) * 8)) {
    const _Bool sticky = *hi << (2 * (sizeof(rep_t_3) * 8) - count) | *lo;
    *lo = *hi >> (count - (sizeof(rep_t_3) * 8)) | sticky;
    *hi = 0;
  } else {
    const _Bool sticky = *hi | *lo;
    *lo = sticky;
    *hi = 0;
  }
}
static __inline fp_t_3 __compiler_rt_logbX_3(fp_t_3 x) {
  rep_t_3 rep = toRep_3(x);
  int exp = (rep & (((1U << (23 + ((sizeof(rep_t_3) * 8) - 23 - 1))) - 1U) ^ ((1U << 23) - 1U))) >> 23;
  if (exp == ((1 << ((sizeof(rep_t_3) * 8) - 23 - 1)) - 1)) {
    if (((rep & (1U << (23 + ((sizeof(rep_t_3) * 8) - 23 - 1)))) == 0) || (x != x)) {
      return x;
    } else {
      return -x;
    }
  } else if (x == 0.0) {
    return fromRep_3((((1U << (23 + ((sizeof(rep_t_3) * 8) - 23 - 1))) - 1U) ^ ((1U << 23) - 1U)) | (1U << (23 + ((sizeof(rep_t_3) * 8) - 23 - 1))));
  }
  if (exp != 0) {
    return exp - (((1 << ((sizeof(rep_t_3) * 8) - 23 - 1)) - 1) >> 1);
  } else {
    rep &= ((1U << (23 + ((sizeof(rep_t_3) * 8) - 23 - 1))) - 1U);
    const int shift = 1 - normalize_3(&rep);
    exp = (rep & (((1U << (23 + ((sizeof(rep_t_3) * 8) - 23 - 1))) - 1U) ^ ((1U << 23) - 1U))) >> 23;
    return exp - (((1 << ((sizeof(rep_t_3) * 8) - 23 - 1)) - 1) >> 1) - shift;
  }
}
static __inline fp_t_3 __compiler_rt_scalbnX_3(fp_t_3 x, int y) {
  const rep_t_3 rep = toRep_3(x);
  int exp = (rep & (((1U << (23 + ((sizeof(rep_t_3) * 8) - 23 - 1))) - 1U) ^ ((1U << 23) - 1U))) >> 23;
  if (x == 0.0 || exp == ((1 << ((sizeof(rep_t_3) * 8) - 23 - 1)) - 1))
    return x;
  rep_t_3 sig = rep & ((1U << 23) - 1U);
  if (exp == 0) {
    exp += normalize_3(&sig);
    sig &= ~(1U << 23);
  }
  if (__builtin_sadd_overflow(exp, y, &exp)) {
    exp = (y >= 0) ? 2147483647 : (-2147483647 -1);
  }
  const rep_t_3 sign = rep & (1U << (23 + ((sizeof(rep_t_3) * 8) - 23 - 1)));
  if (exp >= ((1 << ((sizeof(rep_t_3) * 8) - 23 - 1)) - 1)) {
    return fromRep_3(sign | ((rep_t_3)(((1 << ((sizeof(rep_t_3) * 8) - 23 - 1)) - 1) - 1) << 23)) * 2.0f;
  } else if (exp <= 0) {
    fp_t_3 tmp = fromRep_3(sign | (1U << 23) | sig);
    exp += (((1 << ((sizeof(rep_t_3) * 8) - 23 - 1)) - 1) >> 1) - 1;
    if (exp < 1)
      exp = 1;
    tmp *= fromRep_3((rep_t_3)exp << 23);
    return tmp;
  } else
    return fromRep_3(sign | ((rep_t_3)exp << 23) | sig);
}
static __inline fp_t_3 __compiler_rt_fmaxX_3(fp_t_3 x, fp_t_3 y) {
  return (__builtin_isnan((x)) || x < y) ? y : x;
}
static __inline fp_t_3 __compiler_rt_logbf_3(fp_t_3 x) {
  return __compiler_rt_logbX_3(x);
}
static __inline fp_t_3 __compiler_rt_scalbnf_3(fp_t_3 x, int y) {
  return __compiler_rt_scalbnX_3(x, y);
}
 du_int_3 __fixunssfdi(float a);
                di_int_3 __fixsfdi(float a) {
  if (a < 0.0f) {
    return -__fixunssfdi(-a);
  }
  return __fixunssfdi(a);
}
__attribute__((__pcs__("aapcs"))) di_int_3 __aeabi_f2lz(fp_t_3 a) { return __fixsfdi(a); }
 du_int_3 __fixunssfdi(float a) {
  if (a <= 0.0f)
    return 0;
  double da = a;
  su_int_3 high = da / 4294967296.f;
  su_int_3 low = da - (double)high * 4294967296.f;
  return ((du_int_3)high << 32) | low;
}
__attribute__((__pcs__("aapcs"))) du_int_3 __aeabi_f2ulz(fp_t_3 a) { return __fixunssfdi(a); }

// ---- floatdisf ----

typedef long long int int64_t_4;
typedef long long unsigned int uint64_t_4;
typedef int64_t_4 int_least64_t_4;
typedef uint64_t_4 uint_least64_t_4;
typedef int64_t_4 int_fast64_t_4;
typedef uint64_t_4 uint_fast64_t_4;
typedef int int32_t_4;
typedef unsigned int uint32_t_4;
typedef int32_t_4 int_least32_t_4;
typedef uint32_t_4 uint_least32_t_4;
typedef int32_t_4 int_fast32_t_4;
typedef uint32_t_4 uint_fast32_t_4;
typedef short int16_t_4;
typedef unsigned short uint16_t_4;
typedef int16_t_4 int_least16_t_4;
typedef uint16_t_4 uint_least16_t_4;
typedef int16_t_4 int_fast16_t_4;
typedef uint16_t_4 uint_fast16_t_4;
typedef signed char int8_t_4;
typedef unsigned char uint8_t_4;
typedef int8_t_4 int_least8_t_4;
typedef uint8_t_4 uint_least8_t_4;
typedef int8_t_4 int_fast8_t_4;
typedef uint8_t_4 uint_fast8_t_4;
typedef int intptr_t_4;
typedef unsigned int uintptr_t_4;
typedef long long int intmax_t_4;
typedef long long unsigned int uintmax_t_4;
typedef int32_t_4 si_int_4;
typedef uint32_t_4 su_int_4;
typedef int64_t_4 di_int_4;
typedef uint64_t_4 du_int_4;
typedef union {
  di_int_4 all;
  struct {
    su_int_4 low;
    si_int_4 high;
  } s;
} dwords_4;
typedef union {
  du_int_4 all;
  struct {
    su_int_4 low;
    su_int_4 high;
  } s;
} udwords_4;
typedef union {
  su_int_4 u;
  float f;
} float_bits_4;
typedef union {
  udwords_4 u;
  double f;
} double_bits_4;
typedef struct {
  udwords_4 low;
  udwords_4 high;
} uqwords_4;
typedef float _Complex Fcomplex_4;
typedef double _Complex Dcomplex_4;
typedef long double _Complex Lcomplex_4;
__attribute__((noreturn)) void __compilerrt_abort_impl(const char *file, int line,
                                      const char *function);

                int __paritysi2(si_int_4 a);
                int __paritydi2(di_int_4 a);
                di_int_4 __divdi3(di_int_4 a, di_int_4 b);
                si_int_4 __divsi3(si_int_4 a, si_int_4 b);
                su_int_4 __udivsi3(su_int_4 n, su_int_4 d);
                su_int_4 __udivmodsi4(su_int_4 a, su_int_4 b, su_int_4 *rem);
                du_int_4 __udivmoddi4(du_int_4 a, du_int_4 b, du_int_4 *rem);
typedef int64_t_4 src_t_4;
typedef uint64_t_4 usrc_t_4;
static __inline int clzSrcT_4(usrc_t_4 x) { return __builtin_clzll(x); }
typedef float dst_t_4;
typedef uint32_t_4 dst_rep_t_4;
enum {
  dstSigBits_4 = 23,
};
static __inline dst_t_4 dstFromRep_4(dst_rep_t_4 x) {
  const union {
    dst_t_4 f;
    dst_rep_t_4 i;
  } rep = {.i = x};
  return rep.f;
}

static __inline dst_t_4 __floatXiYf___4(src_t_4 a) {
  if (a == 0)
    return 0.0;
  enum {
    dstMantDig_4 = dstSigBits_4 + 1,
    srcBits_4 = sizeof(src_t_4) * 8,
    srcIsSigned_4 = ((src_t_4)-1) < 0,
  };
  const src_t_4 s = srcIsSigned_4 ? a >> (srcBits_4 - 1) : 0;
  a = (usrc_t_4)(a ^ s) - s;
  int sd = srcBits_4 - clzSrcT_4(a);
  int e = sd - 1;
  if (sd > dstMantDig_4) {
    if (sd == dstMantDig_4 + 1) {
      a <<= 1;
    } else if (sd == dstMantDig_4 + 2) {
    } else {
      a = ((usrc_t_4)a >> (sd - (dstMantDig_4 + 2))) |
          ((a & ((usrc_t_4)(-1) >> ((srcBits_4 + dstMantDig_4 + 2) - sd))) != 0);
    }
    a |= (a & 4) != 0;
    ++a;
    a >>= 2;
    if (a & ((usrc_t_4)1 << dstMantDig_4)) {
      a >>= 1;
      ++e;
    }
  } else {
    a <<= (dstMantDig_4 - sd);
  }
  const int dstBits = sizeof(dst_t_4) * 8;
  const dst_rep_t_4 dstSignMask = 1U << (dstBits - 1);
  const int dstExpBits = dstBits - dstSigBits_4 - 1;
  const int dstExpBias = (1 << (dstExpBits - 1)) - 1;
  const dst_rep_t_4 dstSignificandMask = (1U << dstSigBits_4) - 1;
  const dst_rep_t_4 result = ((dst_rep_t_4)s & dstSignMask) |
                           ((dst_rep_t_4)(e + dstExpBias) << dstSigBits_4) |
                           ((dst_rep_t_4)(a) & dstSignificandMask);
  return dstFromRep_4(result);
}

                float __floatdisf(di_int_4 a) { return __floatXiYf___4(a); }
__attribute__((__pcs__("aapcs"))) float __aeabi_l2f(di_int_4 a) { return __floatdisf(a); }

// ---- floatundisf, udivmoddi4, divmoddi4 ----

typedef long long int int64_t_5;
typedef long long unsigned int uint64_t_5;
typedef int64_t_5 int_least64_t_5;
typedef uint64_t_5 uint_least64_t_5;
typedef int64_t_5 int_fast64_t_5;
typedef uint64_t_5 uint_fast64_t_5;
typedef int int32_t_5;
typedef unsigned int uint32_t_5;
typedef int32_t_5 int_least32_t_5;
typedef uint32_t_5 uint_least32_t_5;
typedef int32_t_5 int_fast32_t_5;
typedef uint32_t_5 uint_fast32_t_5;
typedef short int16_t_5;
typedef unsigned short uint16_t_5;
typedef int16_t_5 int_least16_t_5;
typedef uint16_t_5 uint_least16_t_5;
typedef int16_t_5 int_fast16_t_5;
typedef uint16_t_5 uint_fast16_t_5;
typedef signed char int8_t_5;
typedef unsigned char uint8_t_5;
typedef int8_t_5 int_least8_t_5;
typedef uint8_t_5 uint_least8_t_5;
typedef int8_t_5 int_fast8_t_5;
typedef uint8_t_5 uint_fast8_t_5;
typedef int intptr_t_5;
typedef unsigned int uintptr_t_5;
typedef long long int intmax_t_5;
typedef long long unsigned int uintmax_t_5;
typedef int32_t_5 si_int_5;
typedef uint32_t_5 su_int_5;
typedef int64_t_5 di_int_5;
typedef uint64_t_5 du_int_5;
typedef union {
  di_int_5 all;
  struct {
    su_int_5 low;
    si_int_5 high;
  } s;
} dwords_5;
typedef union {
  du_int_5 all;
  struct {
    su_int_5 low;
    su_int_5 high;
  } s;
} udwords_5;
typedef union {
  su_int_5 u;
  float f;
} float_bits_5;
typedef union {
  udwords_5 u;
  double f;
} double_bits_5;
typedef struct {
  udwords_5 low;
  udwords_5 high;
} uqwords_5;
typedef float _Complex Fcomplex_5;
typedef double _Complex Dcomplex_5;
typedef long double _Complex Lcomplex_5;
__attribute__((noreturn)) void __compilerrt_abort_impl(const char *file, int line,
                                      const char *function);

                int __paritysi2(si_int_5 a);
                int __paritydi2(di_int_5 a);
                di_int_5 __divdi3(di_int_5 a, di_int_5 b);
                si_int_5 __divsi3(si_int_5 a, si_int_5 b);
                su_int_5 __udivsi3(su_int_5 n, su_int_5 d);
                su_int_5 __udivmodsi4(su_int_5 a, su_int_5 b, su_int_5 *rem);
                du_int_5 __udivmoddi4(du_int_5 a, du_int_5 b, du_int_5 *rem);
typedef uint64_t_5 src_t_5;
typedef uint64_t_5 usrc_t_5;
static __inline int clzSrcT_5(usrc_t_5 x) { return __builtin_clzll(x); }
typedef float dst_t_5;
typedef uint32_t_5 dst_rep_t_5;
enum {
  dstSigBits_5 = 23,
};
static __inline dst_t_5 dstFromRep_5(dst_rep_t_5 x) {
  const union {
    dst_t_5 f;
    dst_rep_t_5 i;
  } rep = {.i = x};
  return rep.f;
}

static __inline dst_t_5 __floatXiYf___5(src_t_5 a) {
  if (a == 0)
    return 0.0;
  enum {
    dstMantDig_5 = dstSigBits_5 + 1,
    srcBits_5 = sizeof(src_t_5) * 8,
    srcIsSigned_5 = ((src_t_5)-1) < 0,
  };
  const src_t_5 s = srcIsSigned_5 ? a >> (srcBits_5 - 1) : 0;
  a = (usrc_t_5)(a ^ s) - s;
  int sd = srcBits_5 - clzSrcT_5(a);
  int e = sd - 1;
  if (sd > dstMantDig_5) {
    if (sd == dstMantDig_5 + 1) {
      a <<= 1;
    } else if (sd == dstMantDig_5 + 2) {
    } else {
      a = ((usrc_t_5)a >> (sd - (dstMantDig_5 + 2))) |
          ((a & ((usrc_t_5)(-1) >> ((srcBits_5 + dstMantDig_5 + 2) - sd))) != 0);
    }
    a |= (a & 4) != 0;
    ++a;
    a >>= 2;
    if (a & ((usrc_t_5)1 << dstMantDig_5)) {
      a >>= 1;
      ++e;
    }
  } else {
    a <<= (dstMantDig_5 - sd);
  }
  const int dstBits = sizeof(dst_t_5) * 8;
  const dst_rep_t_5 dstSignMask = 1U << (dstBits - 1);
  const int dstExpBits = dstBits - dstSigBits_5 - 1;
  const int dstExpBias = (1 << (dstExpBits - 1)) - 1;
  const dst_rep_t_5 dstSignificandMask = (1U << dstSigBits_5) - 1;
  const dst_rep_t_5 result = ((dst_rep_t_5)s & dstSignMask) |
                           ((dst_rep_t_5)(e + dstExpBias) << dstSigBits_5) |
                           ((dst_rep_t_5)(a) & dstSignificandMask);
  return dstFromRep_5(result);
}

                float __floatundisf(du_int_5 a) { return __floatXiYf___5(a); }
__attribute__((__pcs__("aapcs"))) float __aeabi_ul2f(du_int_5 a) { return __floatundisf(a); }
 du_int_5 __udivmoddi4(du_int_5 a, du_int_5 b, du_int_5 *rem) {
  const unsigned n_uword_bits = sizeof(su_int_5) * 8;
  const unsigned n_udword_bits = sizeof(du_int_5) * 8;
  udwords_5 n;
  n.all = a;
  udwords_5 d;
  d.all = b;
  udwords_5 q;
  udwords_5 r;
  unsigned sr;
  if (n.s.high == 0) {
    if (d.s.high == 0) {
      if (rem)
        *rem = n.s.low % d.s.low;
      return n.s.low / d.s.low;
    }
    if (rem)
      *rem = n.s.low;
    return 0;
  }
  if (d.s.low == 0) {
    if (d.s.high == 0) {
      if (rem)
        *rem = n.s.high % d.s.low;
      return n.s.high / d.s.low;
    }
    if (n.s.low == 0) {
      if (rem) {
        r.s.high = n.s.high % d.s.high;
        r.s.low = 0;
        *rem = r.all;
      }
      return n.s.high / d.s.high;
    }
    if ((d.s.high & (d.s.high - 1)) == 0) {
      if (rem) {
        r.s.low = n.s.low;
        r.s.high = n.s.high & (d.s.high - 1);
        *rem = r.all;
      }
      return n.s.high >> __builtin_ctz(d.s.high);
    }
    sr = __builtin_clz(d.s.high) - __builtin_clz(n.s.high);
    if (sr > n_uword_bits - 2) {
      if (rem)
        *rem = n.all;
      return 0;
    }
    ++sr;
    q.s.low = 0;
    q.s.high = n.s.low << (n_uword_bits - sr);
    r.s.high = n.s.high >> sr;
    r.s.low = (n.s.high << (n_uword_bits - sr)) | (n.s.low >> sr);
  } else {
    if (d.s.high == 0) {
      if ((d.s.low & (d.s.low - 1)) == 0) {
        if (rem)
          *rem = n.s.low & (d.s.low - 1);
        if (d.s.low == 1)
          return n.all;
        sr = __builtin_ctz(d.s.low);
        q.s.high = n.s.high >> sr;
        q.s.low = (n.s.high << (n_uword_bits - sr)) | (n.s.low >> sr);
        return q.all;
      }
      sr = 1 + n_uword_bits + __builtin_clz(d.s.low) - __builtin_clz(n.s.high);
      if (sr == n_uword_bits) {
        q.s.low = 0;
        q.s.high = n.s.low;
        r.s.high = 0;
        r.s.low = n.s.high;
      } else if (sr < n_uword_bits) {
        q.s.low = 0;
        q.s.high = n.s.low << (n_uword_bits - sr);
        r.s.high = n.s.high >> sr;
        r.s.low = (n.s.high << (n_uword_bits - sr)) | (n.s.low >> sr);
      } else {
        q.s.low = n.s.low << (n_udword_bits - sr);
        q.s.high = (n.s.high << (n_udword_bits - sr)) |
                   (n.s.low >> (sr - n_uword_bits));
        r.s.high = 0;
        r.s.low = n.s.high >> (sr - n_uword_bits);
      }
    } else {
      sr = __builtin_clz(d.s.high) - __builtin_clz(n.s.high);
      if (sr > n_uword_bits - 1) {
        if (rem)
          *rem = n.all;
        return 0;
      }
      ++sr;
      q.s.low = 0;
      if (sr == n_uword_bits) {
        q.s.high = n.s.low;
        r.s.high = 0;
        r.s.low = n.s.high;
      } else {
        q.s.high = n.s.low << (n_uword_bits - sr);
        r.s.high = n.s.high >> sr;
        r.s.low = (n.s.high << (n_uword_bits - sr)) | (n.s.low >> sr);
      }
    }
  }
  su_int_5 carry = 0;
  for (; sr > 0; --sr) {
    r.s.high = (r.s.high << 1) | (r.s.low >> (n_uword_bits - 1));
    r.s.low = (r.s.low << 1) | (q.s.high >> (n_uword_bits - 1));
    q.s.high = (q.s.high << 1) | (q.s.low >> (n_uword_bits - 1));
    q.s.low = (q.s.low << 1) | carry;
    const di_int_5 s = (di_int_5)(d.all - r.all - 1) >> (n_udword_bits - 1);
    carry = s & 1;
    r.all -= d.all & s;
  }
  q.all = (q.all << 1) | carry;
  if (rem)
    *rem = r.all;
  return q.all;
}
 di_int_5 __divmoddi4(di_int_5 a, di_int_5 b, di_int_5 *rem) {
  const int bits_in_dword_m1 = (int)(sizeof(di_int_5) * 8) - 1;
  di_int_5 s_a = a >> bits_in_dword_m1;
  di_int_5 s_b = b >> bits_in_dword_m1;
  a = (du_int_5)(a ^ s_a) - s_a;
  b = (du_int_5)(b ^ s_b) - s_b;
  s_b ^= s_a;
  du_int_5 r;
  di_int_5 q = (__udivmoddi4(a, b, &r) ^ s_b) - s_b;
  *rem = (r ^ s_a) - s_a;
  return q;
}
__attribute__((naked)) void __aeabi_uldivmod(void) {
  __asm("push {r6, lr}\n sub sp, #16\n add r6, sp, #8\n str r6, [sp]\n bl __udivmoddi4\n ldrd r2, r3, [sp, #8]\n add sp, #16\n pop {r6, pc}");
}
__attribute__((naked)) void __aeabi_ldivmod(void) {
  __asm("push {r6, lr}\n sub sp, #16\n add r6, sp, #8\n str r6, [sp]\n bl __divmoddi4\n ldrd r2, r3, [sp, #8]\n add sp, #16\n pop {r6, pc}");
}
