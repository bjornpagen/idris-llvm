// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* Single-threaded fannkuch-redux. A permutation fits in one register.
   For a prefix ending at k, the source lane of output i is k-i when
   i <= k. Subtraction wraps to 241..255 in the untouched suffix. */
#include <stdint.h>
#include <stdio.h>

#if defined(__aarch64__)
#include <arm_neon.h>
typedef uint8x16_t Perm;

static inline Perm load(const uint8_t *p) { return vld1q_u8(p); }
static inline int first(Perm p) { return vgetq_lane_u8(p, 0); }
static inline Perm permute(Perm p, Perm lanes) { return vqtbl1q_u8(p, lanes); }

static inline Perm flip(Perm p, Perm indices) {
  Perm rev = vsubq_u8(vdupq_laneq_u8(p, 0), indices);
  // TBX keeps the corresponding byte of the first operand outside the table.
  return vqtbx1q_u8(p, p, rev);
}
#elif defined(__x86_64__) && defined(__SSSE3__)
#include <tmmintrin.h>
typedef __m128i Perm;

static inline Perm load(const uint8_t *p) { return _mm_loadu_si128((const __m128i *)p); }
static inline int first(Perm p) { return _mm_cvtsi128_si32(p) & 255; }
static inline Perm permute(Perm p, Perm lanes) { return _mm_shuffle_epi8(p, lanes); }

static inline Perm flip(Perm p, Perm indices) {
  Perm rev = _mm_sub_epi8(permute(p, _mm_setzero_si128()), indices);
  // PSHUFB ignores bit 4. Taking the unsigned minimum with 16+i
  // preserves every valid selector and maps wrapped selectors back to i.
  Perm keep = _mm_or_si128(indices, _mm_set1_epi8(16));
  return permute(p, _mm_min_epu8(rev, keep));
}
#else
#error "fannkuch-redux requires AArch64 NEON or x86-64 SSSE3"
#endif

int main(void) {
  int n;
  if (scanf("%d", &n) != 1 || n < 1 || n > 16) return 1;

  uint8_t lanes[16];
  for (int i = 0; i < 16; ++i) lanes[i] = i;
  const Perm indices = load(lanes);
  Perm rotate[16];
  for (int k = 1; k < 16; ++k) {
    // Left rotation of lanes 0..k. Extend the preceding mask by one.
    lanes[k - 1] = k;
    lanes[k] = 0;
    rotate[k] = load(lanes);
  }

  Perm p = indices;
  int count[16] = {0};
  int max = 0;
  long long checksum = 0;
  // The singleton permutation already starts with zero. For n >= 2
  // the game's order pairs every even permutation with its first swap.
  while (n >= 2) {
    Perm even = p, odd = permute(p, rotate[1]);
    int a = 0, b = 0;
    // Interleave independent chains. Once the first byte reaches zero,
    // flipping a prefix of length one leaves that permutation unchanged.
    while (first(even) | first(odd)) {
      a += first(even) != 0;
      b += first(odd) != 0;
      even = flip(even, indices);
      odd = flip(odd, indices);
    }
    checksum += a - b;
    if (a > max) max = a;
    if (b > max) max = b;

    // The two swaps in the first counter cycle cancel. Carry into the
    // three-element rotation, then into larger prefixes as they wrap.
    int k;
    for (k = 2; k < n; ++k) {
      p = permute(p, rotate[k]);
      if (++count[k] <= k) break;
      count[k] = 0;
    }
    if (k == n) break;
  }
  printf("%lld\nPfannkuchen(%d) = %d\n", checksum, n, max);
  return 0;
}
