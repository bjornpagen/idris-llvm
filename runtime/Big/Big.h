// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// rt::big: bigs, Integer and the Nat-like types. A value that fits in 63
// bits is a tagged word, and any other is a GMP integer, so each integer has
// one representation; every operation returns the small form when the
// result fits.
#pragma once

#include "End/End.h"
#include "Numerals/Numerals.h"
#include "Rc/Rc.h"
#include "idris_rt.h"

#include <limits.h>
#include <stddef.h>
#include <stdint.h>

#include <concepts>

#include <gmp.h>

namespace rt::big {

// A big's word: a small value, tagged, in the small range
// (IDRIS_RT_SMALL_MIN to IDRIS_RT_SMALL_MAX), or a large one's cell
// (Words.cpp checks the layout this reads).
//
// The least magnitude that does not fit a small word, as a double. 2^62 is
// exactly a double and IDRIS_RT_SMALL_MAX is not, so every double inside
// (-bound, bound) truncates into the small range.
inline constexpr double smallBound = 0x1p62;
static_assert(smallBound == -static_cast<double>(IDRIS_RT_SMALL_MIN));

// A small value's tagged word, 2v + 1, for a v in the small range. Defined
// inline here so every runtime/Big unit folds constants and emits the shift
// and tag directly without a cross-unit call; idris_rt_small_word (Words.cpp)
// is the C ABI entry over this same definition.
inline constexpr idris_rt_big smallWord(int64_t value) {
  return static_cast<idris_rt_big>((static_cast<uint64_t>(value) << 1) | 1);
}

// Both small, in one test of the two words' tag bits.
inline bool bothSmall(idris_rt_big a, idris_rt_big b) { return idris_rt_word_is_small(a & b); }
inline bool fits(int64_t v) { return v >= IDRIS_RT_SMALL_MIN && v <= IDRIS_RT_SMALL_MAX; }

inline const idris_rt_bignum *bignum(idris_rt_big a) {
  return reinterpret_cast<const idris_rt_bignum *>(a);
}
// The limbs follow the bignum in its cell.
inline const mp_limb_t *limbsOf(const idris_rt_bignum *b) {
  return reinterpret_cast<const mp_limb_t *>(b + 1);
}

// A large big is never 0, which is small: its size's sign bit alone fixes
// -1 or 1, with low bit 1 so inlined equality tests against smalls know the
// sign is never 0 without loading the cell.
inline int32_t signOfLarge(idris_rt_big a) { return static_cast<int32_t>(bignum(a)->size >> 63) | 1; }

// The sign of any big: -1, 0 or 1. Small words preserve order, so comparing
// against smallWord(0) avoids shifting.
inline int32_t signOf(idris_rt_big a) {
  if (idris_rt_word_is_small(a))
    return static_cast<int32_t>(a > smallWord(0)) - static_cast<int32_t>(a < smallWord(0));
  return signOfLarge(a);
}

// One more owned reference to a big already known to be large.
inline idris_rt_big ownedLarge(idris_rt_big a) {
  rt::rc::incCell(bignum(a));
  return a;
}

// A reference to `a` itself that the caller owns: a small big is its word,
// and a large one gets one more reference.
inline idris_rt_big owned(idris_rt_big a) {
  if (!idris_rt_word_is_small(a))
    return ownedLarge(a);
  return a;
}

// Drops a reference the caller owns, a bignum's cell holding no reference,
// so freed with its last; a small big is an odd word, which counting leaves
// alone.
inline void release(idris_rt_big a) {
  rt::rc::dropLeaf<rt::rc::BigWord>(reinterpret_cast<const void *>(a));
}

// Bigs as GMP reads and writes them (Operands.cpp).

// A read-only GMP view of any big, which copies nothing: a large one's limbs
// in its cell, or a small one's value in one limb on the stack. Every large
// bignum is already normalized (top limb nonzero) and within limbLimit, so
// constructing the read-only __mpz_struct inline matches MPZ_ROINIT_N without
// a library call.
struct Operand {
  mp_limb_t limb;
  __mpz_struct view;

  explicit Operand(idris_rt_big a) {
    if (!idris_rt_word_is_small(a)) {
      const idris_rt_bignum *b = bignum(a);
      view = __mpz_struct{0, static_cast<int>(b->size), const_cast<mp_limb_t *>(limbsOf(b))};
      return;
    }
    int64_t v = idris_rt_small_value(a);
    limb = v < 0 ? 0 - static_cast<uint64_t>(v) : static_cast<uint64_t>(v);
    view = __mpz_struct{0, static_cast<int>(v > 0) - static_cast<int>(v < 0), &limb};
  }
  Operand(const Operand &) = delete;
  Operand &operator=(const Operand &) = delete;

  mpz_srcptr get() const { return &view; }
  // Its limbs, least significant first, and their count signed by its sign.
  const mp_limb_t *limbs() const { return view._mp_d; }
  mp_size_t size() const { return view._mp_size; }
};

// The limb count of a non-negative limb array with leading zero limbs stripped
// (0 when every limb is zero).
inline mp_size_t trimLimbs(const mp_limb_t *limbs, mp_size_t count) {
  while (count > 0 && limbs[count - 1] == 0)
    --count;
  return count;
}

// A result made straight in its cell, where an operation writes its limbs
// itself (mpn's, given the room): a cell of room for `room` limbs, which
// reach holds to GMP's most, and then the result's one representation,
// a small word when it fits one, the cell freed, or the cell, its size
// the result's, the room past it spare. One allocation and no copy, where
// a GMP integer's result is copied out of GMP's own block (Result).
class Made {
public:
  explicit Made(size_t room);
  Made(const Made &) = delete;
  Made &operator=(const Made &) = delete;

  mp_limb_t *limbs() { return reinterpret_cast<mp_limb_t *>(cell + 1); }

  // The result of `size` limbs, signed by its sign, its top limb not zero.
  idris_rt_big finish(mp_size_t size);

private:
  idris_rt_bignum *cell;
};

// The integer a GMP operation writes, on the stack, through GMP's
// allocator, which idris_rt_start has set. finish gives it its one
// representation: a small word, or, only when it does not fit one, a new
// cell of exactly its size that its limbs are copied into, so a small result
// allocates no cell and a large one allocates one.
class Result {
public:
  Result();
  Result(const Result &) = delete;
  Result &operator=(const Result &) = delete;

  mpz_ptr get() { return &value; }

  idris_rt_big finish();

private:
  __mpz_struct value;
};

// A machine integer as a big: its small word, inline, or a large one, which
// only a value outside 63 bits needs, its limbs written straight into its
// cell with no GMP temporary, signed or unsigned (Operands.cpp).
idris_rt_big largeOfInt64(int64_t v);
inline idris_rt_big ofInt64(int64_t v) {
  if (fits(v)) [[likely]]
    return smallWord(v);
  return largeOfInt64(v);
}

// The ops of bigs whose small case is a word op are split in two, each op
// a type of its own (Arithmetic.cpp, Bitwise.cpp): `small`, given small
// words, writes the result and gives true when it is small too, and false
// when it leaves the small range; `large` takes any bigs, small ones
// included, and is out of line.
template <class Op, class... Words>
concept Split = (std::same_as<Words, idris_rt_big> && ...) &&
                requires(Words... words, idris_rt_big &result) {
                  { Op::small(words..., result) } -> std::same_as<bool>;
                  { Op::large(words...) } -> std::same_as<idris_rt_big>;
                };

// An op's C entry: its small path, always inlined wherever the runtime's
// bitcode is joined, so a program's call with small operands is one test
// of every word's tag bit at once, the word op and a branch, with nothing
// else to call, and idr-lower calls the entry rather than restating it, so
// the small case exists once. When an operand is a GMP integer or the
// result leaves the small range, the entry tail-calls the op's large path,
// so that the entry stays that small.
template <class Op, class... Words>
  requires Split<Op, Words...>
[[gnu::always_inline]] inline idris_rt_big split(Words... words) {
  idris_rt_big result;
  if (idris_rt_word_is_small((words & ...)) && Op::small(words..., result)) [[likely]]
    return result;
  return Op::large(words...);
}

// The order of two large bigs, and one-limb integers past the small range,
// out of line as a split op's large path is (Compare.cpp, Operands.cpp).
int32_t cmpLarge(idris_rt_big a, idris_rt_big b);
idris_rt_big fromUnsignedLarge(uint64_t value);
idris_rt_big fromNegativeLarge(uint64_t magnitude);

// The negative of a magnitude below 2^64 as a big: its small word when it
// fits, or a fresh one-limb cell (Operands.cpp).
inline idris_rt_big negativeOf(uint64_t magnitude) {
  constexpr uint64_t smallest = 0 - static_cast<uint64_t>(IDRIS_RT_SMALL_MIN);
  if (magnitude <= smallest) [[likely]]
    return smallWord(static_cast<int64_t>(0 - magnitude));
  return fromNegativeLarge(magnitude);
}

// A signed one-limb magnitude in its one canonical representation: a small
// word when it fits, else a fresh one-limb cell (no allocation for smalls).
// The negative bound exceeds IDRIS_RT_SMALL_MAX by 1, so one range check
// covers both signs without branching on `negative` on the fast path.
inline idris_rt_big ofLimb(mp_limb_t magnitude, bool negative) {
  uint64_t most = static_cast<uint64_t>(IDRIS_RT_SMALL_MAX) + static_cast<uint64_t>(negative);
  if (magnitude <= most) [[likely]]
    return smallWord(static_cast<int64_t>(negative ? 0 - magnitude : magnitude));
  return negative ? fromNegativeLarge(magnitude) : fromUnsignedLarge(magnitude);
}

// The most limbs GMP holds in one integer, whose count is an int. GMP asks
// for its result's room before it computes, and raises SIGFPE when the
// room it asks for passes this, which is no ending of the table. So every
// operation asks reach of the room it will ask for first: a result that
// may need more is memory the machine cannot give, the out-of-memory
// ending.
inline constexpr size_t limbLimit = INT_MAX;
inline void reach(size_t limbs) {
  if (limbs > limbLimit) [[unlikely]]
    rt::end::end(rt::end::OutOfMemory{});
}

// The natural number the n bytes at p write in `base`, digits that
// underscores may separate (Digits.cpp).
idris_rt_big bigOfDigits(const char *p, size_t n, rt::numerals::Base base);

} // namespace rt::big
