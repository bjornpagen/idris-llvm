// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Integer formatting, literal parsing, round-trip, and borrowing properties.
#include "bigmodel.h"
#include "checked.h"
#include "prop.h"
#include "runtime.h"
#include "text.h"

#include <gmp.h>
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

namespace {

using bigmodel::explainValues;
using bigmodel::low64;
using bigmodel::Operand;
using bigmodel::Result;
using bigmodel::Z;

bool textIs(const char *what, const idris_rt_str *s, const char *want, size_t n) {
  bool ok = s->bytes == n && s->scalars == n && memcmp(idris_rt_str_bytes(s), want, n) == 0;
  if (!ok)
    prop::explain("%s gives \"%.*s\" (%llu/%llu), want \"%.*s\"", what,
                  static_cast<int>(s->bytes < 200 ? s->bytes : 200), idris_rt_str_bytes(s),
                  static_cast<unsigned long long>(s->bytes), static_cast<unsigned long long>(s->scalars),
                  static_cast<int>(n), want);
  return ok;
}

constexpr prop::Mutant unsignedShownSigned{"has str_put_u write a word of 2^63 or more as signed"};
constexpr prop::Mutant bigShownByWord{"writes a large big's text from its low 64 bits"};
constexpr prop::Mutant literalByWord{"reads a literal through a signed word, wrapping past the int64 range"};
constexpr prop::Mutant trailingUnderscore{
    "reads a literal that ends in an underscore as if the underscore were not there"};
constexpr prop::Mutant smallestOverflows{"reads -2^63's text as 0, its magnitude past int64"};
constexpr prop::Mutant upperPrefix{"reads 0B and 0O as prefixes, as 0X is"};
constexpr prop::Mutant keepsString{"keeps a reference to its counted operand"};

constexpr unsigned wordFamilies = 4;

uint64_t drawWord(FuzzedDataProvider &p, unsigned family) {
  static constexpr uint64_t edges[] = {uint64_t{INT64_MAX}, uint64_t{1} << 63, UINT64_MAX, uint64_t{1} << 62,
                                       0 - (uint64_t{1} << 62)};
  static constexpr uint64_t offByOne[] = {0, 1, UINT64_MAX};
  uint64_t word = 0;
  switch (family) {
  case 0: word = p.PickValueInArray(offByOne); break;
  case 1: word = p.PickValueInArray(edges) + p.PickValueInArray(offByOne); break;
  case 2: {
    uint64_t power = 1;
    for (unsigned k = p.ConsumeIntegralInRange<unsigned>(0, 19); k > 0; --k) power *= 10;
    word = power + p.PickValueInArray(offByOne);
    if (p.ConsumeBool()) word = 0 - word;
    break;
  }
  default: word = p.ConsumeIntegral<uint64_t>(); break;
  }
  prop::explain("word = %#llx", static_cast<unsigned long long>(word));
  return word;
}

bool shown(uint64_t word) {
  auto x = static_cast<int64_t>(word);
  char sBuf[22], uBuf[22];
  auto ns = static_cast<size_t>(snprintf(sBuf, sizeof sBuf, "%" PRId64, x));
  auto nu = static_cast<size_t>(snprintf(uBuf, sizeof uBuf, "%" PRIu64, word));
  prop::Str s(prop_text_s(x)),
      u(word >= uint64_t{1} << 63 && prop::planted(unsignedShownSigned) ? prop_text_s(x) : prop_text_u(word));
  bool ok = textIs("str_put_s", s.get(), sBuf, ns);
  ok &= textIs("str_put_u", u.get(), uBuf, nu);
  return ok;
}

bool bigShown(const Operand &a) {
  char want[20 * bigmodel::maxLimbs + 2];
  mpz_get_str(want, 10, a.value());
  bool byWord = !idris_rt_word_is_small(a.word()) && prop::planted(bigShownByWord);
  prop::Str s(byWord ? prop_text_s(static_cast<int64_t>(low64(a.value()))) : prop_text_big(a.word()));
  return textIs("str_put_big", s.get(), want, strlen(want));
}

struct Base { unsigned radix; const char *prefix, *outside; };
constexpr Base bases[] = {{10, "", "acdef"}, {2, "0b", "23456789"},
                          {8, "0o", "89"}, {16, "0x", "gG"}, {16, "0X", "gG"}};

constexpr size_t literalRoom = 1 + 2 + 2 * (3 + 64 * bigmodel::maxLimbs) + 16;
struct Literal {
  char text[literalRoom];
  size_t length = 0, digits = 0;
  Z value;
  void put(char c) { text[length++] = c; }
  void put(const char *s) { for (; *s != '\0'; ++s) put(*s); }
  void insert(size_t at, char c) { memmove(text + at + 1, text + at, length - at); text[at] = c; ++length; }
};

constexpr unsigned magnitudeFamilies = bigmodel::families + wordFamilies;
void drawMagnitude(FuzzedDataProvider &p, unsigned family, mpz_ptr out) {
  if (family < bigmodel::families) { bigmodel::draw(p, family, out); mpz_abs(out, out); }
  else mpz_set_ui(out, drawWord(p, family - bigmodel::families));
}

void generate(FuzzedDataProvider &p, uint64_t mask, const Base &base, Literal &out) {
  Z mag;
  drawMagnitude(p, prop::pick(p, mask), mag);
  static constexpr const char *signs[] = {"", "+", "-"};
  const char *sign = p.PickValueInArray(signs);
  char digits[3 + 64 * bigmodel::maxLimbs + 2] = "000";
  mpz_get_str(digits + p.ConsumeIntegralInRange<size_t>(0, 3), static_cast<int>(base.radix), mag);
  out.length = 0;
  out.put(sign);
  out.put(base.prefix);
  out.digits = out.length;
  auto emit = [&](char c) { out.put(c >= 'a' && p.ConsumeBool() ? static_cast<char>(c - 'a' + 'A') : c); };
  emit(digits[0]);
  for (size_t i = 1; digits[i] != '\0'; ++i) {
    if (p.ConsumeBool()) out.put('_');
    emit(digits[i]);
  }
  mpz_mul_si(out.value, mag, sign[0] == '-' ? -1 : 1);
}

void castValue(const char *s, size_t n, mpz_ptr value);

bool reads(const char *text, size_t n, mpz_srcptr value) {
  prop::explain("text \"%.*s\"", static_cast<int>(n), text);
  prop::Str s(idris_rt_str_from_utf8(text, n));
  Result big(idris_rt_big_from_str(s.get()));
  int64_t wrapped = idris_rt_str_to_int(s.get());
  bool shaped = bigmodel::canonical(big.word());
  Z got;
  mpz_set(got, big.value());
  if (!mpz_fits_slong_p(got) && prop::planted(literalByWord))
    mpz_set_si(got, static_cast<long>(low64(got)));
  if (n > 1 && text[n - 1] == '_' && prop::planted(trailingUnderscore))
    castValue(text, n - 1, got);
  bool exact = mpz_cmp(got, value) == 0;
  bool modular = static_cast<uint64_t>(wrapped) == low64(value);
  if (!shaped || !exact || !modular)
    explainValues("big_from_str %Zd, str_to_int %lld, want %Zd", static_cast<mpz_srcptr>(got),
                  static_cast<long long>(wrapped), value);
  return shaped && exact && modular;
}

constexpr unsigned malformedFamilies = 12;
Base drawBase(FuzzedDataProvider &p) { return p.PickValueInArray(bases); }

void malformed(FuzzedDataProvider &p, uint64_t mask, unsigned family, Literal &out) {
  static constexpr const char *signs[] = {"+", "-"}, *prefixes[] = {"0b", "0o", "0x", "0X"},
                               *words[] = {"inf", "infinity", "nan"}, *exps[] = {"e5", "e+5", "e-5"};
  static constexpr unsigned lowerOnly[] = {1, 2};
  out.length = 0;
  switch (family) {
  case 0: return;
  case 1: return out.put(p.PickValueInArray(signs));
  case 2: generate(p, mask, drawBase(p), out); return out.insert(out.digits, '_');
  case 3: generate(p, mask, drawBase(p), out); return out.put('_');
  case 4: generate(p, mask, drawBase(p), out); return out.put("__1");
  case 5:
    generate(p, mask, bases[p.PickValueInArray(lowerOnly)], out);
    out.text[out.digits - 1] = static_cast<char>(out.text[out.digits - 1] - 'a' + 'A');
    return;
  case 6:
    out.put(p.ConsumeBool() ? p.PickValueInArray(signs) : "");
    return out.put(p.PickValueInArray(prefixes));
  case 7: {
    const Base &base = drawBase(p);
    generate(p, mask, base, out);
    size_t at = p.ConsumeIntegralInRange<size_t>(out.digits, out.length);
    return out.insert(at, base.outside[p.ConsumeIntegralInRange<size_t>(0, strlen(base.outside) - 1)]);
  }
  case 8: generate(p, mask, bases[0], out); return out.put(".5");
  case 9: generate(p, mask, bases[0], out); return out.put(p.PickValueInArray(exps));
  case 10:
    generate(p, mask, drawBase(p), out);
    return p.ConsumeBool() ? out.insert(0, ' ') : out.put(' ');
  default:
    out.put(p.ConsumeBool() ? p.PickValueInArray(signs) : "");
    for (const char *w = p.PickValueInArray(words); *w != '\0'; ++w)
      out.put(p.ConsumeBool() ? static_cast<char>(*w - 'a' + 'A') : *w);
  }
}

constexpr char alphabet[] = "01789afAFgxXbBoO_+-.e ";
constexpr uint64_t letters = sizeof alphabet - 1;
constexpr uint64_t shortStrings = 1 + letters + letters * letters + letters * letters * letters;

size_t shortString(uint64_t i, char *out) {
  size_t length = 0;
  for (uint64_t count = 1; i >= count; count *= letters) { i -= count; ++length; }
  for (size_t k = length; k > 0; --k) { out[k - 1] = alphabet[i % letters]; i /= letters; }
  return length;
}

int digitOf(char c, unsigned radix) {
  int d = (c >= '0' && c <= '9') ? c - '0'
        : (c >= 'a' && c <= 'z') ? c - 'a' + 10
        : (c >= 'A' && c <= 'Z') ? c - 'A' + 10 : -1;
  return d >= 0 && static_cast<unsigned>(d) < radix ? d : -1;
}

void castValue(const char *s, size_t n, mpz_ptr value) {
  static constexpr struct { char letter; unsigned radix; } pfx[] = {{'b', 2}, {'o', 8}, {'x', 16}, {'X', 16}};
  size_t at = n > 0 && (s[0] == '+' || s[0] == '-');
  bool negative = at == 1 && s[0] == '-';
  unsigned radix = 10;
  for (const auto &p : pfx)
    if (n - at >= 2 && s[at] == '0' && s[at + 1] == p.letter) { radix = p.radix; at += 2; break; }
  enum class Last { Nothing, Digit, Underscore } last = Last::Nothing;
  mpz_set_ui(value, 0);
  for (; at < n; ++at) {
    if (s[at] == '_' && last == Last::Digit) { last = Last::Underscore; continue; }
    int d = digitOf(s[at], radix);
    if (d < 0) return mpz_set_ui(value, 0);
    mpz_mul_ui(value, value, radix);
    mpz_add_ui(value, value, static_cast<unsigned long>(d));
    last = Last::Digit;
  }
  mpz_mul_si(value, value, last != Last::Digit ? 0 : negative ? -1 : 1);
}

const void *nothing() { return reinterpret_cast<const void *>(uintptr_t{0}); }

template <typename Call> bool borrowsStr(const char *name, const void *operand, Call call) {
  uint32_t before = prop::refCount(operand);
  uint64_t live = prop::held();
  const void *result = call();
  uint32_t during = prop::refCount(operand);
  if (before != 0 && prop::planted(keepsString)) ++during;
  prop_drop_any(result);
  uint64_t after = prop::held();
  bool ok = during == before && prop::refCount(operand) == before && after == live;
  if (!ok)
    prop::explain("%s: refs %u -> %u -> %u, live %llu -> %llu", name, before, during, prop::refCount(operand),
                  static_cast<unsigned long long>(live), static_cast<unsigned long long>(after));
  return ok;
}

template <typename Call> bool borrowsBig(const char *name, idris_rt_big operand, bool returnsBig, Call call) {
  uint32_t before = prop::bigRefCount(operand);
  uint64_t live = prop::held();
  const void *result = call();
  uint32_t during = prop::bigRefCount(operand);
  if (before != 0 && prop::planted(keepsString)) ++during;
  if (returnsBig) prop_drop_big(static_cast<idris_rt_big>(reinterpret_cast<uintptr_t>(result)));
  else prop_drop_any(result);
  uint64_t after = prop::held();
  bool ok = during == before && prop::bigRefCount(operand) == before && after == live;
  if (!ok)
    prop::explain("%s: refs %u -> %u -> %u, live %llu -> %llu", name, before, during, prop::bigRefCount(operand),
                  static_cast<unsigned long long>(live), static_cast<unsigned long long>(after));
  return ok;
}

} // namespace

static int properties(int argc, char **argv) {
  prop::Run run(argc, argv);

  run.property("str_put_s, str_put_u: snprintf's text", unsignedShownSigned,
               [](FuzzedDataProvider &p) {
                 return shown(drawWord(p, prop::pick(p, prop::swarm(p, wordFamilies))));
               });

  run.property("str_put_big: GMP's decimal text", bigShownByWord, [](FuzzedDataProvider &p) {
    Z v;
    bigmodel::draw(p, prop::pick(p, prop::swarm(p, bigmodel::families)), v);
    explainValues("a = %#Zx", static_cast<mpz_srcptr>(v));
    Operand a(v);
    return bigShown(a);
  });

  run.property("to_int, big_from_str: every literal the grammar generates reads as its value", literalByWord,
               [](FuzzedDataProvider &p) {
                 Literal lit;
                 generate(p, prop::swarm(p, magnitudeFamilies), drawBase(p), lit);
                 return reads(lit.text, lit.length, lit.value);
               });

  run.property("to_int, big_from_str: every named malformed literal reads as 0", trailingUnderscore,
               [](FuzzedDataProvider &p) {
                 unsigned fam = prop::pick(p, prop::swarm(p, malformedFamilies));
                 Literal lit;
                 malformed(p, prop::swarm(p, magnitudeFamilies), fam, lit);
                 Z zero;
                 return reads(lit.text, lit.length, zero);
               });

  run.property("round trip: to_int of str_put_s, big_from_str of str_put_big", smallestOverflows,
               [](FuzzedDataProvider &p) {
                 auto x = static_cast<int64_t>(drawWord(p, prop::pick(p, prop::swarm(p, wordFamilies))));
                 prop::Str s(prop_text_s(x));
                 int64_t back = idris_rt_str_to_int(s.get());
                 if (x == INT64_MIN && prop::planted(smallestOverflows)) back = 0;
                 bool ok = back == x;
                 if (!ok) prop::explain("to_int gave %lld", static_cast<long long>(back));
                 Z v;
                 bigmodel::draw(p, prop::pick(p, prop::swarm(p, bigmodel::families)), v);
                 explainValues("a = %#Zx", static_cast<mpz_srcptr>(v));
                 Operand a(v);
                 prop::Str t(prop_text_big(a.word()));
                 Result r(idris_rt_big_from_str(t.get()));
                 bool shaped = bigmodel::canonical(r.word());
                 if (mpz_cmp(r.value(), a.value()) != 0) {
                   explainValues("big_from_str gave %#Zx", r.value());
                   ok = false;
                 }
                 return ok && shaped;
               });

  run.box("box: every string of at most 3 characters over the literal alphabet", shortStrings, upperPrefix,
          [](uint64_t input) {
            char text[3];
            size_t n = shortString(input, text);
            Z value;
            castValue(text, n, value);
            size_t at = n > 0 && (text[0] == '+' || text[0] == '-');
            if (n >= at + 2 && text[at] == '0' && (text[at + 1] == 'B' || text[at + 1] == 'O') &&
                prop::planted(upperPrefix)) {
              char lowered[3];
              memcpy(lowered, text, n);
              lowered[at + 1] = static_cast<char>(lowered[at + 1] - 'A' + 'a');
              castValue(lowered, n, value);
            }
            return reads(text, n, value);
          });

  run.property("every operation borrows its argument and returns one owned result", keepsString,
               [](FuzzedDataProvider &p) {
                 uint64_t word = drawWord(p, prop::pick(p, prop::swarm(p, wordFamilies)));
                 Z v;
                 bigmodel::draw(p, prop::pick(p, prop::swarm(p, bigmodel::families)), v);
                 Operand constant(v);
                 Literal lit;
                 generate(p, prop::swarm(p, magnitudeFamilies), drawBase(p), lit);
                 uint64_t live = prop::held();
                 bool ok = true;
                 {
                   Result negated(idris_rt_big_neg(constant.word()));
                   Result big(idris_rt_big_neg(negated.word()));
                   prop::Str s(idris_rt_str_from_utf8(lit.text, lit.length));
                   ok &= borrowsStr("str_put_s", nothing(), [&] { return prop_text_s(static_cast<int64_t>(word)); });
                   ok &= borrowsStr("str_put_u", nothing(), [&] { return prop_text_u(word); });
                   ok &= borrowsBig("str_put_big", big.word(), false, [&] { return prop_text_big(big.word()); });
                   {
                     uint32_t sb = prop::refCount(s.get());
                     uint64_t sl = prop::held();
                     idris_rt_big parsed = idris_rt_big_from_str(s.get());
                     uint32_t sd = prop::refCount(s.get());
                     if (sb != 0 && prop::planted(keepsString)) ++sd;
                     prop_drop_big(parsed);
                     bool parsedOk = sd == sb && prop::refCount(s.get()) == sb && prop::held() == sl;
                     if (!parsedOk)
                       prop::explain("big_from_str: refs %u -> %u -> %u, live %llu -> %llu",
                                     sb, sd, prop::refCount(s.get()),
                                     static_cast<unsigned long long>(sl),
                                     static_cast<unsigned long long>(prop::held()));
                     ok &= parsedOk;
                   }
                   ok &= borrowsStr("str_to_int", s.get(), [&] { (void)idris_rt_str_to_int(s.get()); return nothing(); });
                 }
                 if (prop::held() != live) {
                   prop::explain("live cells %llu -> %llu", static_cast<unsigned long long>(live),
                                 static_cast<unsigned long long>(prop::held()));
                   ok = false;
                 }
                 return ok;
               });

  return run.finish();
}

int main(int argc, char **argv) { return prop::onRuntime(argc, argv, "text", properties); }