// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Property and exhaustive-box suite for runtime string operations against scalar model.
#include "checked.h"
#include "prop.h"
#include "runtime.h"
#include "utf8model.h"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

namespace {

using utf8model::table37;

constexpr size_t operandLimit = 64;
constexpr size_t resultLimit = 2 * operandLimit;
constexpr size_t scalarBytes = 4;

struct Model {
  uint32_t at[resultLimit];
  size_t length = 0;
  void push(uint32_t s) { at[length++] = s; }
};

struct Encoded {
  unsigned char bytes[resultLimit * scalarBytes];
  size_t length = 0;
  explicit Encoded(const Model &m) {
    for (size_t i = 0; i < m.length; ++i)
      length += utf8model::encode(m.at[i], bytes + length);
  }
};

Model tailOf(const Model &s) {
  Model r;
  for (size_t i = 1; i < s.length; ++i) r.push(s.at[i]);
  return r;
}
Model appendOf(const Model &a, const Model &b) {
  Model r;
  for (size_t i = 0; i < a.length; ++i) r.push(a.at[i]);
  for (size_t i = 0; i < b.length; ++i) r.push(b.at[i]);
  return r;
}
Model fromCharOf(uint32_t c) { Model r; r.push(c); return r; }
Model reverseOf(const Model &s) {
  Model r;
  for (size_t i = s.length; i > 0; --i) r.push(s.at[i - 1]);
  return r;
}
int64_t clamp(int64_t v, int64_t lo, int64_t hi) { return v < lo ? lo : v > hi ? hi : v; }
Model substrOf(const Model &s, int64_t start, int64_t length) {
  auto n = static_cast<int64_t>(s.length);
  int64_t first = clamp(start, 0, n), count = clamp(length, 0, n - first);
  Model r;
  for (int64_t i = first; i < first + count; ++i) r.push(s.at[i]);
  return r;
}
int compareOf(const Model &a, const Model &b) {
  for (size_t i = 0; i < a.length && i < b.length; ++i)
    if (a.at[i] != b.at[i]) return a.at[i] < b.at[i] ? -1 : 1;
  return a.length < b.length ? -1 : a.length > b.length ? 1 : 0;
}

constexpr prop::Mutant lengthOfBytes{"counts a string's length in bytes"};
constexpr prop::Mutant tailOfAByte{"has tail drop one byte, not one scalar"};
constexpr prop::Mutant reverseOfBytes{"reverses a string's bytes, not its scalars"};
constexpr prop::Mutant startFromTheEnd{"reads a negative substr start as counted from the end"};
constexpr prop::Mutant signedBytes{"orders strings by their bytes read as signed chars"};
constexpr prop::Mutant givesOperandBack{"gives an operand back as its result"};
constexpr prop::Mutant pastTheEndEmpty{"gives the empty string for a substr whose length runs past the end"};
constexpr prop::Mutant keepsReference{"keeps a reference to a counted operand"};
constexpr prop::Mutant secondEmpty{"makes an empty string of its own for substr of no scalars"};

struct Shown {
  char text[resultLimit * 9 + 1];
  explicit Shown(const Model &m) {
    size_t at = 0;
    text[0] = '\0';
    for (size_t i = 0; i < m.length; ++i)
      at += static_cast<size_t>(snprintf(text + at, sizeof text - at, i == 0 ? "U+%04X" : " U+%04X", m.at[i]));
  }
};

struct Constant {
  idris_rt_str string;
  unsigned char bytes[operandLimit * scalarBytes];
};
static_assert(offsetof(Constant, bytes) == sizeof(idris_rt_str), "a string's bytes follow its lengths");

struct Form { const idris_rt_str *(*make)(const Constant &); };
constexpr Form forms[] = {
    {[](const Constant &c) { return &c.string; }},
    {[](const Constant &c) { return idris_rt_str_from_utf8(reinterpret_cast<const char *>(c.bytes), c.string.bytes); }},
};
constexpr unsigned formCount = sizeof forms / sizeof forms[0];

struct Operand {
  Model model;
  const Form *form;
  Constant constant;
  const idris_rt_str *string;
  Operand(const Model &m, const Form &f) : model(m), form(&f) { make(); }
  Operand(FuzzedDataProvider &p, uint64_t mask);
  ~Operand() { prop_drop_cell(string); }
  Operand(const Operand &) = delete;
  Operand &operator=(const Operand &) = delete;
  void make() {
    Encoded encoded(model);
    constant.string = {{IDRIS_RT_START_UNCOUNTED, IDRIS_RT_INFO_UNTAGGED}, encoded.length, model.length};
    memcpy(constant.bytes, encoded.bytes, encoded.length);
    string = form->make(constant);
  }
};

uint32_t drawScalar(FuzzedDataProvider &p, uint64_t mask) {
  unsigned fam = prop::pick(p, mask);
  if (fam < 4) return utf8model::scalarOfLength(p, fam + 1);
  const auto &row = table37[p.ConsumeIntegralInRange<size_t>(0, utf8model::rows - 1)];
  return p.ConsumeBool() ? row.last : row.first;
}

Model drawModel(FuzzedDataProvider &p, uint64_t mask) {
  Model m;
  for (size_t len = p.ConsumeIntegralInRange<size_t>(0, operandLimit); m.length < len;)
    m.push(drawScalar(p, mask));
  return m;
}

Operand::Operand(FuzzedDataProvider &p, uint64_t mask)
    : model(drawModel(p, mask)), form(&forms[p.ConsumeIntegralInRange<unsigned>(0, formCount - 1)]) { make(); }

constexpr uint32_t alphabet[] = {0x61, 0xE9, 0x20AC, 0x1F600};
constexpr unsigned letters = sizeof alphabet / sizeof alphabet[0];
constexpr int64_t boxLow = -2, boxHigh = 5;
constexpr size_t argumentLimit = (boxHigh - boxLow + 1) * (boxHigh - boxLow + 1);

struct Arguments {
  uint32_t scalars[letters];
  size_t scalarCount = 0;
  int64_t starts[argumentLimit], lengths[argumentLimit];
  size_t pairs = 0;
};

struct Case {
  uint64_t mask;
  Operand a, b;
  Arguments arguments;
  Case(FuzzedDataProvider &p) : mask(prop::swarm(p, 5)), a(p, mask), b(p, mask) {
    arguments.scalars[arguments.scalarCount++] = drawScalar(p, mask);
    do {
      auto n = a.model.length;
      auto drawArg = [&]() {
        static constexpr int64_t edges[] = {INT64_MIN, INT64_MAX};
        return p.ConsumeBool() ? p.PickValueInArray(edges)
                               : p.ConsumeIntegralInRange<int64_t>(-3, static_cast<int64_t>(n) + 3);
      };
      arguments.starts[arguments.pairs] = drawArg();
      arguments.lengths[arguments.pairs++] = drawArg();
    } while (p.remaining_bytes() > 0 && arguments.pairs < argumentLimit);
  }
};

enum CheckMode : unsigned { kModel = 1, kOwn = 2, kBorrow = 4, kAll = 7 };

bool isTheModel(const char *op, const idris_rt_str *r, const Model &m) {
  Encoded want(m);
  bool holds = r->bytes == want.length && memcmp(idris_rt_str_bytes(r), want.bytes, want.length) == 0 &&
               r->scalars == m.length;
  if (!holds) {
    prop::explain("%s: model %zu scalars (%s), runtime %llu bytes/%llu scalars", op, m.length, Shown(m).text,
                  static_cast<unsigned long long>(r->bytes), static_cast<unsigned long long>(r->scalars));
  }
  return holds;
}

template <typename Call>
bool borrowed(const char *op, const idris_rt_str *const *operands, size_t n, Call call) {
  uint32_t counts[2];
  for (size_t i = 0; i < n; ++i) counts[i] = operands[i]->header.count;
  uint64_t live = prop::held();
  call();
  bool holds = prop::held() == live;
  for (size_t i = 0; i < n; ++i) {
    uint32_t count = operands[i]->header.count;
    if (count != 0 && prop::planted(keepsReference)) ++count;
    holds &= count == counts[i];
  }
  if (!holds) prop::explain("%s: operand count or live cells changed", op);
  return holds;
}

template <typename Call>
bool judgeOp(unsigned mode, const char *name, const idris_rt_str *op0, const idris_rt_str *op1, size_t nOps,
             const Model &want, Call call) {
  const idris_rt_str *ops[2] = {op0, op1};
  bool ok = true;
  if (mode & (kModel | kOwn)) {
    const idris_rt_str *r = call();
    if (mode & kModel) ok &= isTheModel(name, r, want);
    if (mode & kOwn) {
      const idris_rt_str *seen = nOps > 0 && prop::planted(givesOperandBack) ? ops[0] : r;
      bool fresh = true;
      for (size_t i = 0; i < nOps; ++i) fresh &= seen != ops[i] || seen->bytes == 0;
      bool owned = fresh && seen->header.count == (seen->bytes == 0 ? 0u : 1u);
      ok &= isTheModel(name, r, want) && owned;
      if (!owned)
        prop::explain("%s: result count %u%s", name, seen->header.count, fresh ? "" : " (aliased operand)");
    }
    prop_drop_cell(r);
  }
  if (mode & kBorrow) ok &= borrowed(name, ops, nOps, [&] { prop_drop_cell(call()); });
  return ok;
}

bool tail(const Operand &s, unsigned mode) {
  if (s.model.length == 0) return true;
  return judgeOp(mode, "tail", s.string, nullptr, 1, tailOf(s.model), [&] {
    return prop::planted(tailOfAByte) ? idris_rt_str_from_bytes(idris_rt_str_bytes(s.string) + 1, s.string->bytes - 1)
                                      : idris_rt_str_tail(s.string);
  });
}

bool cons(uint32_t c, const Operand &s, unsigned mode) {
  return judgeOp(mode, "cons", s.string, nullptr, 1, appendOf(fromCharOf(c), s.model), [&] {
    auto ch = static_cast<int32_t>(c);
    idris_rt_str *built = idris_rt_str_alloc(idris_rt_str_scalar_bytes(ch) + idris_rt_str_bytes_length(s.string),
                                             1 + idris_rt_str_length(s.string));
    idris_rt_str_put_str(built, idris_rt_str_put_char(built, 0, ch), s.string);
    return static_cast<const idris_rt_str *>(built);
  });
}

bool fromChar(uint32_t c, unsigned mode) {
  return judgeOp(mode, "from_char", nullptr, nullptr, 0, fromCharOf(c), [&] {
    auto ch = static_cast<int32_t>(c);
    idris_rt_str *built = idris_rt_str_alloc(idris_rt_str_scalar_bytes(ch), 1);
    idris_rt_str_put_char(built, 0, ch);
    return static_cast<const idris_rt_str *>(built);
  });
}

bool append(const Operand &a, const Operand &b, unsigned mode) {
  return judgeOp(mode, "append", a.string, b.string, 2, appendOf(a.model, b.model), [&] {
    idris_rt_str *built = idris_rt_str_alloc(idris_rt_str_bytes_length(a.string) + idris_rt_str_bytes_length(b.string),
                                             idris_rt_str_length(a.string) + idris_rt_str_length(b.string));
    idris_rt_str_put_str(built, idris_rt_str_put_str(built, 0, a.string), b.string);
    return static_cast<const idris_rt_str *>(built);
  });
}

bool reverse(const Operand &s, unsigned mode) {
  return judgeOp(mode, "reverse", s.string, nullptr, 1, reverseOf(s.model), [&] {
    if (s.model.length > 0 && prop::planted(reverseOfBytes)) {
      char bytes[operandLimit * scalarBytes];
      for (uint64_t k = 0; k < s.string->bytes; ++k) bytes[k] = idris_rt_str_bytes(s.string)[s.string->bytes - 1 - k];
      return idris_rt_str_from_bytes(bytes, s.string->bytes);
    }
    return idris_rt_str_reverse(s.string);
  });
}

bool substr(const Operand &s, int64_t start, int64_t length, unsigned mode) {
  auto n = static_cast<int64_t>(s.model.length);
  bool holds = judgeOp(mode, "substr", s.string, nullptr, 1, substrOf(s.model, start, length), [&] {
    if (start < 0 && start > INT64_MIN && n > 0 && prop::planted(startFromTheEnd))
      return idris_rt_str_substr(s.string, n + start < 0 ? 0 : n + start, length);
    if (start >= 0 && start < n && length > n - start && prop::planted(pastTheEndEmpty))
      return idris_rt_str_substr(s.string, start, 0);
    return idris_rt_str_substr(s.string, start, length);
  });
  if (!holds)
    prop::explain("substr of %zu scalars from %lld, length %lld", s.model.length,
                  static_cast<long long>(start), static_cast<long long>(length));
  return holds;
}

bool substrs(const Operand &s, const Arguments &args, unsigned mode) {
  for (size_t i = 0; i < args.pairs; ++i)
    if (!substr(s, args.starts[i], args.lengths[i], mode)) return false;
  return true;
}

bool tailConsFromCharAppend(const Operand &a, const Operand &b, const Arguments &args, unsigned mode) {
  if (!(tail(a, mode) && tail(b, mode) && append(a, b, mode) && append(b, a, mode))) return false;
  for (size_t i = 0; i < args.scalarCount; ++i)
    if (!(cons(args.scalars[i], a, mode) && cons(args.scalars[i], b, mode) && fromChar(args.scalars[i], mode)))
      return false;
  return true;
}

bool stringOperations(const Operand &a, const Operand &b, const Arguments &args, unsigned mode) {
  return tailConsFromCharAppend(a, b, args, mode) && reverse(a, mode) && reverse(b, mode) &&
         substrs(a, args, mode);
}

bool scalarsOf(const Operand &s) {
  int64_t length = prop::planted(lengthOfBytes) ? static_cast<int64_t>(s.string->bytes) : idris_rt_str_length(s.string);
  bool holds = length == static_cast<int64_t>(s.model.length);
  for (size_t i = 0; i < s.model.length && holds; ++i)
    holds = static_cast<uint32_t>(idris_rt_str_index(s.string, static_cast<int64_t>(i))) == s.model.at[i];
  if (holds && s.model.length > 0)
    holds = static_cast<uint32_t>(idris_rt_str_head(s.string)) == s.model.at[0];
  if (!holds)
    prop::explain("length %lld, index/head differ from %zu scalars %s",
                  static_cast<long long>(idris_rt_str_length(s.string)), s.model.length, Shown(s.model).text);
  return holds;
}

bool compares(const Operand &a, const Operand &b) {
  auto sign = [](int32_t c) { return c < 0 ? -1 : c > 0 ? 1 : 0; };
  const Operand *pairs[][2] = {{&a, &b}, {&b, &a}, {&a, &a}, {&b, &b}};
  auto signedOrder = [](const idris_rt_str *x, const idris_rt_str *y) {
    for (uint64_t k = 0; k < x->bytes && k < y->bytes; ++k) {
      auto c = static_cast<signed char>(idris_rt_str_bytes(x)[k]);
      auto d = static_cast<signed char>(idris_rt_str_bytes(y)[k]);
      if (c != d) return c < d ? -1 : 1;
    }
    return x->bytes < y->bytes ? -1 : x->bytes > y->bytes ? 1 : 0;
  };
  for (const auto &pair : pairs) {
    int got = prop::planted(signedBytes) ? signedOrder(pair[0]->string, pair[1]->string)
                                         : sign(idris_rt_str_cmp(pair[0]->string, pair[1]->string));
    int want = compareOf(pair[0]->model, pair[1]->model);
    if (got != want) {
      prop::explain("cmp gives %d vs %d (%s vs %s)", got, want, Shown(pair[0]->model).text, Shown(pair[1]->model).text);
      return false;
    }
  }
  return true;
}

bool scalarOperationsBorrow(const Operand &a, const Operand &b) {
  const idris_rt_str *both[] = {a.string, b.string};
  bool holds = borrowed("length", both, 1, [&] { idris_rt_str_length(a.string); }) &&
               borrowed("cmp", both, 2, [&] { idris_rt_str_cmp(a.string, b.string); });
  for (size_t i = 0; i < a.model.length && holds; ++i)
    holds = borrowed("index", both, 1, [&] { idris_rt_str_index(a.string, static_cast<int64_t>(i)); });
  if (holds && a.model.length > 0)
    holds = borrowed("head", both, 1, [&] { idris_rt_str_head(a.string); });
  return holds;
}

bool emptiesAreOne(const Operand &s) {
  auto bytes = static_cast<int64_t>(s.string->bytes), length = static_cast<int64_t>(s.model.length);
  idris_rt_array *buffer = prop_array(static_cast<uint64_t>(bytes));
  memcpy(idris_rt_array_bytes(buffer), idris_rt_str_bytes(s.string), s.string->bytes);
  uint64_t live = prop::held();
  struct { const char *op; const idris_rt_str *str; } made[11];
  size_t count = 0;
  auto add = [&](const char *op, const idris_rt_str *str) { made[count++] = {op, str}; };
  add("from_utf8 of 0", idris_rt_str_from_utf8(idris_rt_str_bytes(s.string), 0));
  add("from_bytes of 0", idris_rt_str_from_bytes(idris_rt_str_bytes(s.string), 0));
  add("str_alloc of 0", idris_rt_str_alloc(0, 0));
  add("buffer_get_string at 0", idris_rt_io_buffer_get_string(buffer, 0, 0));
  add("buffer_get_string at end", idris_rt_io_buffer_get_string(buffer, bytes, 0));
  add("substr from end", idris_rt_str_substr(s.string, length, 1));
  add("substr past end", idris_rt_str_substr(s.string, length + 1, length));
  add("substr of no scalars", idris_rt_str_substr(s.string, 0, 0));
  if (length == 1) add("tail of 1", idris_rt_str_tail(s.string));
  if (bytes > 0) {
    add("drop_bytes to end", idris_rt_str_drop_bytes(s.string, bytes));
    add("drop_bytes past end", idris_rt_str_drop_bytes(s.string, INT64_MAX));
  }
  bool holds = prop::held() == live;
  if (!holds) prop::explain("an empty string allocated a cell");
  const idris_rt_str *one = made[0].str;
  holds &= one->header.count == 0 && one->bytes == 0 && one->scalars == 0 &&
           one->header.info == IDRIS_RT_INFO_UNTAGGED;
  for (size_t i = 0; i < count; ++i) {
    bool other = made[i].str != one ||
                 (strcmp(made[i].op, "substr of no scalars") == 0 && prop::planted(secondEmpty));
    if (holds && other) {
      prop::explain("%s: %llu bytes, count %u, not the one empty string", made[i].op,
                    static_cast<unsigned long long>(made[i].str->bytes), made[i].str->header.count);
      holds = false;
    }
    prop_drop_cell(made[i].str);
  }
  prop_drop_cell(buffer);
  return holds;
}

constexpr uint64_t boxStrings = 1 + letters + letters * letters + letters * letters * letters;
Model boxString(uint64_t index) {
  Model m;
  for (; index > 0; index = (index - 1) / letters) m.push(alphabet[(index - 1) % letters]);
  return m;
}

} // namespace

static int properties(int argc, char **argv) {
  prop::Run run(argc, argv);

  run.property("length, index, head: the model's", lengthOfBytes, [](FuzzedDataProvider &p) {
    Case k(p);
    return scalarsOf(k.a) && scalarsOf(k.b);
  });
  run.property("tail, cons, from_char, append: the model's", tailOfAByte,
               [](FuzzedDataProvider &p) {
                 Case k(p);
                 return tailConsFromCharAppend(k.a, k.b, k.arguments, kModel);
               });
  run.property("reverse: the model's", reverseOfBytes, [](FuzzedDataProvider &p) {
    Case k(p);
    return reverse(k.a, kModel) && reverse(k.b, kModel);
  });
  run.property("substr: the model's, negative and past-the-end arguments included", startFromTheEnd,
               [](FuzzedDataProvider &p) {
                 Case k(p);
                 return substrs(k.a, k.arguments, kModel);
               });
  run.property("cmp: the order of the scalars", signedBytes, [](FuzzedDataProvider &p) {
    Case k(p);
    return compares(k.a, k.b);
  });
  run.property("results: canonical, the empty one persistent, every other a new string, never an operand",
               givesOperandBack, [](FuzzedDataProvider &p) {
                 Case k(p);
                 return stringOperations(k.a, k.b, k.arguments, kOwn);
               });

  constexpr uint64_t operands = boxStrings * formCount;
  run.box("box: every string of at most 3 scalars over a, U+00E9, U+20AC, U+1F600, every operation",
          operands * operands, pastTheEndEmpty, [](uint64_t index) {
            uint64_t first = index / operands, second = index % operands;
            Operand a(boxString(first / formCount), forms[first % formCount]);
            Operand b(boxString(second / formCount), forms[second % formCount]);
            Arguments args;
            for (uint32_t c : alphabet) args.scalars[args.scalarCount++] = c;
            for (int64_t s = boxLow; s <= boxHigh; ++s)
              for (int64_t l = boxLow; l <= boxHigh; ++l) {
                args.starts[args.pairs] = s;
                args.lengths[args.pairs++] = l;
              }
            return scalarsOf(a) && scalarsOf(b) && compares(a, b) &&
                   stringOperations(a, b, args, kAll) && scalarOperationsBorrow(a, b);
          });

  run.property("every operation borrows its operands and returns one owned result", keepsReference,
               [](FuzzedDataProvider &p) {
                 Case k(p);
                 return stringOperations(k.a, k.b, k.arguments, kBorrow) && scalarOperationsBorrow(k.a, k.b);
               });
  run.property("the empty string: every operation that makes one gives the one persistent empty string",
               secondEmpty, [](FuzzedDataProvider &p) {
                 Case k(p);
                 return emptiesAreOne(k.a) && emptiesAreOne(k.b);
               });

  return run.finish();
}

int main(int argc, char **argv) { return prop::onRuntime(argc, argv, "strings", properties); }