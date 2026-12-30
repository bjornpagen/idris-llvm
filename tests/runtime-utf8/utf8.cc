// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// UTF-8 decoding, counting, block-boundary, and ownership properties against Table 3-7.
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

constexpr size_t block = 64;
constexpr size_t longest = 5 * block;
constexpr size_t decodedRoom = 3 * longest;
constexpr size_t runLength = 3 * block;

struct Hex {
  char text[3 * longest + 1];
  Hex(const void *p, size_t n) {
    const auto *bytes = static_cast<const unsigned char *>(p);
    size_t at = 0;
    text[0] = '\0';
    for (size_t i = 0; i < n && at + 4 <= sizeof text; ++i)
      at += static_cast<size_t>(snprintf(text + at, sizeof text - at, i == 0 ? "%02X" : " %02X", bytes[i]));
  }
};

constexpr prop::Mutant perByteReplacement{"gives each byte of an interrupted sequence its own U+FFFD"};
constexpr prop::Mutant latin1Fallback{"reads a byte no sequence holds as the Latin-1 scalar of that number"};
constexpr prop::Mutant overlongNul{"reads the overlong C0 80 as U+0000, as Java's modified UTF-8 does"};
constexpr prop::Mutant boundaryLead{"reads a first byte at a block's last offset as a byte no sequence holds"};
constexpr prop::Mutant boundaryCrossing{
    "reads a sequence of three or four bytes that crosses a block boundary as ill-formed"};
constexpr prop::Mutant countsUtf16{"has utf8_count count a four-byte scalar twice, as UTF-16 does"};
constexpr prop::Mutant leaksString{"leaks the cell of every string it makes"};

size_t decodePerByte(const unsigned char *p, size_t n, uint32_t *out) {
  size_t count = 0;
  for (size_t i = 0; i < n;) {
    size_t row = utf8model::rowStartedBy(p[i]), read = 1;
    while (row < utf8model::rows && read < table37[row].length && i + read < n &&
           table37[row].bytes[read].holds(p[i + read]))
      ++read;
    if (row < utf8model::rows && read == table37[row].length) {
      utf8model::decode(p + i, read, out + count);
      ++count;
    } else {
      for (size_t k = 0; k < read; ++k) out[count++] = utf8model::replacement;
    }
    i += read;
  }
  return count;
}

size_t asMutantReads(const unsigned char *p, size_t n, unsigned char *out) {
  size_t m = 0;
  for (size_t i = 0; i < n; ++i) {
    unsigned char byte = p[i];
    size_t row = utf8model::rowStartedBy(byte);
    bool stray = row == utf8model::rows && !(byte >= 0x80 && byte <= 0xBF);
    if (stray && prop::planted(latin1Fallback)) {
      m += utf8model::encode(byte, out + m);
    } else if (byte == 0xC0 && i + 1 < n && p[i + 1] == 0x80 && prop::planted(overlongNul)) {
      out[m++] = 0x00;
      ++i;
    } else if (row < utf8model::rows && table37[row].length > 1 && i % block == block - 1 &&
               prop::planted(boundaryLead)) {
      out[m++] = 0xFF;
    } else if (row < utf8model::rows && table37[row].length > 2 && i % block + table37[row].length > block &&
               prop::planted(boundaryCrossing)) {
      out[m++] = 0xFF;
    } else {
      out[m++] = byte;
    }
  }
  return m;
}

struct Decoded {
  unsigned char bytes[decodedRoom];
  size_t length = 0, scalars = 0;
  Decoded(const unsigned char *p, size_t n) {
    uint32_t scalar[longest];
    scalars = utf8model::decode(p, n, scalar);
    for (size_t i = 0; i < scalars; ++i) length += utf8model::encode(scalar[i], bytes + length);
  }
  bool same(const unsigned char *p, size_t n) const { return length == n && memcmp(bytes, p, n) == 0; }
};

bool fromBytesIsTheModel(const unsigned char *p, size_t n) {
  Decoded want(p, n);
  unsigned char read[2 * longest];
  size_t m = asMutantReads(p, n, read);
  prop::Str got(idris_rt_str_from_bytes(reinterpret_cast<const char *>(read), m));
  const char *bytes = got.bytes();
  prop::Str again(idris_rt_str_from_bytes(bytes, got.length()));
  bool same = got.length() == want.length && memcmp(bytes, want.bytes, want.length) == 0;
  bool counted = got.get()->scalars == want.scalars && idris_rt_utf8_count(bytes, got.length()) == want.scalars;
  bool stable = again.length() == got.length() && again.get()->scalars == got.get()->scalars &&
                memcmp(again.bytes(), bytes, got.length()) == 0;
  if (!(same && counted && stable)) {
    prop::explain("input %zuB: %s", n, Hex(p, n).text);
    prop::explain("model %zu scalars: %s", want.scalars, Hex(want.bytes, want.length).text);
    prop::explain("got %llu scalars: %s (count=%zu)", static_cast<unsigned long long>(got.get()->scalars),
                  Hex(bytes, got.length()).text, idris_rt_utf8_count(bytes, got.length()));
  }
  return same && counted && stable;
}

struct ByteSet { unsigned char at[256]; size_t count; };
template <class Pred> constexpr ByteSet collectBytes(Pred pred) {
  ByteSet s{};
  for (unsigned b = 0; b < 256; ++b)
    if (pred(static_cast<unsigned char>(b))) s.at[s.count++] = static_cast<unsigned char>(b);
  return s;
}
constexpr ByteSet leadBytes = collectBytes([](unsigned char b) {
  for (const auto &r : table37) if (r.length > 1 && r.bytes[0].holds(b)) return true;
  return false;
});
constexpr ByteSet continuationBytes = collectBytes([](unsigned char b) {
  for (const auto &r : table37) for (size_t k = 1; k < r.length; ++k) if (r.bytes[k].holds(b)) return true;
  return false;
});
constexpr ByteSet strayBytes = collectBytes([](unsigned char b) {
  for (const auto &r : table37) for (size_t k = 0; k < r.length; ++k) if (r.bytes[k].holds(b)) return false;
  return true;
});

unsigned char oneOf(FuzzedDataProvider &p, const ByteSet &s) {
  return s.at[p.ConsumeIntegralInRange<size_t>(0, s.count - 1)];
}

size_t drawInput(FuzzedDataProvider &p, unsigned char *out) {
  uint64_t mask = prop::swarm(p, 7);
  size_t length = p.ConsumeIntegralInRange<size_t>(0, longest), n = 0;
  while (n < length) {
    unsigned char piece[4];
    size_t k = 1;
    unsigned fam = prop::pick(p, mask);
    switch (fam) {
    case 0: piece[0] = p.ConsumeIntegralInRange<unsigned char>(0x20, 0x7E); break;
    case 1: case 2: case 3: k = utf8model::encode(utf8model::scalarOfLength(p, fam + 1), piece); break;
    case 4: piece[0] = oneOf(p, continuationBytes); break;
    case 5: piece[0] = oneOf(p, leadBytes); break;
    default: piece[0] = oneOf(p, strayBytes); break;
    }
    size_t take = k < length - n ? k : length - n;
    memcpy(out + n, piece, take);
    n += take;
  }
  return n;
}

size_t drawWellFormed(FuzzedDataProvider &p, unsigned char *out, size_t &scalars) {
  size_t length = p.ConsumeIntegralInRange<size_t>(0, longest), n = 0;
  scalars = 0;
  while (n < length) {
    const auto &row = table37[p.ConsumeIntegralInRange<size_t>(0, utf8model::rows - 1)];
    unsigned char scalar[4];
    size_t k = utf8model::encode(p.ConsumeIntegralInRange<uint32_t>(row.first, row.last), scalar);
    if (k > length - n) break;
    memcpy(out + n, scalar, k);
    n += k;
    ++scalars;
  }
  return n;
}

constexpr size_t firstOffset = block - 4, offsets = block - firstOffset + 1;
constexpr uint64_t rowInputs(const utf8model::Row &r) {
  uint64_t choices = 1;
  for (size_t k = 0; k < r.length; ++k) choices *= 4;
  return choices * r.length * offsets;
}
constexpr uint64_t tableInputs() {
  uint64_t count = 0;
  for (const auto &r : table37) count += rowInputs(r);
  return count;
}

template <typename Make> bool oneOwnedResult(const char *op, Make make) {
  uint64_t before = prop::held();
  const idris_rt_str *s = make();
  uint32_t count = s->header.count;
  uint64_t made = prop::held() - before;
  bool owned = s->bytes == 0 ? (count == 0 && made == 0) : (count == 1 && made == 1), empty = s->bytes == 0;
  prop_drop_cell(s);
  bool released = prop::held() == before && !(!empty && prop::planted(leaksString));
  if (!(owned && released))
    prop::explain("%s: count %u, made %llu, %s", op, count, static_cast<unsigned long long>(made),
                  released ? "released" : "leaked");
  return owned && released;
}

} // namespace

static int properties(int argc, char **argv) {
  prop::Run run(argc, argv);

  run.box("box: the model gives the Standard's example its U+FFFDs", 1, perByteReplacement, [](uint64_t) {
    static constexpr unsigned char in[] = {0x61, 0xF1, 0x80, 0x80, 0xE1, 0x80, 0xC2, 0x62, 0x80, 0x63, 0x80, 0xBF, 0x64};
    static constexpr uint32_t out[] = {0x61, 0xFFFD, 0xFFFD, 0xFFFD, 0x62, 0xFFFD, 0x63, 0xFFFD, 0xFFFD, 0x64};
    uint32_t got[sizeof in];
    size_t count = prop::planted(perByteReplacement) ? decodePerByte(in, sizeof in, got)
                                                     : utf8model::decode(in, sizeof in, got);
    return count == sizeof out / sizeof out[0] && memcmp(got, out, sizeof out) == 0;
  });

  run.property("from_bytes: Table 3-7's scalars, one U+FFFD per maximal subpart", latin1Fallback,
               [](FuzzedDataProvider &p) {
                 unsigned char input[longest];
                 size_t n = drawInput(p, input);
                 return fromBytesIsTheModel(input, n);
               });

  run.box("box: every byte string of at most 2 bytes", 1 + 256 + 256 * 256, overlongNul, [](uint64_t index) {
    unsigned char input[2];
    size_t n = 0;
    for (; index > 0; index = (index - 1) / 256) input[n++] = static_cast<unsigned char>((index - 1) % 256);
    return fromBytesIsTheModel(input, n);
  });

  run.box("box: every byte pair across a 64-byte block boundary", 3 * 256 * 256, boundaryLead, [](uint64_t index) {
    unsigned char input[runLength];
    memset(input, 'x', sizeof input);
    size_t at = block - 2 + index / (256 * 256);
    input[at] = static_cast<unsigned char>(index / 256 % 256);
    input[at + 1] = static_cast<unsigned char>(index % 256);
    return fromBytesIsTheModel(input, sizeof input);
  });

  run.box("box: every row of Table 3-7 and its truncations around a block boundary", tableInputs(), boundaryCrossing,
          [](uint64_t index) {
            size_t row = 0;
            for (; index >= rowInputs(table37[row]); ++row) index -= rowInputs(table37[row]);
            const auto &r = table37[row];
            size_t at = firstOffset + index % offsets;
            index /= offsets;
            size_t length = 1 + index % r.length;
            index /= r.length;
            unsigned char input[runLength];
            memset(input, 'x', sizeof input);
            for (size_t k = 0; k < length; ++k, index /= 4) {
              const auto &rng = r.bytes[k];
              const unsigned char edges[4] = {static_cast<unsigned char>(rng.low - 1), rng.low,
                                              rng.high, static_cast<unsigned char>(rng.high + 1)};
              input[at + k] = edges[index % 4];
            }
            return fromBytesIsTheModel(input, sizeof input);
          });

  run.property("from_utf8, utf8_count: well-formed bytes as they are, counted", countsUtf16,
               [](FuzzedDataProvider &p) {
                 unsigned char input[longest];
                 size_t scalars = 0, n = drawWellFormed(p, input, scalars);
                 const char *bytes = reinterpret_cast<const char *>(input);
                 prop::Str s(idris_rt_str_from_utf8(bytes, n));
                 size_t counted = idris_rt_utf8_count(bytes, n);
                 if (prop::planted(countsUtf16))
                   for (size_t k = 0; k < n; ++k) counted += input[k] >= 0xF0;
                 bool holds = s.length() == n && memcmp(s.bytes(), input, n) == 0 &&
                              s.get()->scalars == scalars && counted == scalars;
                 if (!holds)
                   prop::explain("%zu scalars (%s), got %llu, count %zu", scalars, Hex(input, n).text,
                                 static_cast<unsigned long long>(s.get()->scalars), counted);
                 return holds;
               });

  run.property("every operation borrows its argument and returns one owned result", leaksString,
               [](FuzzedDataProvider &p) {
                 unsigned char any[longest], wf[longest];
                 size_t scalars = 0, n = drawInput(p, any), m = drawWellFormed(p, wf, scalars);
                 return oneOwnedResult("from_bytes", [&] {
                          return idris_rt_str_from_bytes(reinterpret_cast<const char *>(any), n);
                        }) &&
                        oneOwnedResult("from_utf8", [&] {
                          return idris_rt_str_from_utf8(reinterpret_cast<const char *>(wf), m);
                        }) &&
                        oneOwnedResult("from_bytes(null, 0)", [&] { return idris_rt_str_from_bytes(nullptr, 0); }) &&
                        oneOwnedResult("from_utf8(null, 0)", [&] { return idris_rt_str_from_utf8(nullptr, 0); }) &&
                        idris_rt_utf8_count(nullptr, 0) == 0;
               });

  return run.finish();
}

int main(int argc, char **argv) { return prop::onRuntime(argc, argv, "utf8", properties); }