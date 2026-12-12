// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Lean C++26 property-based, swarm-testing, exhaustive-box, and planted-mutant harness.
#pragma once

#include <fuzzer/FuzzedDataProvider.h>

#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

namespace prop {

// Maximum entropy bytes fed to each randomized case.
inline constexpr size_t caseBytes = 1024;

// A planted fault named by a property or box, verified killed under --mutants.
struct Mutant {
  const char *description;
};

// A named partition of cases for coverage reporting.
struct Classes {
  size_t count;
  const char *(*name)(size_t);
};

struct Class {
  const Classes *classes;
  unsigned index;
};

template <const auto &Array>
constexpr Classes classesOf() {
  return {sizeof(Array) / sizeof(Array[0]), [](size_t i) -> const char * { return Array[i]; }};
}

template <const auto &Array, auto Member>
constexpr Classes classesOf() {
  return {sizeof(Array) / sizeof(Array[0]),
          [](size_t i) -> const char * { return Array[i].*Member; }};
}

namespace detail {

inline const Mutant *activeMutant = nullptr;

inline constexpr size_t maxExplainLines = 32;
inline constexpr size_t maxExplainCols = 256;

struct ExplainLog {
  char lines[maxExplainLines][maxExplainCols];
  size_t count = 0;

  void clear() { count = 0; }

  void addV(const char *fmt, va_list args) {
    if (count >= maxExplainLines)
      return;
    vsnprintf(lines[count], maxExplainCols, fmt, args);
    ++count;
  }

  void dump() const {
    for (size_t i = 0; i < count; ++i)
      fprintf(stderr, "  %s\n", lines[i]);
  }
};

inline ExplainLog explainLog;

// Deterministic SplitMix64 generator for reproducible case byte streams.
inline uint64_t splitmix64(uint64_t &state) {
  uint64_t z = (state += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

inline uint64_t freshSeed() {
  uint64_t s = 0;
  FILE *f = fopen("/dev/urandom", "rb");
  if (f != nullptr) {
    if (fread(&s, sizeof s, 1, f) != 1)
      s = 0;
    fclose(f);
  }
  if (s == 0) {
    struct timespec ts {};
    clock_gettime(CLOCK_REALTIME, &ts);
    s = static_cast<uint64_t>(ts.tv_nsec) ^
        (static_cast<uint64_t>(ts.tv_sec) << 21) ^
        static_cast<uint64_t>(getpid());
    s = splitmix64(s);
  }
  return s;
}

inline void fillBytes(uint8_t *out, size_t n, uint64_t state) {
  size_t i = 0;
  while (i + 8 <= n) {
    uint64_t w = splitmix64(state);
    memcpy(out + i, &w, 8);
    i += 8;
  }
  if (i < n) {
    uint64_t w = splitmix64(state);
    memcpy(out + i, &w, n - i);
  }
}

} // namespace detail

inline bool planted(const Mutant &m) { return detail::activeMutant == &m; }

[[gnu::format(printf, 1, 2)]] inline void explain(const char *fmt, ...) {
  if (detail::activeMutant != nullptr)
    return;
  va_list args;
  va_start(args, fmt);
  detail::explainLog.addV(fmt, args);
  va_end(args);
}

// Per-property class distribution tally.
class Tally {
public:
  static constexpr size_t maxTables = 8;
  static constexpr size_t maxEntries = 32;

  void classify(Class c) {
    if (c.classes == nullptr || c.index >= c.classes->count || c.index >= maxEntries)
      return;
    for (size_t i = 0; i < tableCount_; ++i) {
      if (tables_[i].classes == c.classes) {
        ++tables_[i].counts[c.index];
        return;
      }
    }
    if (tableCount_ < maxTables) {
      Table &t = tables_[tableCount_++];
      t.classes = c.classes;
      memset(t.counts, 0, sizeof t.counts);
      t.counts[c.index] = 1;
    }
  }

  void writeReport(FILE *out, const char *name) const {
    if (out == nullptr || tableCount_ == 0)
      return;
    fprintf(out, "%s:\n", name);
    for (size_t i = 0; i < tableCount_; ++i) {
      const Table &t = tables_[i];
      uint64_t total = 0;
      for (size_t k = 0; k < t.classes->count && k < maxEntries; ++k)
        total += t.counts[k];
      for (size_t k = 0; k < t.classes->count && k < maxEntries; ++k) {
        double pct = total > 0 ? 100.0 * static_cast<double>(t.counts[k]) / static_cast<double>(total) : 0.0;
        fprintf(out, "  %s: %llu (%.1f%%)\n", t.classes->name(k),
                static_cast<unsigned long long>(t.counts[k]), pct);
      }
    }
  }

private:
  struct Table {
    const Classes *classes = nullptr;
    uint64_t counts[maxEntries] = {};
  };
  Table tables_[maxTables];
  size_t tableCount_ = 0;
};

// Swarm testing: draw a non-empty subset bitmask over [0, families).
// Non-empty by construction, eliminating the zero-weight trap.
inline uint64_t swarm(FuzzedDataProvider &p, unsigned families) {
  if (families <= 1)
    return 1;
  uint64_t full = families >= 64 ? ~uint64_t{0} : (uint64_t{1} << families) - 1;
  return p.ConsumeIntegralInRange<uint64_t>(1, full);
}

// Pick uniformly among the set bits of a non-empty swarm mask.
inline unsigned pick(FuzzedDataProvider &p, uint64_t mask) {
  unsigned count = static_cast<unsigned>(__builtin_popcountll(mask));
  unsigned target = p.ConsumeIntegralInRange<unsigned>(0, count - 1);
  for (unsigned i = 0; i < target; ++i)
    mask &= mask - 1;
  return static_cast<unsigned>(__builtin_ctzll(mask));
}

class Run {
public:
  Run(int argc, char **argv) {
    bool hasSeed = false;
    for (int i = 1; i < argc; ++i) {
      if (strcmp(argv[i], "--cases") == 0 && i + 1 < argc) {
        cases_ = strtoull(argv[++i], nullptr, 10);
      } else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
        seed_ = strtoull(argv[++i], nullptr, 0);
        hasSeed = true;
      } else if (strcmp(argv[i], "--mutants") == 0) {
        mutantsMode_ = true;
      } else if (strcmp(argv[i], "--report") == 0 && i + 1 < argc) {
        reportPath_ = argv[++i];
      }
    }
    if (!hasSeed)
      seed_ = detail::freshSeed();
    if (!mutantsMode_ && reportPath_ != nullptr)
      report_ = fopen(reportPath_, "w");
  }

  ~Run() {
    if (report_ != nullptr)
      fclose(report_);
  }
  Run(const Run &) = delete;
  Run &operator=(const Run &) = delete;

  template <typename Fn>
  void property(const char *name, const Mutant &mutant, Fn &&fn) {
    uint64_t index = checkIndex_++;
    if (mutantsMode_) {
      runPropertyMutant(name, mutant, index, fn);
      return;
    }
    Tally tally;
    uint8_t buf[caseBytes];
    bool ok = true;
    for (uint64_t c = 0; c < cases_; ++c) {
      detail::explainLog.clear();
      // Vary case buffer sizes to probe small inputs and full-width cases alike.
      size_t len = (c % 4 == 0) ? 64u : (c % 4 == 1 ? 256u : caseBytes);
      uint64_t state = seed_ ^ (index * 0x9E3779B97F4A7C15ULL) ^ (c * 0xBF58476D1CE4E5B9ULL);
      detail::fillBytes(buf, len, state);
      FuzzedDataProvider provider(buf, len);
      if (!fn(provider, tally)) {
        fprintf(stderr, "FAIL: %s (seed=0x%llx case=%llu)\n", name,
                static_cast<unsigned long long>(seed_), static_cast<unsigned long long>(c));
        detail::explainLog.dump();
        ok = false;
        ++failures_;
        break;
      }
    }
    if (ok) {
      printf("%s: ok\n", name);
      fflush(stdout);
    }
    tally.writeReport(report_, name);
  }

  template <typename Fn>
  void box(const char *name, uint64_t count, const Mutant &mutant, Fn &&fn) {
    (void)checkIndex_++;
    if (mutantsMode_) {
      runBoxMutant(name, count, mutant, fn);
      return;
    }
    bool ok = true;
    for (uint64_t i = 0; i < count; ++i) {
      detail::explainLog.clear();
      if (!fn(i)) {
        fprintf(stderr, "FAIL: %s (box index=%llu of %llu)\n", name,
                static_cast<unsigned long long>(i), static_cast<unsigned long long>(count));
        detail::explainLog.dump();
        ok = false;
        ++failures_;
        break;
      }
    }
    if (ok) {
      printf("%s: ok\n", name);
      fflush(stdout);
    }
  }

  int finish() {
    if (mutantsMode_) {
      if (uncaughtMutants_ == 0) {
        printf("mutants: each caught\n");
        fflush(stdout);
        return 0;
      }
      fprintf(stderr, "mutants: %llu of %llu survived\n",
              static_cast<unsigned long long>(uncaughtMutants_),
              static_cast<unsigned long long>(totalMutants_));
      return 1;
    }
    fflush(stdout);
    return failures_ == 0 ? 0 : 1;
  }

private:
  template <typename Fn>
  void runPropertyMutant(const char *name, const Mutant &mutant, uint64_t index, Fn &&fn) {
    ++totalMutants_;
    detail::activeMutant = &mutant;
    Tally unused;
    uint8_t buf[caseBytes];
    bool caught = false;
    for (uint64_t c = 0; c < cases_; ++c) {
      size_t len = (c % 4 == 0) ? 64u : (c % 4 == 1 ? 256u : caseBytes);
      uint64_t state = seed_ ^ (index * 0x9E3779B97F4A7C15ULL) ^ (c * 0xBF58476D1CE4E5B9ULL);
      detail::fillBytes(buf, len, state);
      FuzzedDataProvider provider(buf, len);
      if (!fn(provider, unused)) {
        caught = true;
        break;
      }
    }
    detail::activeMutant = nullptr;
    if (!caught) {
      ++uncaughtMutants_;
      fprintf(stderr, "SURVIVED MUTANT in \"%s\": %s (seed=0x%llx)\n", name, mutant.description,
              static_cast<unsigned long long>(seed_));
    }
  }

  template <typename Fn>
  void runBoxMutant(const char *name, uint64_t count, const Mutant &mutant, Fn &&fn) {
    ++totalMutants_;
    detail::activeMutant = &mutant;
    bool caught = false;
    for (uint64_t i = 0; i < count; ++i) {
      if (!fn(i)) {
        caught = true;
        break;
      }
    }
    detail::activeMutant = nullptr;
    if (!caught) {
      ++uncaughtMutants_;
      fprintf(stderr, "SURVIVED MUTANT in \"%s\": %s\n", name, mutant.description);
    }
  }

  uint64_t cases_ = 1000;
  uint64_t seed_ = 0;
  uint64_t checkIndex_ = 0;
  uint64_t failures_ = 0;
  uint64_t totalMutants_ = 0;
  uint64_t uncaughtMutants_ = 0;
  bool mutantsMode_ = false;
  const char *reportPath_ = nullptr;
  FILE *report_ = nullptr;
};

} // namespace prop
