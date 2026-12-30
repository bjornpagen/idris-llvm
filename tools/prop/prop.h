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

inline constexpr size_t caseBytes = 1024;

struct Mutant {
  const char *description;
};

namespace detail {

inline const Mutant *activeMutant = nullptr;

inline struct {
  char lines[32][256];
  size_t count = 0;
  void clear() { count = 0; }
  void addV(const char *fmt, va_list args) {
    if (count < 32)
      vsnprintf(lines[count++], 256, fmt, args);
  }
  void dump() const {
    for (size_t i = 0; i < count; ++i)
      fprintf(stderr, "  %s\n", lines[i]);
  }
} explainLog;

inline uint64_t splitmix64(uint64_t &state) {
  uint64_t z = (state += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

inline uint64_t freshSeed() {
  uint64_t s = 0;
  if (FILE *f = fopen("/dev/urandom", "rb")) {
    if (fread(&s, sizeof s, 1, f) != 1)
      s = 0;
    fclose(f);
  }
  if (s == 0) {
    struct timespec ts {};
    clock_gettime(CLOCK_REALTIME, &ts);
    s = static_cast<uint64_t>(ts.tv_nsec) ^ (static_cast<uint64_t>(ts.tv_sec) << 21) ^
        static_cast<uint64_t>(getpid());
    s = splitmix64(s);
  }
  return s;
}

inline void fillBytes(uint8_t *out, size_t n, uint64_t state) {
  for (size_t i = 0; i < n; i += 8) {
    uint64_t w = splitmix64(state);
    memcpy(out + i, &w, n - i < 8 ? n - i : 8);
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

// Swarm testing: draw a non-empty subset bitmask over [0, families).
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
      if (strcmp(argv[i], "--cases") == 0 && i + 1 < argc)
        cases_ = strtoull(argv[++i], nullptr, 10);
      else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
        seed_ = strtoull(argv[++i], nullptr, 0);
        hasSeed = true;
      } else if (strcmp(argv[i], "--mutants") == 0)
        mutantsMode_ = true;
      else if (strcmp(argv[i], "--report") == 0 && i + 1 < argc)
        ++i;
    }
    if (!hasSeed)
      seed_ = detail::freshSeed();
  }
  Run(const Run &) = delete;
  Run &operator=(const Run &) = delete;

  template <typename Fn>
  void property(const char *name, const Mutant &mutant, Fn &&fn) {
    uint64_t index = checkIndex_++;
    if (mutantsMode_) {
      ++totalMutants_;
      detail::activeMutant = &mutant;
    }
    uint8_t buf[caseBytes];
    bool failed = false;
    uint64_t failCase = 0;
    for (uint64_t c = 0; c < cases_; ++c) {
      if (!mutantsMode_)
        detail::explainLog.clear();
      size_t len = (c % 4 == 0) ? 64u : (c % 4 == 1 ? 256u : caseBytes);
      detail::fillBytes(buf, len, seed_ ^ (index * 0x9E3779B97F4A7C15ULL) ^ (c * 0xBF58476D1CE4E5B9ULL));
      FuzzedDataProvider provider(buf, len);
      if (!fn(provider)) {
        failed = true;
        failCase = c;
        break;
      }
    }
    detail::activeMutant = nullptr;
    if (mutantsMode_) {
      if (!failed) {
        ++uncaughtMutants_;
        fprintf(stderr, "SURVIVED MUTANT in \"%s\": %s (seed=0x%llx)\n", name, mutant.description,
                static_cast<unsigned long long>(seed_));
      }
      return;
    }
    if (failed) {
      fprintf(stderr, "FAIL: %s (seed=0x%llx case=%llu)\n", name,
              static_cast<unsigned long long>(seed_), static_cast<unsigned long long>(failCase));
      detail::explainLog.dump();
      ++failures_;
    } else {
      printf("%s: ok\n", name);
      fflush(stdout);
    }
  }

  template <typename Fn>
  void box(const char *name, uint64_t count, const Mutant &mutant, Fn &&fn) {
    (void)checkIndex_++;
    if (mutantsMode_) {
      ++totalMutants_;
      detail::activeMutant = &mutant;
    }
    bool failed = false;
    uint64_t failAt = 0;
    for (uint64_t i = 0; i < count; ++i) {
      if (!mutantsMode_)
        detail::explainLog.clear();
      if (!fn(i)) {
        failed = true;
        failAt = i;
        break;
      }
    }
    detail::activeMutant = nullptr;
    if (mutantsMode_) {
      if (!failed) {
        ++uncaughtMutants_;
        fprintf(stderr, "SURVIVED MUTANT in \"%s\": %s\n", name, mutant.description);
      }
      return;
    }
    if (failed) {
      fprintf(stderr, "FAIL: %s (box index=%llu of %llu)\n", name,
              static_cast<unsigned long long>(failAt), static_cast<unsigned long long>(count));
      detail::explainLog.dump();
      ++failures_;
    } else {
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
  uint64_t cases_ = 1000;
  uint64_t seed_ = 0;
  uint64_t checkIndex_ = 0;
  uint64_t failures_ = 0;
  uint64_t totalMutants_ = 0;
  uint64_t uncaughtMutants_ = 0;
  bool mutantsMode_ = false;
};

} // namespace prop