// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// What a compilation comes to: its verdict, the one rule every step folds
// into and the exit status is computed from, and the outcome its report is
// written from.
#ifndef IDR_DRIVER_VERDICT_H
#define IDR_DRIVER_VERDICT_H

// The verdicts, each worse than the one before, their names in a report
// (EnumTraits<Verdict>::names) and the status each exits with
// (exitStatus): the specification's closed set, which the harness reads
// too. Every step that fails says why in the compilation's diagnostic
// engine, so a failure is always an error, and the worst seen wins. A
// refusal fails the step that makes it, so no step runs after it and no
// error is its cascade: an internal error beside a refusal is from the same
// step, the compiler's, which must be fixed before the refusal can be
// believed.
#include "idr/IR/Generated/Verdict.h.inc"

#include "mlir/Pass/Pass.h"
#include "mlir/Support/TypeID.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/Twine.h"
#include "llvm/Support/raw_ostream.h"

#include <algorithm>
#include <cstdint>
#include <mutex>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace idr::driver {

// One compilation's outcome, which its diagnostics fold into
// (foldDiagnostics, the one fold of the verdict) and the report is written
// from: the worst verdict seen, each diagnostic's fields in the order the
// handler received them, and each pass statistic's sum. A statistic is
// found by what it measures of which pass: the pass's footprint, or its
// counter at a position among the statistics it registers, which every copy
// of the pass registers in one order; the pass is its type, so the copies a
// manager runs on its threads add into one sum. Its key in the report is
// written once, when it is first counted. The diagnostic handler and the
// pass instrumentation update it from whichever thread they run on, so
// every member is read and written under one lock.
class Outcome {
public:
  void see(Verdict verdict) {
    std::lock_guard<std::mutex> lock(mutex);
    worst = std::max(worst, verdict);
  }

  Verdict verdict() const {
    std::lock_guard<std::mutex> lock(mutex);
    return worst;
  }

  void diagnostic(std::string fields) {
    std::lock_guard<std::mutex> lock(mutex);
    diagnostics.push_back(std::move(fields));
  }

  // Adds `bytes` to `pass`'s footprint, `<pass>.footprint` in the report
  // from its first count on, a count of zero included.
  void footprint(mlir::Pass &pass, uint64_t bytes) {
    std::lock_guard<std::mutex> lock(mutex);
    auto [at, first] = footprints.try_emplace(pass.getTypeID());
    if (first)
      at->second.key = (pass.getArgument() + ".footprint").str();
    at->second.sum += bytes;
  }

  // Adds `bytes` to the verifier's footprint, `verifier.footprint` in the
  // report from its first count on: what the manager's verifier held after
  // each pass it verified.
  void verifierFootprint(uint64_t bytes) {
    std::lock_guard<std::mutex> lock(mutex);
    if (!verifier)
      verifier = Sum{"verifier.footprint", 0};
    verifier->sum += bytes;
  }

  // Adds `by` to `pass`'s statistic at `position`, `<pass>.<statistic>` in
  // the report from its first count on, a count of zero included.
  void counter(mlir::Pass &pass, unsigned position, uint64_t by) {
    std::lock_guard<std::mutex> lock(mutex);
    auto [at, first] = counters.try_emplace({pass.getTypeID(), position});
    if (first) {
      llvm::StringRef name = pass.getArgument().empty() ? pass.getName() : pass.getArgument();
      at->second.key = (name + "." + pass.getStatistics()[position]->getName()).str();
    }
    at->second.sum += by;
  }

  // `verdict: <name>`, then `diagnostic: <fields>` for each diagnostic, then
  // `statistic: <key>=<sum>` for each statistic in the bytewise order of
  // their keys, one per line.
  void write(llvm::raw_ostream &os) const {
    std::lock_guard<std::mutex> lock(mutex);
    os << "verdict: " << spellingOf(worst) << '\n';
    for (const std::string &fields : diagnostics)
      os << "diagnostic: " << fields << '\n';
    std::vector<const Sum *> sums;
    for (const auto &[pass, sum] : footprints)
      sums.push_back(&sum);
    for (const auto &[counted, sum] : counters)
      sums.push_back(&sum);
    if (verifier)
      sums.push_back(&*verifier);
    llvm::sort(sums, [](const Sum *a, const Sum *b) { return a->key < b->key; });
    for (const Sum *sum : sums)
      os << "statistic: " << sum->key << '=' << sum->sum << '\n';
  }

private:
  // A statistic's sum, and its key in the report.
  struct Sum {
    std::string key;
    uint64_t sum = 0;
  };

  mutable std::mutex mutex;
  Verdict worst = Verdict::Accepted;
  std::vector<std::string> diagnostics;
  llvm::DenseMap<mlir::TypeID, Sum> footprints;
  llvm::DenseMap<std::pair<mlir::TypeID, unsigned>, Sum> counters;
  std::optional<Sum> verifier;
};

} // namespace idr::driver

#endif // IDR_DRIVER_VERDICT_H
