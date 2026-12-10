// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// How a run comes to its outcome, and the report written from it: each
// diagnostic folded into the verdict and the report's fields, each pass's
// statistics and footprint into the report's sums, and the refusals a
// module of the frontend's holds re-emitted as the diagnostics they are.
// idris-mlir writes the report; idris-mlir-opt refuses, before its first
// pass, the module the frontend refused, as idris-mlir does, so both read
// the refusals here; idris-mlir-opt links no driver library, and the
// definitions are inline.
#ifndef IDR_DRIVER_FOLD_H
#define IDR_DRIVER_FOLD_H

#include "idr/Driver/Verdict.h"
#include "idr/IR/IdrDialect.h"
#include "idr/Support/Footprint.h"

// The rules' table: each rule's field in the report.
#include "idr/IR/Generated/Rules.h.inc"

#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/Location.h"
#include "mlir/IR/MLIRContext.h"
#include "mlir/Pass/Pass.h"
#include "mlir/Pass/PassInstrumentation.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Support/LLVM.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/ADT/Twine.h"
#include "llvm/Support/ErrorHandling.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Threading.h"
#include "llvm/Support/ToolOutputFile.h"
#include "llvm/Support/raw_ostream.h"

#include <cstdint>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>

namespace idr::driver {

namespace detail {

// The severity as MLIR's printer writes it.
inline llvm::StringLiteral severityName(mlir::DiagnosticSeverity severity) {
  switch (severity) {
  case mlir::DiagnosticSeverity::Note:
    return "note";
  case mlir::DiagnosticSeverity::Warning:
    return "warning";
  case mlir::DiagnosticSeverity::Error:
    return "error";
  case mlir::DiagnosticSeverity::Remark:
    return "remark";
  }
  llvm_unreachable("every severity has its name");
}

// A diagnostic's fields in the report, `<severity> <rule> <file:line>`: the
// rule it refuses the program by, its case's name in the specification as
// the rules' table writes it (reportFieldOf), and the first file location
// its location holds, each `-` where it has none. No field holds the rule's category: it
// is the specification's, a function of the rule, which a reader joins on
// the rule as refusalHead does. No field names a pass: a handler is
// given the diagnostic alone, and a group MLIR runs in parallel replays its
// diagnostics after the group, so where one is delivered says nothing of
// the pass that emitted it.
inline std::string fieldsOf(mlir::Diagnostic &diagnostic, std::optional<idr::Rule> rule) {
  std::string fields;
  llvm::raw_string_ostream os(fields);
  os << severityName(diagnostic.getSeverity()) << ' '
     << (rule ? idr::reportFieldOf[*rule] : std::string_view("-")) << ' ';
  if (auto file = diagnostic.getLocation()->findInstanceOf<mlir::FileLineColRange>())
    os << file.getFilename().getValue() << ':' << file.getStartLine();
  else
    os << '-';
  return fields;
}

// The report's measures of every run of every pass the manager runs, those
// of its nested and dynamic pipelines included, on MLIR's hooks around each
// run: as it begins, the run's footprint (footprint::Run) and the value of
// each of the pass's statistics; as the pass ends, before the verifier the
// manager runs after it, if it runs one, the most the shared containers held
// for the pass's work, under `<pass>.footprint`; the verifier's run, from
// the hook before it to the hook after it, under `verifier.footprint`; and
// as the run ends each statistic's increase over it, under
// `<pass>.<statistic>`, added into the outcome. So a pass's footprint is its
// own state, and what the verifier holds checking what the pass left is the
// verifier's. No upstream reading of the
// totals fits: MLIR merges the statistics of a pass's copies only where it
// prints them, and the copies its groups and dynamic pipelines run are out
// of reach of its public API, so each run is read as it ends. The runs of
// every copy add into the one sum, the same however many threads they were
// spread over. A pass with no argument has no footprint of its own in the
// report: it is the manager's adaptor that runs a nest of them, whose name
// is a sentence the report's one-word key cannot hold, and what its nest
// holds is each nested pass's own footprint.
//
// The manager calls a run's before- and after-hooks on the one thread that
// runs it, in nesting order, so the runs a thread is inside are a stack of
// that thread's. Which thread runs a pass is known only when it runs, so
// the stack is found by the thread's id; the manager calls every
// instrumentation's hooks under its one lock, so the map needs none of its
// own.
class RunsInstrumentation final : public mlir::PassInstrumentation {
public:
  explicit RunsInstrumentation(Outcome &outcome) : outcome(outcome) {}

  void runBeforePass(mlir::Pass *pass, mlir::Operation *) override {
    Begun begun{footprint::Run::begin(), {}};
    for (const mlir::Pass::Statistic *statistic : pass->getStatistics())
      begun.values.push_back(statistic->getValue());
    runs[llvm::get_threadid()].push_back(std::move(begun));
  }

  // The pass's own work is done: its run ends, and the verifier's begins.
  void runBeforeVerifier(mlir::Pass *pass, mlir::Operation *) override {
    Begun &begun = runs[llvm::get_threadid()].back();
    passEnded(*pass, std::get<footprint::Run>(begun.run).end());
    begun.run = Verifying{footprint::Run::begin()};
  }

  void runAfterVerifier(mlir::Pass *, mlir::Operation *) override {
    Begun &begun = runs[llvm::get_threadid()].back();
    outcome.verifierFootprint(std::get<Verifying>(begun.run).run.end());
    begun.run = Verified{};
  }

  void runAfterPass(mlir::Pass *pass, mlir::Operation *) override { end(*pass); }

  void runAfterPassFailed(mlir::Pass *pass, mlir::Operation *) override { end(*pass); }

private:
  // Where a run under way stands: its pass still running, with the pass's
  // footprint; the verifier running after it, with the verifier's; or the
  // verifier done, each footprint taken.
  struct Verifying {
    footprint::Run run;
  };
  struct Verified {};
  // A run under way: where it stands, and its statistics' values as it
  // began.
  struct Begun {
    std::variant<footprint::Run, Verifying, Verified> run;
    llvm::SmallVector<uint64_t, 4> values;
  };

  void passEnded(mlir::Pass &pass, std::uint64_t bytes) {
    if (!pass.getArgument().empty())
      outcome.footprint(pass, bytes);
  }

  // The run ends: the pass's footprint where no verifier ran after it,
  // and each statistic's increase.
  void end(mlir::Pass &pass) {
    Begun begun = runs[llvm::get_threadid()].pop_back_val();
    if (auto *running = std::get_if<footprint::Run>(&begun.run))
      passEnded(pass, running->end());
    for (auto [position, statistic, value] : llvm::enumerate(pass.getStatistics(), begun.values))
      outcome.counter(pass, static_cast<unsigned>(position), statistic->getValue() - value);
  }

  Outcome &outcome;
  // Each thread's runs, innermost last.
  llvm::DenseMap<std::uint64_t, llvm::SmallVector<Begun, 4>> runs;
};

} // namespace detail

// What a diagnostic makes of the compilation: an error that names a rule
// refuses the program, any other error is the compiler's, and a note,
// warning or remark leaves the verdict as it was, which seeing Accepted,
// the least verdict, does.
inline Verdict verdictOf(mlir::DiagnosticSeverity severity, std::optional<idr::Rule> rule) {
  if (severity != mlir::DiagnosticSeverity::Error)
    return Verdict::Accepted;
  return rule ? Verdict::Refused : Verdict::Internal;
}

// Every diagnostic of `context`, from whichever thread delivers it, into
// `outcome`: the verdict it makes and its fields in the report. The handler
// then passes it on, to the ones registered before it that print it, so it
// is registered after them.
inline void foldDiagnostics(mlir::MLIRContext &context, Outcome &outcome) {
  context.getDiagEngine().registerHandler([&outcome](mlir::Diagnostic &diagnostic) {
    std::optional<idr::Rule> rule = idr::refusalRule(diagnostic);
    outcome.see(verdictOf(diagnostic.getSeverity(), rule));
    outcome.diagnostic(detail::fieldsOf(diagnostic, rule));
    return mlir::failure();
  });
}

// What every pass the manager runs adds to the report, as each of its runs
// ends: its footprint and each statistic's increase, each summed over the
// runs of every copy (RunsInstrumentation).
inline void foldPasses(mlir::PassManager &pm, Outcome &outcome) {
  pm.addInstrumentation(std::make_unique<detail::RunsInstrumentation>(outcome));
}

// The refusals the frontend left in the module in place of a program: one
// idr.refusal op each, at the module's top level, in the order found, its
// site the op's location and its rule a property. Each is emitted as the
// driver's diagnostic, its rule as data: this is their one printer, and
// foldDiagnostics their one fold into the verdict. A module the frontend
// could compile holds a program and no refusal. Failure when the module
// held one, which has then been said.
inline mlir::LogicalResult reemitRefusals(mlir::ModuleOp module) {
  auto refusals = module.getOps<idr::RefusalOp>();
  for (idr::RefusalOp refusal : refusals)
    idr::refuse(refusal.getLoc(), refusal.getRule()) << refusal.getMessage();
  return mlir::failure(!refusals.empty());
}

// The report at `path`, written from `outcome`, kept only once it is
// written whole; why it could not be otherwise, which idris-mlir says as
// its compilation's error, so the compilation keeps nothing.
inline std::error_code writeReport(llvm::StringRef path, const Outcome &outcome) {
  std::error_code error;
  llvm::ToolOutputFile file(path, error, llvm::sys::fs::OF_Text);
  if (error)
    return error;
  outcome.write(file.os());
  file.os().flush();
  if (std::error_code written = file.os().error()) {
    file.os().clear_error();
    return written;
  }
  file.keep();
  return {};
}

} // namespace idr::driver

#endif // IDR_DRIVER_FOLD_H
