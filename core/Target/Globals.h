// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The optimized module's globals, read once (Globals.cpp) for every reader
// after the optimizer: the partition, the bins it splits out, and the
// stack's graph.
#ifndef IDR_TARGET_GLOBALS_H
#define IDR_TARGET_GLOBALS_H

#include "idr/Support/Match.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalAlias.h"
#include "llvm/IR/GlobalIFunc.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/Support/ErrorHandling.h"

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace llvm {
class FunctionType;
class Module;
} // namespace llvm

namespace idr::target {

// `cases` called with `value` as the one kind of global LLVM makes it: a
// function, a variable, an alias or an ifunc, read off LLVM's value kind.
// Every reader of a global by its kind asks here, with a case for each of
// the four, so one that forgets a kind does not compile.
template <class... Fs>
decltype(auto) byGlobalKind(llvm::GlobalValue &value, Fs &&...fs) {
  Cases<std::remove_cvref_t<Fs>...> cases{std::forward<Fs>(fs)...};
  switch (value.getValueID()) {
  case llvm::Value::FunctionVal:
    return cases(*llvm::cast<llvm::Function>(&value));
  case llvm::Value::GlobalVariableVal:
    return cases(*llvm::cast<llvm::GlobalVariable>(&value));
  case llvm::Value::GlobalAliasVal:
    return cases(*llvm::cast<llvm::GlobalAlias>(&value));
  case llvm::Value::GlobalIFuncVal:
    return cases(*llvm::cast<llvm::GlobalIFunc>(&value));
  default:
    llvm_unreachable("a global value is a function, a variable, an alias or an ifunc");
  }
}

// Whether a call grows the stack by its caller's frame, or replaces it:
// musttail, whose callee's frame takes its caller's.
enum class Call : std::uint8_t { Grows, MustTail };

// The global values of an optimized module, numbered once by their place in
// the module's lists (functions, variables, aliases, ifuncs, each in module
// order), each with what one walk of the module read of what it holds, for
// every reader after the optimizer: the partition (what each names, a
// function's musttail callees and its size), the bins it splits out (the
// places), and the stack's graph (a function's calls and its frame). LLVM's
// values carry no number of ours, so a value named by address becomes its
// place here, once; a place is `unsigned`, as LLVM numbers a module's
// values when it writes the bitcode a bin is read back from. The places
// hold while the module's lists do: the partition renames and relinks
// symbols, which moves none, and `split` reads them before it moves any.
class Globals {
public:
  // A call of a function's body: of the global at a place, directly, or
  // through a pointer, by the call's type. A call of an intrinsic or of
  // inline assembly is none: it runs no frame of the module's.
  struct Site {
    std::variant<unsigned, llvm::FunctionType *> callee;
    Call call;
  };

  // A frame sized at compile time, or one an alloca sizes at run time.
  enum class Frame : std::uint8_t { Static, RunTimeSized };

  struct Held {
    // The places its body, operands (personality, prefix, prologue),
    // initializer, aliasee or resolver name, through every constant
    // expression and aggregate, each constant read once.
    llvm::SmallVector<unsigned, 4> refs;
    // A function's: its calls in its instructions' order, its frame, and
    // its instructions.
    llvm::SmallVector<Site, 2> calls;
    Frame frame = Frame::Static;
    std::uint64_t instructions = 0;
  };

  // One walk of `module`: every instruction of every function and every
  // constant of every global, once.
  static Globals of(llvm::Module &module);

  unsigned size() const { return static_cast<unsigned>(at.size()); }
  llvm::GlobalValue &value(unsigned place) const { return *at[place]; }
  const Held &held(unsigned place) const { return read[place]; }
  // The place of a global of the module, which the walk numbered.
  unsigned placeOf(const llvm::GlobalValue &value) const;

private:
  std::vector<llvm::GlobalValue *> at;
  llvm::DenseMap<const llvm::GlobalValue *, unsigned> numbered;
  std::vector<Held> read;
};

} // namespace idr::target

#endif // IDR_TARGET_GLOBALS_H
