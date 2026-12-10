// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The stack a program can take: its final module's calls, as the module's
// one walk read them (Globals), checked, then weighed by the frames code
// generation reports.

#include "idr/Driver/StackBound.h"

#include "idr/Driver/Runtime.h"
#include "idr/Support/Footprint.h"
#include "idr/Support/Match.h"

#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/Location.h"

#include "llvm/CodeGen/TargetFrameLowering.h"
#include "llvm/CodeGen/TargetSubtargetInfo.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DiagnosticInfo.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Metadata.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/Casting.h"
#include "llvm/Support/ErrorHandling.h"
#include "llvm/Target/TargetMachine.h"

#include <algorithm>
#include <cstdlib>
#include <optional>
#include <span>
#include <utility>

// The bytes a leaf may use below its stack pointer without moving it, the
// target's ABI (CMakeLists.txt's entry): code generation reports a frame
// without them, and one leaf at the bottom of the deepest path may use them.
#ifndef IDRIS_LLVM_RED_ZONE_BYTES
#error "the target entry gives its red zone (IDRIS_LLVM_RED_ZONE_BYTES)"
#endif

using namespace idr::driver::stack;

namespace {

// What the prepared runtime records of its native half, each a named node
// of the bitcode: the deepest path from each function its C ABI exports,
// each a pair of the function itself and its bytes; its largest frame; its
// fault handler's deepest path. A pair names its function by reference,
// which linking maps to the program's own function, or to nothing where
// the program links none, and the optimizer keeps as the function's.
constexpr llvm::StringLiteral recordedPaths = "idris.rt.stack";
constexpr llvm::StringLiteral recordedFrame = "idris.rt.frame";
constexpr llvm::StringLiteral recordedSignal = "idris.rt.signal";

// The metadata kind of the stamp an ask puts on a function, its id among
// the graph's: LLVM registers a kind by this name once per context, and a
// function's bitcode carries its stamp into the context a bin is read in.
constexpr llvm::StringLiteral stampKind = "idris.frame";

// Code generation reports each frame it is asked of as a diagnostic, which
// this files under the function's stamp and nobody prints.
class Gatherer final : public llvm::DiagnosticHandler {
public:
  Gatherer(llvm::LLVMContext &context, Frames &frames)
      : kind(context.getMDKindID(stampKind)), frames(frames) {}

  bool handleDiagnostics(const llvm::DiagnosticInfo &info) override {
    if (const auto *size = llvm::dyn_cast<llvm::DiagnosticInfoStackSize>(&info)) {
      frames.add(Graph::stampOf(size->getFunction(), kind), size->getStackSize());
      return true;
    }
    return false;
  }

private:
  unsigned kind;
  Frames &frames;
};

// A function whose body the module's code generation compiles and whose
// stack this graph weighs: a definition, not the prepared runtime's body
// available here to inline, which links to its native half, and not
// outside code. snmalloc is outside code as GMP is, header-only so its
// definitions stand in the runtime's module: its stack is the outside
// margin's, measured per target. Its slow paths call in cycles (an
// allocator is made once, its message queue drains) whose bounds are
// its own guards', which no call graph states.
bool compiled(const llvm::Function &function) {
  return !function.isDeclaration() && !function.hasAvailableExternallyLinkage() &&
         !idr::driver::plays(function, idr::driver::Role::Outside);
}

using Component = idr::Partition<FunctionTag>::Component;

// The callees `node`, the function `f`, calls in the module by `call`: its
// row's first `grows` callees, or the rest.
idr::IdRange<FunctionId> callees(const idr::Csr<FunctionTag> &calls, const Graph::Node &node,
                                 FunctionId f, Call call) {
  std::span<const std::uint32_t> row = calls.rows(idr::Forward{}).row(f.index());
  return idr::IdRange<FunctionId>(call == Call::Grows ? row.first(node.grows)
                                                      : row.subspan(node.grows));
}

// A recorded integer, read off its operand.
std::uint64_t integerOf(const llvm::MDOperand &operand) {
  return llvm::mdconst::extract<llvm::ConstantInt>(operand)->getZExtValue();
}

// The one value of a recorded tuple, read once and erased, or 0 where
// nothing was recorded: the runtime's own module, before it records.
std::uint64_t takeRecorded(llvm::Module &module, llvm::StringRef name) {
  llvm::NamedMDNode *node = module.getNamedMetadata(name);
  if (node == nullptr)
    return 0;
  std::uint64_t value = integerOf(node->getOperand(0)->getOperand(0));
  module.eraseNamedMetadata(node);
  return value;
}

} // namespace

std::unique_ptr<llvm::DiagnosticHandler> idr::driver::stack::gather(llvm::LLVMContext &context,
                                                                   Frames &frames) {
  return std::make_unique<Gatherer>(context, frames);
}

FunctionId Graph::stampOf(const llvm::Function &function, unsigned kind) {
  const llvm::MDNode *stamped = function.getMetadata(kind);
  // Essential: code generation reports the frame of a function asked
  // alone, and the ask stamps every function it asks.
  if (stamped == nullptr)
    llvm::reportFatalInternalError("code generation reported the frame of " + function.getName() +
                                   ", which no ask stamped");
  return FunctionId(static_cast<std::uint32_t>(integerOf(stamped->getOperand(0))));
}

void Graph::askOf(llvm::Function &function, FunctionId f) const {
  llvm::LLVMContext &context = function.getContext();
  llvm::Constant *id = llvm::ConstantInt::get(llvm::Type::getInt32Ty(context), f.index());
  function.setMetadata(stamp, llvm::MDNode::get(context, {llvm::ConstantAsMetadata::get(id)}));
  function.addFnAttr("warn-stack-size", "0");
}

mlir::FailureOr<Graph> Graph::of(llvm::Module &module, const target::Globals &globals,
                                 mlir::MLIRContext &context) {
  mlir::Location at = mlir::UnknownLoc::get(&context);
  // The recorded paths, by the place of each function the program linked.
  idr::footprint::Vector<std::uint64_t> outside(globals.size(), 0);
  if (llvm::NamedMDNode *paths = module.getNamedMetadata(recordedPaths)) {
    for (const llvm::MDNode *path : paths->operands())
      if (auto *function = llvm::mdconst::dyn_extract_or_null<llvm::Function>(path->getOperand(0)))
        outside[globals.placeOf(*function)] = integerOf(path->getOperand(1));
    module.eraseNamedMetadata(paths);
  }
  std::uint64_t outsideFrame = takeRecorded(module, recordedFrame);
  std::uint64_t outsideSignal = takeRecorded(module, recordedSignal);

  // Every compiled function, numbered once in the module's order, which is
  // the order of the functions' places among the globals the one walk
  // numbered; and each place's id, where it is a compiled function, so a
  // callee the walk read by its place is found by it.
  idr::footprint::Vector<unsigned> compiledPlaces;
  for (unsigned place = 0; place < globals.size(); ++place)
    if (const auto *function = llvm::dyn_cast<llvm::Function>(&globals.value(place));
        function && compiled(*function))
      compiledPlaces.push_back(place);
  idr::Count<FunctionId> count(static_cast<std::uint32_t>(compiledPlaces.size()));
  idr::IndexVector<FunctionId, Node> nodes(count, [&](FunctionId f) {
    auto *function = llvm::cast<llvm::Function>(&globals.value(compiledPlaces[f.index()]));
    return Node{function, plays(*function, Role::Handler) ? Runs::OnSignalStack : Runs::OnStack};
  });
  idr::footprint::Vector<std::optional<FunctionId>> idAt(globals.size());
  idr::footprint::Vector<FunctionId> addressed;
  for (FunctionId f : count.ids()) {
    idAt[compiledPlaces[f.index()]] = f;
    if (nodes[f].function->hasAddressTaken())
      addressed.push_back(f);
  }

  // Each function's row: the callees its calls grow the stack by, then
  // those it tail-calls, read off the calls the walk recorded, gathered for
  // one function at a time.
  idr::CsrBuilder<FunctionTag> rows(count);
  idr::footprint::Vector<FunctionId> growing, tail;
  for (FunctionId f : count.ids()) {
    Node &node = nodes[f];
    const target::Globals::Held &held = globals.held(compiledPlaces[f.index()]);
    // A frame of a size known only at run time is one code generation
    // cannot report, so no bound holds over it.
    if (held.frame == target::Globals::Frame::RunTimeSized)
      return mlir::emitError(at) << "@" << node.function->getName()
                                 << " has a frame whose size is known only at run time, so "
                                    "the program's stack has no bound";
    growing.clear();
    tail.clear();
    for (const target::Globals::Site &site : held.calls) {
      idr::footprint::Vector<FunctionId> &into = site.call == Call::Grows ? growing : tail;
      idr::match(
          site.callee,
          [&](unsigned place) {
            if (std::optional<FunctionId> callee = idAt[place]) {
              into.push_back(*callee);
              return;
            }
            std::uint64_t path = outside[place];
            std::uint64_t &deepest =
                site.call == Call::MustTail ? node.outsideTail : node.outsideGrows;
            deepest = std::max(deepest, path);
          },
          // A call through a pointer may reach any function whose address
          // the module takes and whose type the call's is.
          [&](llvm::FunctionType *type) {
            for (FunctionId candidate : addressed)
              if (nodes[candidate].function->getFunctionType() == type)
                into.push_back(candidate);
          });
    }
    node.grows = static_cast<std::uint32_t>(growing.size());
    for (FunctionId callee : growing)
      rows.edge(f, callee);
    for (FunctionId callee : tail)
      rows.edge(f, callee);
  }
  idr::Csr<FunctionTag> calls = std::move(rows).finish();
  idr::Partition<FunctionTag> components = idr::components(calls);

  // Recursion on a cycle of calls lives on frame stacks, so a cycle the
  // final module still has is tail calls alone; any other call on one is
  // the compiler's bug, and the stack would have no bound.
  for (Component c : components.size().ids()) {
    if (!components.cyclic(c))
      continue;
    for (FunctionId member : components.members(c))
      for (FunctionId callee : callees(calls, nodes[member], member, Call::Grows))
        if (components.componentOf(callee) == c)
          return mlir::emitError(at) << "@" << nodes[member].function->getName() << " calls @"
                                     << nodes[callee].function->getName()
                                     << " on a cycle of calls with no musttail call, so the "
                                        "program's stack has no bound";
  }
  return Graph(std::move(nodes), std::move(calls), std::move(components),
               module.getContext().getMDKindID(stampKind), outsideFrame, outsideSignal);
}

Graph::Graph(idr::IndexVector<FunctionId, Node> nodes, idr::Csr<FunctionTag> calls,
             idr::Partition<FunctionTag> components, unsigned stamp, std::uint64_t outsideFrame,
             std::uint64_t outsideSignal)
    : nodes(std::move(nodes)), calls(std::move(calls)), components(std::move(components)),
      stamp(stamp), outsideFrame(outsideFrame), outsideSignal(outsideSignal) {}

namespace {

// A function's frame: what code generation reported, and the slot below it
// the target's call leaves, its return address where the call pushes one.
std::uint64_t frameOf(const llvm::Function &function, std::uint64_t reported,
                      const llvm::TargetMachine &machine) {
  const llvm::TargetFrameLowering *lowering =
      machine.getSubtargetImpl(function)->getFrameLowering();
  return reported + static_cast<std::uint64_t>(std::abs(lowering->getOffsetOfLocalArea()));
}

} // namespace

struct Graph::Weighed {
  idr::IndexVector<FunctionId, std::uint64_t> frame;
  idr::IndexVector<Component, std::uint64_t> path;
};

// The deepest path from each component, callees first: a component is one
// weight, since a tail call within it replaces a frame by another of it,
// and every member reaches every other; a call that grows stacks the
// callee's path on the caller's frame, a tail call replaces the frame. A
// callee outside the component was weighed before it: the partition's
// components come callees first.
Graph::Weighed Graph::weigh(const Frames &frames, const llvm::TargetMachine &machine) const {
  Weighed weighed{idr::IndexVector<FunctionId, std::uint64_t>(
                      nodes.size(),
                      [&](FunctionId f) {
                        return frameOf(*nodes[f].function, frames.of(f), machine);
                      }),
                  idr::IndexVector<Component, std::uint64_t>(components.size())};
  for (Component c : components.size().ids()) {
    std::uint64_t heaviest = 0;
    for (FunctionId member : components.members(c)) {
      const Node &node = nodes[member];
      std::uint64_t frame = weighed.frame[member];
      std::uint64_t path = std::max({frame, frame + node.outsideGrows, node.outsideTail});
      for (FunctionId callee : callees(calls, node, member, Call::Grows))
        if (Component below = components.componentOf(callee); below != c)
          path = std::max(path, frame + weighed.path[below]);
      for (FunctionId callee : callees(calls, node, member, Call::MustTail))
        if (Component below = components.componentOf(callee); below != c)
          path = std::max(path, weighed.path[below]);
      heaviest = std::max(heaviest, path);
    }
    weighed.path[c] = heaviest;
  }
  return weighed;
}

// The deepest path from any function, the largest frame and the fault
// handler's deepest path. What the runtime recorded of its native half
// holds its red zone already; the module's own paths take it once, at the
// bottom.
Need Graph::needOf(const Weighed &weighed) const {
  std::uint64_t stack = 0, frame = 0, handler = 0;
  for (FunctionId f : nodes.size().ids()) {
    std::uint64_t path = weighed.path[components.componentOf(f)];
    stack = std::max(stack, path);
    frame = std::max(frame, weighed.frame[f]);
    if (nodes[f].runs == Runs::OnSignalStack)
      handler = std::max(handler, path);
  }
  return Need{stack + IDRIS_LLVM_RED_ZONE_BYTES, std::max(frame, outsideFrame),
              std::max(handler + IDRIS_LLVM_RED_ZONE_BYTES, outsideSignal)};
}

Need Graph::need(const Frames &frames, const llvm::TargetMachine &machine) const {
  return needOf(weigh(frames, machine));
}

void Graph::record(llvm::Module &runtime, const Frames &frames,
                   const llvm::TargetMachine &machine) const {
  Weighed weighed = weigh(frames, machine);
  Need need = needOf(weighed);
  llvm::LLVMContext &context = runtime.getContext();
  auto integer = [&](std::uint64_t value) {
    return llvm::ConstantAsMetadata::get(
        llvm::ConstantInt::get(llvm::Type::getInt64Ty(context), value));
  };
  llvm::NamedMDNode *paths = runtime.getOrInsertNamedMetadata(recordedPaths);
  for (FunctionId f : nodes.size().ids()) {
    llvm::Function *function = nodes[f].function;
    if (function->hasLocalLinkage())
      continue;
    paths->addOperand(llvm::MDNode::get(
        context, {llvm::ConstantAsMetadata::get(function),
                  integer(weighed.path[components.componentOf(f)])}));
  }
  runtime.getOrInsertNamedMetadata(recordedFrame)
      ->addOperand(llvm::MDNode::get(context, {integer(need.frame)}));
  runtime.getOrInsertNamedMetadata(recordedSignal)
      ->addOperand(llvm::MDNode::get(context, {integer(need.signal)}));
}
