// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Whether an upstream driver changed the IR, as its rewriter tells its
// listener: how a pass whose driver reports no change of its own (dialect
// conversion, walkAndApplyPatterns) learns it, so it can say Changed::No
// and keep every analysis. Only what changes the IR counts: a pattern that
// began, ended or failed to match changed nothing by that alone.
#ifndef IDR_SUPPORT_CHANGES_H
#define IDR_SUPPORT_CHANGES_H

#include "idr/Support/Changed.h"

#include "mlir/IR/PatternMatch.h"

namespace idr {

class Changes final : public mlir::RewriterBase::Listener {
public:
  Changed changed() const { return seen; }

private:
  void notifyOperationInserted(mlir::Operation *, mlir::OpBuilder::InsertPoint) override {
    seen = Changed::Yes;
  }
  void notifyBlockInserted(mlir::Block *, mlir::Region *, mlir::Region::iterator) override {
    seen = Changed::Yes;
  }
  void notifyBlockErased(mlir::Block *) override { seen = Changed::Yes; }
  void notifyOperationModified(mlir::Operation *) override { seen = Changed::Yes; }
  // The replacement by an op forwards here, upstream's default.
  using mlir::RewriterBase::Listener::notifyOperationReplaced;
  void notifyOperationReplaced(mlir::Operation *, mlir::ValueRange) override {
    seen = Changed::Yes;
  }
  void notifyOperationErased(mlir::Operation *) override { seen = Changed::Yes; }

  Changed seen = Changed::No;
};

} // namespace idr

#endif // IDR_SUPPORT_CHANGES_H
