// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Function and structured region lowering, value materialization, dispatch over
// all 45 UOps, crash call formatting, and Guard emission.

#include "Emit/LLVM/Emitter.h"

#include "llvm/IR/CFG.h"

namespace idr::ll {

namespace {

bool isInlineSubRegionKind(RegionKind rk) {
  return rk == RegionKind::RangeBody || rk == RegionKind::ReduceBody || rk == RegionKind::UpdateBody ||
         rk == RegionKind::ArrayBody || rk == RegionKind::Lambda || rk == RegionKind::Memo;
}

std::string formatCrashLoc(const Loc &loc) {
  return loc.file.empty() ? "" : loc.file + ":" + std::to_string(loc.line) + ":" + std::to_string(loc.col) + ": ";
}

std::string demangleCrashFnName(std::string_view fnName) {
  if (!fnName.starts_with("idr_")) return std::string(fnName);
  std::string_view body = fnName.substr(4);
  if (const size_t suf = body.rfind("__f"); suf != std::string_view::npos && suf + 3 < body.size()) {
    std::string_view tail = body.substr(suf + 3);
    if (std::all_of(tail.begin(), tail.end(), [](char c) { return c >= '0' && c <= '9'; })) body = body.substr(0, suf);
  }
  std::string out; out.reserve(body.size());
  for (size_t sep = body.find('_'); sep != std::string_view::npos; sep = body.find('_')) {
    std::string_view seg = body.substr(0, sep);
    if (seg.empty() || seg[0] < 'A' || seg[0] > 'Z') break;
    out.append(seg).push_back('.'); body = body.substr(sep + 1);
  }
  while (body.starts_with("case_block_in_") || body.starts_with("with_block_in_")) {
    out.append(body[0] == 'c' ? "case block in " : "with block in "); body = body.substr(14);
  }
  return out.append(body);
}

Result<llvm::Value *> materializeVal(LlvmEmitter &e, LlvmEmitter::FnState &fs, UOpId uid) {
  if (uid >= fs.nodeById.size() || !fs.nodeById[uid]) return std::unexpected("missing UOpId v" + std::to_string(uid));
  if (fs.vals[uid]) return fs.vals[uid];
  for (std::vector<std::pair<UOpId, size_t>> stack{{uid, 0}}; !stack.empty();) {
    auto &[curId, nextSrc] = stack.back();
    if (fs.vals[curId]) { stack.pop_back(); continue; }
    const UOpNode *nd = fs.nodeById[curId];
    if (nextSrc < nd->src.size()) {
      UOpId ch = nd->src[nextSrc++];
      if (ch >= fs.nodeById.size() || !fs.nodeById[ch]) return std::unexpected("missing operand v" + std::to_string(ch));
      if (!fs.vals[ch]) stack.push_back({ch, 0});
      continue;
    }
    UOpId doneId = curId; stack.pop_back();
    auto res = e.emitPureNode(fs, *nd);
    if (!res) return std::unexpected(res.error());
    fs.vals[doneId] = *res;
  }
  return fs.vals[uid];
}

Result<llvm::Value *> emitGuard(LlvmEmitter &e, LlvmEmitter::FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  auto &b = e.builder;
  llvm::Value *kTrue = llvm::ConstantInt::getTrue(e.ctx);
  llvm::Value *cond = [&]() -> llvm::Value * {
    switch (static_cast<GuardKind>(nd.arg.sub)) {
    case GuardKind::NonZero: return b.CreateICmpNE(srcs[0], llvm::ConstantInt::get(srcs[0]->getType(), 0u));
    case GuardKind::InBounds: return b.CreateICmpULT(srcs[0], srcs[1]);
    case GuardKind::InRange: {
      llvm::Value *z = e.ci64(0u);
      return b.CreateAnd(b.CreateAnd(b.CreateICmpSGE(srcs[0], z), b.CreateICmpSGE(srcs[1], z)),
                         b.CreateAnd(b.CreateICmpSLE(srcs[0], srcs[2]), b.CreateICmpSLE(srcs[1], b.CreateSub(srcs[2], srcs[0]))));
    }
    case GuardKind::NonEmpty: return b.CreateICmpNE(b.CreateCall(e.rtStrBytesLen(), {srcs[0]}), e.ci64(0u));
    case GuardKind::Finite: {
      llvm::Value *inf = e.ci64(0x7FF0000000000000ULL);
      return b.CreateICmpNE(b.CreateAnd(b.CreateBitCast(srcs[0], e.i64Ty), inf), inf);
    }
    case GuardKind::FitsByte:
      return (srcs[0]->getType()->getIntegerBitWidth() <= 8u)
                 ? kTrue : b.CreateICmpULT(srcs[0], llvm::ConstantInt::get(srcs[0]->getType(), 256u));
    case GuardKind::HoldsString:
      return (srcs[0]->getType() == e.i64Ty)
                 ? static_cast<llvm::Value *>(b.CreateCall(
                       e.declRt("idris_rt_handle_holds_string", e.i1Ty, {e.i64Ty}, llvm::MemoryEffects::readOnly()), {srcs[0]})) : kTrue;
    case GuardKind::DistinctBuf: return b.CreateICmpNE(srcs[0], srcs[1]);
    }
    return kTrue;
  }();
  llvm::BasicBlock *failBB = e.mkBB("guard.fail", fs.llvmFn), *okBB = e.mkBB("guard.ok", fs.llvmFn);
  b.CreateCondBr(cond, okBB, failBB);
  b.SetInsertPoint(failBB);
  e.emitCrashCall(fs, static_cast<CrashCause>(nd.arg.sub2), nd.arg.loc, srcs);
  b.CreateUnreachable();
  b.SetInsertPoint(okBB);
  return srcs[0];
}

Result<void> emitNode(LlvmEmitter &e, LlvmEmitter::FnState &fs, UOpId uid, ReturnMode retMode,
                      llvm::BasicBlock *inlineExitBB, llvm::PHINode *inlineExitPhi) {
  auto &b = e.builder;
  const UOpNode &nd = *fs.nodeById[uid];
  auto assignRes = [&](Result<llvm::Value *> r) -> Result<void> {
    if (!r) return std::unexpected(r.error());
    fs.vals[uid] = *r; return {};
  };
  if (opRole(nd.op) == OpRole::RolePure) return fs.vals[uid] ? Result<void>{} : assignRes(e.emitPureNode(fs, nd));
  auto srcsRes = e.materializeSrcs(fs, nd);
  if (!srcsRes) return std::unexpected(srcsRes.error());
  const auto &srcs = *srcsRes;
  auto setVal = [&](llvm::Value *v) -> Result<void> { fs.vals[uid] = v; return {}; };
  auto finishUnit = [&](Result<void> r) -> Result<void> { return r ? setVal(e.unitVal()) : r; };
  auto findBB = [&](RegionId r, const char *msg) -> Result<llvm::BasicBlock *> {
    auto it = fs.rgnEntryBB.find(r);
    return it != fs.rgnEntryBB.end() ? Result<llvm::BasicBlock *>(it->second) : std::unexpected(msg);
  };
  auto emitExit = [&](llvm::Value *rv) -> Result<void> {
    if (retMode == ReturnMode::FnReturn) { b.CreateRet(rv); return {}; }
    if (inlineExitPhi) inlineExitPhi->addIncoming(rv, b.GetInsertBlock());
    b.CreateBr(inlineExitBB); return {};
  };

  switch (nd.op) {
  case Op::Param: return {};
  case Op::Join: case Op::Loop: return setVal(e.unitVal());
  case Op::Jump: {
    auto bb = findBB(nd.arg.b, "Op::Jump targets unknown region");
    if (!bb) return std::unexpected(bb.error());
    if (auto phiIt = fs.rgnPhis.find(nd.arg.b); phiIt != fs.rgnPhis.end()) {
      if (phiIt->second.size() != srcs.size()) return std::unexpected("Op::Jump arg count mismatch to r" + std::to_string(nd.arg.b));
      for (size_t i = 0; i < srcs.size(); ++i) phiIt->second[i]->addIncoming(srcs[i], b.GetInsertBlock());
    }
    b.CreateBr(*bb); return {};
  }
  case Op::Switch: {
    auto defBB = findBB(nd.arg.b, "Op::Switch missing default region");
    if (!defBB) return std::unexpected(defBB.error());
    auto *scrutTy = llvm::cast<llvm::IntegerType>(srcs[0]->getType());
    llvm::SwitchInst *sw = b.CreateSwitch(srcs[0], *defBB, static_cast<unsigned>(nd.arg.switchArms.size()));
    for (const SwitchArm &arm : nd.arg.switchArms) {
      auto armBB = findBB(arm.target, "Op::Switch missing arm region");
      if (!armBB) return std::unexpected(armBB.error());
      sw->addCase(makeMaskedIntConst(scrutTy, arm.key.toUInt64()), *armBB);
    }
    return {};
  }
  case Op::Return: return emitExit(srcs.empty() ? e.unitVal() : srcs[0]);
  case Op::Call: case Op::TailCall: {
    llvm::Function *callee = nullptr;
    if (!nd.arg.name.empty()) if (auto it = e.fnMap.find(nd.arg.name); it != e.fnMap.end()) callee = it->second;
    if (!callee && nd.arg.a < e.fnDeclByIdx.size()) callee = e.fnDeclByIdx[nd.arg.a];
    if (!callee) return std::unexpected("call unknown callee '" + nd.arg.name + "'");
    llvm::CallInst *ci = b.CreateCall(callee, srcs); ci->setCallingConv(callee->getCallingConv());
    if (nd.op == Op::Call) return setVal(ci);
    const bool canMust = ((nd.flags & NF_MUST_TAIL) != 0) && retMode == ReturnMode::FnReturn &&
                         fs.llvmFn->getCallingConv() == llvm::CallingConv::Tail &&
                         callee->getCallingConv() == llvm::CallingConv::Tail && callee->getReturnType() == fs.llvmFn->getReturnType();
    ci->setTailCallKind(canMust ? llvm::CallInst::TCK_MustTail : llvm::CallInst::TCK_Tail);
    return emitExit(ci);
  }
  case Op::Guard: return assignRes(emitGuard(e, fs, nd, srcs));
  case Op::Crash: e.emitCrashCall(fs, static_cast<CrashCause>(nd.arg.sub2), nd.arg.loc, srcs); b.CreateUnreachable(); return {};
  case Op::Unreachable: b.CreateUnreachable(); return {};
  case Op::Wait: {
    auto resBB = findBB(nd.arg.b, "Op::Wait missing resume region"), canBB = findBB(nd.arg.c, "Op::Wait missing cancel region");
    if (!resBB || !canBB) return std::unexpected("Op::Wait missing resume/cancel region");
    llvm::Value *resPtr = b.CreateCall(e.declRt("idris_rt_shard_await", e.ptrTy, {e.i64Ty}), {srcs[0]});
    if (auto pIt = fs.rgnPhis.find(nd.arg.b); pIt != fs.rgnPhis.end() && !pIt->second.empty()) {
      llvm::Type *pt = pIt->second[0]->getType();
      pIt->second[0]->addIncoming(pt == e.ptrTy ? resPtr : b.CreateLoad(pt, resPtr), b.GetInsertBlock());
    }
    b.CreateCondBr(b.CreateICmpNE(resPtr, e.nullPtr()), *resBB, *canBB); return {};
  }
  case Op::Con: return assignRes(e.emitCon(nd, srcs));
  case Op::Lambda: case Op::Apply: return std::unexpected("EmitLLVM requires Defunc pass before Op::Lambda/Op::Apply");
  case Op::MemoDelay: return assignRes(e.emitMemoDelay(fs, nd, srcs));
  case Op::MemoForce: return assignRes(e.emitMemoForce(fs, nd, srcs[0]));
  case Op::ArrayBuild: return assignRes(e.emitArrayBuild(fs, nd, srcs));
  case Op::Range: return finishUnit(e.emitRange(fs, nd, srcs[0]));
  case Op::Reduce: return assignRes(e.emitReduce(fs, nd, srcs[0], srcs[1]));
  case Op::Barrier: b.CreateFence(llvm::AtomicOrdering::SequentiallyConsistent); return setVal(e.unitVal());
  case Op::Alloc: return setVal(e.emitAlloc(fs, nd, srcs[0]));
  case Op::Load: return setVal(e.emitLoad(fs, nd, srcs));
  case Op::Store: e.emitStore(fs, nd, srcs); return setVal(e.unitVal());
  case Op::Exchange: return setVal(e.emitExchange(fs, nd, srcs));
  case Op::Swap: e.emitSwap(fs, nd, srcs); return setVal(e.unitVal());
  case Op::ArrayUpdate: return finishUnit(e.emitArrayUpdate(fs, nd, srcs));
  case Op::StrConcat: return setVal(e.emitStrConcat(srcs));
  case Op::StrWrite: return setVal(e.emitStrWrite(fs, nd, srcs));
  case Op::Dup: e.emitDup(srcs[0], fs.nodeById[nd.src[0]]->ty); return setVal(e.unitVal());
  case Op::Drop: e.emitDropOfTy(srcs[0], fs.nodeById[nd.src[0]]->ty, static_cast<DropKind>(nd.arg.sub)); return setVal(e.unitVal());
  case Op::IsUnique: return setVal(e.emitIsUnique(srcs[0], fs.nodeById[nd.src[0]]->ty));
  case Op::Reset: return setVal(e.emitReset(srcs[0], fs.nodeById[nd.src[0]]->ty));
  case Op::Reuse: return assignRes(e.emitReuse(nd, srcs));
  case Op::Hole: return assignRes(e.emitHole(fs, nd, srcs));
  case Op::FrameOp: return setVal(e.emitFrameOp(nd, srcs));
  case Op::ExtCall: return assignRes(e.emitExtCall(nd, srcs));
  default: return std::unexpected("unhandled Op in EmitLLVM");
  }
}

Result<size_t> tryEmitFusedUnpack(LlvmEmitter &e, LlvmEmitter::FnState &fs, const RegionNode &rn, size_t startIdx,
                                  ReturnMode retMode, llvm::BasicBlock *inlineExitBB, llvm::PHINode *inlineExitPhi) {
  auto asField = [](const UOpNode *n) -> const UOpNode * { return (n && n->op == Op::Field && n->src.size() == 1u) ? n : nullptr; };
  const UOpNode *s0 = fs.nodeById[rn.stmts[startIdx]];
  const UOpNode *f0 = asField(s0) ? s0 : (s0->op == Op::Dup && s0->src.size() == 1u ? asField(fs.nodeById[s0->src[0]]) : nullptr);
  if (!f0) return 0u;
  const UOpId xId = f0->src[0];
  const uint32_t sumId = f0->arg.a, ctorId = f0->arg.b;
  const SumLayoutInfo *si = e.layouts.findSum(sumId);
  const CtorLayout *cl = si ? si->findCtor(ctorId) : nullptr;
  if (!si || !cl || cl->isAtom || si->maxCellBytes == 0u || cl->totalBytes < 8u) return 0u;

  struct FieldDup { UOpId dupId; uint32_t logicalIdx; UOpId fieldId; llvm::Value *val; };
  llvm::SmallVector<UOpId, 16> preStmts;
  llvm::SmallVector<FieldDup, 8> fieldDups;
  size_t endIdx = SIZE_MAX; bool isReset = false;
  for (size_t j = startIdx; j < rn.stmts.size(); ++j) {
    const UOpId sid = rn.stmts[j];
    const UOpNode *nd = fs.nodeById[sid];
    if ((nd->op == Op::Reset || (nd->op == Op::Drop && static_cast<DropKind>(nd->arg.sub) == DropKind::Full)) &&
        nd->src.size() == 1u && nd->src[0] == xId) {
      endIdx = j; isReset = (nd->op == Op::Reset); break;
    }
    if (nd->op == Op::Dup && nd->src.size() == 1u) {
      const UOpId v = nd->src[0];
      if (v == xId) return 0u;
      if (const UOpNode *vn = asField(fs.nodeById[v]);
          vn && vn->src[0] == xId && vn->arg.a == sumId && vn->arg.b == ctorId && isManagedTy(vn->ty))
        fieldDups.push_back({sid, vn->arg.c, v, nullptr});
      else preStmts.push_back(sid);
    } else if (opRole(nd->op) == OpRole::RolePure || nd->op == Op::Con) preStmts.push_back(sid);
    else return 0u;
  }
  if (endIdx == SIZE_MAX || fieldDups.empty()) return 0u;

  for (UOpId sid : preStmts)
    if (auto r = emitNode(e, fs, sid, retMode, inlineExitBB, inlineExitPhi); !r) return std::unexpected(r.error());
  auto xRes = materializeVal(e, fs, xId);
  if (!xRes) return std::unexpected(xRes.error());
  llvm::Value *xVal = *xRes;
  llvm::SmallVector<uint32_t, 8> dupCnt(cl->fields.size(), 0u);
  llvm::SmallVector<llvm::Value *, 8> repVal(cl->fields.size(), nullptr);
  for (FieldDup &fd : fieldDups) {
    auto vRes = materializeVal(e, fs, fd.fieldId);
    if (!vRes) return std::unexpected(vRes.error());
    fd.val = *vRes;
    if (fd.logicalIdx < dupCnt.size()) { ++dupCnt[fd.logicalIdx]; repVal[fd.logicalIdx] = fd.val; }
  }

  auto onUniq = [&] {
    for (const FieldSlot &slot : cl->fields) {
      if (!isManagedTy(slot.ty)) continue;
      const uint32_t cnt = slot.logicalIdx < dupCnt.size() ? dupCnt[slot.logicalIdx] : 0u;
      if (cnt > 1u) {
        for (uint32_t k = 1u; k < cnt; ++k) e.emitDup(repVal[slot.logicalIdx], slot.ty);
      } else if (cnt == 0u) {
        if (slot.ty.tag == TyTag::TSum)
          if (const SumLayoutInfo *fsi = e.layouts.findSum(slot.ty.meta); fsi && fsi->maxCellBytes == 0u) continue;
        e.emitDropOfTy(e.loadAt(e.lowerTy(slot.ty), xVal, slot.byteOffset, std::max<uint32_t>(slot.align, 1u)), slot.ty, DropKind::Full);
      }
    }
    if (!isReset) e.emitFreeSized(xVal, cl->totalBytes);
  };
  auto onShared = [&] {
    for (const FieldDup &fd : fieldDups) e.emitDup(fd.val, fs.nodeById[fd.fieldId]->ty);
    e.emitUnshareFast(xVal);
  };
  if (isReset) {
    fs.vals[rn.stmts[endIdx]] = e.emitIfElseValue(
        e.emitIsUniqueFast(xVal), "unpk",
        [&]() -> llvm::Value * { onUniq(); return xVal; },
        [&]() -> llvm::Value * { onShared(); return e.nullPtr(); });
  } else {
    e.emitIfElse(e.emitIsUniqueFast(xVal), "unpk", onUniq, onShared);
    fs.vals[rn.stmts[endIdx]] = e.unitVal();
  }
  for (const FieldDup &fd : fieldDups) fs.vals[fd.dupId] = e.unitVal();
  return endIdx - startIdx + 1u;
}

} // namespace

Result<void> LlvmEmitter::emitFunction(const FnGraph &fg, llvm::Function *llvmFn) {
  FnState fs{&fg, llvmFn, {}, {}, {}, {}, {}, {}, {}};
  UOpId maxNodeId = 0; RegionId maxRgnId = 0;
  for (const UOpNode &nd : fg.nodes) maxNodeId = std::max(maxNodeId, nd.nodeId);
  for (const RegionNode &rn : fg.regions) maxRgnId = std::max(maxRgnId, rn.rgnId);
  const size_t nCap = fg.nodes.empty() ? 0 : static_cast<size_t>(maxNodeId) + 1;
  fs.nodeById.assign(nCap, nullptr); fs.vals.assign(nCap, nullptr); fs.isStmtNode.assign(nCap, 0u);
  fs.rgnById.assign(fg.regions.empty() ? 0 : static_cast<size_t>(maxRgnId) + 1, nullptr);
  for (const UOpNode &nd : fg.nodes) fs.nodeById[nd.nodeId] = &nd;
  for (const RegionNode &rn : fg.regions) {
    fs.rgnById[rn.rgnId] = &rn;
    for (UOpId s : rn.stmts) if (s < fs.isStmtNode.size()) fs.isStmtNode[s] = 1u;
  }
  for (const UOpNode &nd : fg.nodes)
    if (opRole(nd.op) == OpRole::RolePure && !fs.isStmtNode[nd.nodeId]) fs.pureByRegion[nd.home].push_back(nd.nodeId);
  if (auto res = lowerRegionTree(fs, fg.root, ReturnMode::FnReturn, nullptr, nullptr); !res) return res;

  for (bool pruned = true; pruned;) {
    pruned = false;
    llvm::SmallVector<llvm::BasicBlock *, 8> dead;
    for (llvm::BasicBlock &bb : *llvmFn)
      if (&bb != &llvmFn->getEntryBlock() && llvm::pred_empty(&bb)) dead.push_back(&bb);
    for (llvm::BasicBlock *bb : dead) {
      for (llvm::BasicBlock *succ : llvm::successors(bb)) succ->removePredecessor(bb);
      for (llvm::Instruction &inst : *bb)
        if (!inst.use_empty()) inst.replaceAllUsesWith(llvm::PoisonValue::get(inst.getType()));
      bb->dropAllReferences();
    }
    for (llvm::BasicBlock *bb : dead) { bb->eraseFromParent(); pruned = true; }
  }
  return {};
}

Result<void> LlvmEmitter::lowerRegionTree(FnState &fs, RegionId treeRoot, ReturnMode retMode,
                                          llvm::BasicBlock *inlineExitBB, llvm::PHINode *inlineExitPhi) {
  if (treeRoot >= fs.rgnById.size() || !fs.rgnById[treeRoot])
    return std::unexpected("missing region r" + std::to_string(treeRoot));
  std::unordered_map<RegionId, std::vector<RegionId>> children;
  for (const RegionNode &rn : fs.fg->regions)
    if (rn.parent && !isInlineSubRegionKind(rn.kind)) children[*rn.parent].push_back(rn.rgnId);
  std::vector<RegionId> order{treeRoot};
  for (size_t i = 0; i < order.size(); ++i)
    for (RegionId ch : children[order[i]]) order.push_back(ch);

  for (RegionId rid : order) {
    const RegionNode *rn = fs.rgnById[rid];
    const bool isInlineRoot = (rid == treeRoot && retMode == ReturnMode::InlineExit);
    llvm::BasicBlock *bb = (isInlineRoot && fs.rgnEntryBB.contains(rid))
                               ? fs.rgnEntryBB[rid] : mkBB("r" + std::to_string(rid), fs.llvmFn);
    fs.rgnEntryBB[rid] = bb;
    if (rid == fs.fg->root && retMode == ReturnMode::FnReturn) {
      for (size_t i = 0; i < rn->params.size() && i < fs.llvmFn->arg_size(); ++i)
        fs.vals[rn->params[i]] = fs.llvmFn->getArg(static_cast<unsigned>(i));
    } else if (!isInlineRoot) {
      builder.SetInsertPoint(bb);
      auto &phis = fs.rgnPhis[rid]; phis.reserve(rn->params.size());
      for (UOpId pid : rn->params)
        phis.push_back(static_cast<llvm::PHINode *>(fs.vals[pid] = builder.CreatePHI(lowerTy(fs.nodeById[pid]->ty), 2, "v" + std::to_string(pid))));
    }
  }
  for (RegionId rid : order) {
    const RegionNode *rn = fs.rgnById[rid];
    builder.SetInsertPoint(fs.rgnEntryBB[rid]);
    for (size_t si = 0; si < rn->stmts.size();) {
      auto fused = tryEmitFusedUnpack(*this, fs, *rn, si, retMode, inlineExitBB, inlineExitPhi);
      if (!fused) return std::unexpected(fused.error());
      if (*fused > 0u) { si += *fused; continue; }
      if (auto r = emitNode(*this, fs, rn->stmts[si++], retMode, inlineExitBB, inlineExitPhi); !r) return r;
    }
    if (auto pit = fs.pureByRegion.find(rid); pit != fs.pureByRegion.end())
      for (UOpId pid : pit->second) if (auto r = materializeVal(*this, fs, pid); !r) return std::unexpected(r.error());
    if (rn->term != kNoUOp) {
      if (auto r = emitNode(*this, fs, rn->term, retMode, inlineExitBB, inlineExitPhi); !r) return r;
    } else if (!builder.GetInsertBlock()->getTerminator()) builder.CreateUnreachable();
  }
  return {};
}

Result<llvm::SmallVector<llvm::Value *, 8>> LlvmEmitter::materializeSrcs(FnState &fs, const UOpNode &nd) {
  llvm::SmallVector<llvm::Value *, 8> out; out.reserve(nd.src.size());
  for (UOpId sid : nd.src) {
    auto v = materializeVal(*this, fs, sid);
    if (!v) return std::unexpected(v.error());
    out.push_back(*v);
  }
  return out;
}

void LlvmEmitter::emitCrashCall(FnState &fs, CrashCause cause, const Loc &loc, llvm::ArrayRef<llvm::Value *> srcs) {
  llvm::GlobalVariable *fnTxt = internTextConstant(demangleCrashFnName(fs.fg->fnName));
  llvm::GlobalVariable *plTxt = internTextConstant(formatCrashLoc(loc));
  auto callCrash = [&](llvm::StringRef name, llvm::ArrayRef<llvm::Type *> tys, llvm::ArrayRef<llvm::Value *> args) {
    builder.CreateCall(declRt(name, voidTy, tys, std::nullopt, true, true), args);
  };
  if (cause == CrashCause::UserMessage && !srcs.empty())
    callCrash("idris_rt_crash_message_at", {ptrTy, ptrTy, ptrTy}, {srcs[0], fnTxt, plTxt});
  else if (cause == CrashCause::ExitStatusOutOfRange && !srcs.empty()) {
    llvm::Value *op64 = (srcs[0]->getType() == i64Ty) ? srcs[0] : builder.CreateSExt(srcs[0], i64Ty);
    callCrash("idris_rt_crash_operand_at", {i32Ty, i64Ty, ptrTy, ptrTy}, {ci32(static_cast<uint32_t>(cause)), op64, fnTxt, plTxt});
  } else callCrash("idris_rt_crash_at", {i32Ty, ptrTy, ptrTy}, {ci32(static_cast<uint32_t>(cause)), fnTxt, plTxt});
}

} // namespace idr::ll
