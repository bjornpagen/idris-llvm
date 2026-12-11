// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Function and structured region lowering, value materialization, dispatch over
// all 45 UOps, crash call formatting, and Guard emission.

#include "Emit/LLVM/Emitter.h"

#include "llvm/IR/CFG.h"
#include "llvm/IR/CallingConv.h"

namespace idr::ll {

namespace {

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
  std::string out;
  out.reserve(body.size());
  for (size_t sep = body.find('_'); sep != std::string_view::npos; sep = body.find('_')) {
    std::string_view seg = body.substr(0, sep);
    if (seg.empty() || seg[0] < 'A' || seg[0] > 'Z') break;
    out.append(seg).push_back('.');
    body = body.substr(sep + 1);
  }
  while (body.starts_with("case_block_in_") || body.starts_with("with_block_in_")) {
    out.append(body[0] == 'c' ? "case block in " : "with block in ");
    body = body.substr(14);
  }
  return out.append(body);
}

} // namespace

Result<void> LlvmEmitter::emitFunction(const FnGraph &fg, llvm::Function *llvmFn) {
  FnState fs{&fg, llvmFn, {}, {}, {}, {}, {}, {}, {}};
  UOpId maxNodeId = 0; RegionId maxRgnId = 0;
  for (const UOpNode &nd : fg.nodes) maxNodeId = std::max(maxNodeId, nd.nodeId);
  for (const RegionNode &rn : fg.regions) maxRgnId = std::max(maxRgnId, rn.rgnId);
  fs.nodeById.assign(fg.nodes.empty() ? 0 : static_cast<size_t>(maxNodeId) + 1, nullptr);
  fs.vals.assign(fs.nodeById.size(), nullptr);
  fs.rgnById.assign(fg.regions.empty() ? 0 : static_cast<size_t>(maxRgnId) + 1, nullptr);
  for (const UOpNode &nd : fg.nodes) fs.nodeById[nd.nodeId] = &nd;
  for (const RegionNode &rn : fg.regions) {
    fs.rgnById[rn.rgnId] = &rn;
    for (UOpId s : rn.stmts) fs.isStmtNode[s] = true;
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
      bb->eraseFromParent(); pruned = true;
    }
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
      auto &phis = fs.rgnPhis[rid];
      phis.reserve(rn->params.size());
      for (UOpId pid : rn->params) {
        llvm::PHINode *phi = builder.CreatePHI(lowerTy(fs.nodeById[pid]->ty), 2, "v" + std::to_string(pid));
        fs.vals[pid] = phi; phis.push_back(phi);
      }
    }
  }
  for (RegionId rid : order) {
    const RegionNode *rn = fs.rgnById[rid];
    builder.SetInsertPoint(fs.rgnEntryBB[rid]);
    for (size_t si = 0; si < rn->stmts.size();) {
      auto fused = tryEmitFusedUnpack(fs, *rn, si, retMode, inlineExitBB, inlineExitPhi);
      if (!fused) return std::unexpected(fused.error());
      if (*fused > 0u) { si += *fused; continue; }
      if (auto r = emitNode(fs, rn->stmts[si++], retMode, inlineExitBB, inlineExitPhi); !r) return r;
    }
    if (auto pit = fs.pureByRegion.find(rid); pit != fs.pureByRegion.end())
      for (UOpId pid : pit->second)
        if (auto r = materializeVal(fs, pid); !r) return std::unexpected(r.error());
    if (rn->term != kNoUOp) {
      if (auto r = emitNode(fs, rn->term, retMode, inlineExitBB, inlineExitPhi); !r) return r;
    } else if (!builder.GetInsertBlock()->getTerminator()) builder.CreateUnreachable();
  }
  return {};
}

Result<llvm::Value *> LlvmEmitter::materializeVal(FnState &fs, UOpId uid) {
  if (uid >= fs.nodeById.size() || !fs.nodeById[uid]) return std::unexpected("missing UOpId v" + std::to_string(uid));
  if (fs.vals[uid]) return fs.vals[uid];
  std::vector<std::pair<UOpId, size_t>> stack{{uid, 0}};
  while (!stack.empty()) {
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
    auto res = emitPureNode(fs, *nd);
    if (!res) return std::unexpected(res.error());
    fs.vals[doneId] = *res;
  }
  return fs.vals[uid];
}

Result<llvm::SmallVector<llvm::Value *, 8>> LlvmEmitter::materializeSrcs(FnState &fs, const UOpNode &nd) {
  llvm::SmallVector<llvm::Value *, 8> out;
  out.reserve(nd.src.size());
  for (UOpId sid : nd.src) {
    auto v = materializeVal(fs, sid);
    if (!v) return std::unexpected(v.error());
    out.push_back(*v);
  }
  return out;
}

llvm::Function *LlvmEmitter::resolveCallee(const UOpNode &nd) {
  if (!nd.arg.name.empty())
    if (auto it = fnMap.find(nd.arg.name); it != fnMap.end()) return it->second;
  return (nd.arg.a < fnDeclByIdx.size()) ? fnDeclByIdx[nd.arg.a] : nullptr;
}

Result<size_t> LlvmEmitter::tryEmitFusedUnpack(FnState &fs, const RegionNode &rn, size_t startIdx, ReturnMode retMode,
                                               llvm::BasicBlock *inlineExitBB, llvm::PHINode *inlineExitPhi) {
  const UOpNode *s0 = fs.nodeById[rn.stmts[startIdx]];
  UOpId xId = kNoUOp; uint32_t sumId = 0u, ctorId = 0u;
  if (s0->op == Op::Field && s0->src.size() == 1u) { xId = s0->src[0]; sumId = s0->arg.a; ctorId = s0->arg.b; }
  else if (s0->op == Op::Dup && s0->src.size() == 1u) {
    const UOpNode *fn = fs.nodeById[s0->src[0]];
    if (fn && fn->op == Op::Field && fn->src.size() == 1u) { xId = fn->src[0]; sumId = fn->arg.a; ctorId = fn->arg.b; }
  }
  if (xId == kNoUOp) return 0u;
  const SumLayoutInfo *si = layouts.findSum(sumId);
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
      const UOpNode *vn = fs.nodeById[v];
      if (vn && vn->op == Op::Field && vn->src.size() == 1u && vn->src[0] == xId &&
          vn->arg.a == sumId && vn->arg.b == ctorId && isManagedTy(vn->ty))
        fieldDups.push_back({sid, vn->arg.c, v, nullptr});
      else preStmts.push_back(sid);
    } else if (opRole(nd->op) == OpRole::RolePure || nd->op == Op::Con) {
      preStmts.push_back(sid);
    } else return 0u;
  }
  if (endIdx == SIZE_MAX || fieldDups.empty()) return 0u;

  for (UOpId sid : preStmts)
    if (auto r = emitNode(fs, sid, retMode, inlineExitBB, inlineExitPhi); !r) return std::unexpected(r.error());
  auto xRes = materializeVal(fs, xId);
  if (!xRes) return std::unexpected(xRes.error());
  llvm::Value *xVal = *xRes;
  llvm::SmallVector<uint32_t, 8> dupCnt(cl->fields.size(), 0u);
  llvm::SmallVector<llvm::Value *, 8> repVal(cl->fields.size(), nullptr);
  for (FieldDup &fd : fieldDups) {
    auto vRes = materializeVal(fs, fd.fieldId);
    if (!vRes) return std::unexpected(vRes.error());
    fd.val = *vRes;
    if (fd.logicalIdx < dupCnt.size()) { ++dupCnt[fd.logicalIdx]; repVal[fd.logicalIdx] = fd.val; }
  }

  llvm::BasicBlock *uniqBB = mkBB("unpk.u"), *sharedBB = mkBB("unpk.s"), *doneBB = mkBB("unpk.d");
  builder.CreateCondBr(emitIsUniqueFast(xVal), uniqBB, sharedBB);
  builder.SetInsertPoint(uniqBB);
  for (const FieldSlot &slot : cl->fields) {
    if (!isManagedTy(slot.ty) || slot.logicalIdx >= dupCnt.size() || dupCnt[slot.logicalIdx] <= 1u) continue;
    for (uint32_t k = 1u; k < dupCnt[slot.logicalIdx]; ++k) emitDup(repVal[slot.logicalIdx], slot.ty);
  }
  for (const FieldSlot &slot : cl->fields) {
    if (!isManagedTy(slot.ty) || (slot.logicalIdx < dupCnt.size() && dupCnt[slot.logicalIdx] > 0u)) continue;
    if (slot.ty.tag == TyTag::TSum)
      if (const SumLayoutInfo *fsi = layouts.findSum(slot.ty.meta); fsi && fsi->maxCellBytes == 0u) continue;
    emitDropOfTy(loadAt(lowerTy(slot.ty), xVal, slot.byteOffset, std::max<uint32_t>(slot.align, 1u)), slot.ty, DropKind::Full);
  }
  if (!isReset) emitFreeSized(xVal, cl->totalBytes);
  llvm::BasicBlock *uniqEnd = builder.GetInsertBlock();
  builder.CreateBr(doneBB);

  builder.SetInsertPoint(sharedBB);
  for (const FieldDup &fd : fieldDups) emitDup(fd.val, fs.nodeById[fd.fieldId]->ty);
  emitUnshareFast(xVal);
  llvm::BasicBlock *sharedEnd = builder.GetInsertBlock();
  builder.CreateBr(doneBB);

  builder.SetInsertPoint(doneBB);
  for (const FieldDup &fd : fieldDups) fs.vals[fd.dupId] = unitVal();
  if (isReset) {
    llvm::PHINode *phi = builder.CreatePHI(ptrTy, 2, "reuse.tok");
    phi->addIncoming(xVal, uniqEnd); phi->addIncoming(nullPtr(), sharedEnd);
    fs.vals[rn.stmts[endIdx]] = phi;
  } else fs.vals[rn.stmts[endIdx]] = unitVal();
  return endIdx - startIdx + 1u;
}

Result<void> LlvmEmitter::emitNode(FnState &fs, UOpId uid, ReturnMode retMode,
                                   llvm::BasicBlock *inlineExitBB, llvm::PHINode *inlineExitPhi) {
  const UOpNode &nd = *fs.nodeById[uid];
  if (opRole(nd.op) == OpRole::RolePure)
    return fs.vals[uid] ? Result<void>{} : assignVal(fs, uid, emitPureNode(fs, nd));
  auto srcsRes = materializeSrcs(fs, nd);
  if (!srcsRes) return std::unexpected(srcsRes.error());
  const auto &srcs = *srcsRes;
  auto emitExit = [&](llvm::Value *rv) {
    if (retMode == ReturnMode::FnReturn) { builder.CreateRet(rv); return; }
    if (inlineExitPhi) inlineExitPhi->addIncoming(rv, builder.GetInsertBlock());
    builder.CreateBr(inlineExitBB);
  };
  auto finishUnit = [&](Result<void> r) -> Result<void> { if (!r) return r; fs.vals[uid] = unitVal(); return {}; };
  switch (nd.op) {
  case Op::Const: case Op::Param: case Op::Alu: case Op::Cast: case Op::Where:
  case Op::Field: case Op::Tag: case Op::ArrayIndex: case Op::ArrayView: return {};
  case Op::Join: case Op::Loop: fs.vals[uid] = unitVal(); return {};
  case Op::Jump: {
    auto bbIt = fs.rgnEntryBB.find(nd.arg.b);
    if (bbIt == fs.rgnEntryBB.end()) return std::unexpected("Op::Jump targets unknown region r" + std::to_string(nd.arg.b));
    if (auto phiIt = fs.rgnPhis.find(nd.arg.b); phiIt != fs.rgnPhis.end()) {
      if (phiIt->second.size() != srcs.size()) return std::unexpected("Op::Jump arg count mismatch to r" + std::to_string(nd.arg.b));
      for (size_t i = 0; i < srcs.size(); ++i) phiIt->second[i]->addIncoming(srcs[i], builder.GetInsertBlock());
    }
    builder.CreateBr(bbIt->second); return {};
  }
  case Op::Switch: {
    auto defIt = fs.rgnEntryBB.find(nd.arg.b);
    if (defIt == fs.rgnEntryBB.end()) return std::unexpected("Op::Switch missing default region");
    auto *scrutTy = llvm::cast<llvm::IntegerType>(srcs[0]->getType());
    llvm::SwitchInst *sw = builder.CreateSwitch(srcs[0], defIt->second, static_cast<unsigned>(nd.arg.switchArms.size()));
    for (const SwitchArm &arm : nd.arg.switchArms) {
      auto armIt = fs.rgnEntryBB.find(arm.target);
      if (armIt == fs.rgnEntryBB.end()) return std::unexpected("Op::Switch missing arm region");
      sw->addCase(makeMaskedIntConst(scrutTy, arm.key.toUInt64()), armIt->second);
    }
    return {};
  }
  case Op::Return: emitExit(srcs.empty() ? unitVal() : srcs[0]); return {};
  case Op::Call: case Op::TailCall: {
    llvm::Function *callee = resolveCallee(nd);
    if (!callee) return std::unexpected("call unknown callee '" + nd.arg.name + "'");
    llvm::CallInst *ci = builder.CreateCall(callee, srcs); ci->setCallingConv(callee->getCallingConv());
    if (nd.op == Op::Call) { fs.vals[uid] = ci; return {}; }
    const bool canMust = ((nd.flags & NF_MUST_TAIL) != 0) && retMode == ReturnMode::FnReturn &&
                         fs.llvmFn->getCallingConv() == llvm::CallingConv::Tail &&
                         callee->getCallingConv() == llvm::CallingConv::Tail && callee->getReturnType() == fs.llvmFn->getReturnType();
    ci->setTailCallKind(canMust ? llvm::CallInst::TCK_MustTail : llvm::CallInst::TCK_Tail);
    emitExit(ci); return {};
  }
  case Op::Guard: return assignVal(fs, uid, emitGuard(fs, nd, srcs));
  case Op::Crash: emitCrashCall(fs, static_cast<CrashCause>(nd.arg.sub2), nd.arg.loc, srcs); builder.CreateUnreachable(); return {};
  case Op::Unreachable: builder.CreateUnreachable(); return {};
  case Op::Wait: {
    auto resIt = fs.rgnEntryBB.find(nd.arg.b), canIt = fs.rgnEntryBB.find(nd.arg.c);
    if (resIt == fs.rgnEntryBB.end() || canIt == fs.rgnEntryBB.end()) return std::unexpected("Op::Wait missing resume/cancel region");
    llvm::Value *resPtr = builder.CreateCall(declRt("idris_rt_shard_await", ptrTy, {i64Ty}), {srcs[0]});
    if (auto pIt = fs.rgnPhis.find(nd.arg.b); pIt != fs.rgnPhis.end() && !pIt->second.empty()) {
      llvm::Type *pt = pIt->second[0]->getType();
      pIt->second[0]->addIncoming(pt == ptrTy ? resPtr : builder.CreateLoad(pt, resPtr), builder.GetInsertBlock());
    }
    builder.CreateCondBr(builder.CreateICmpNE(resPtr, nullPtr()), resIt->second, canIt->second); return {};
  }
  case Op::Con: return assignVal(fs, uid, emitCon(nd, srcs));
  case Op::Lambda: case Op::Apply: return std::unexpected("EmitLLVM requires Defunc pass before Op::Lambda/Op::Apply");
  case Op::MemoDelay: return assignVal(fs, uid, emitMemoDelay(fs, nd, srcs));
  case Op::MemoForce: return assignVal(fs, uid, emitMemoForce(fs, nd, srcs[0]));
  case Op::ArrayBuild: return assignVal(fs, uid, emitArrayBuild(fs, nd, srcs));
  case Op::Range: return finishUnit(emitRange(fs, nd, srcs[0]));
  case Op::Reduce: return assignVal(fs, uid, emitReduce(fs, nd, srcs[0], srcs[1]));
  case Op::Barrier: builder.CreateFence(llvm::AtomicOrdering::SequentiallyConsistent); fs.vals[uid] = unitVal(); return {};
  case Op::Alloc: fs.vals[uid] = emitAlloc(fs, nd, srcs[0]); return {};
  case Op::Load: fs.vals[uid] = emitLoad(fs, nd, srcs); return {};
  case Op::Store: emitStore(fs, nd, srcs); fs.vals[uid] = unitVal(); return {};
  case Op::Exchange: fs.vals[uid] = emitExchange(fs, nd, srcs); return {};
  case Op::Swap: emitSwap(fs, nd, srcs); fs.vals[uid] = unitVal(); return {};
  case Op::ArrayUpdate: return finishUnit(emitArrayUpdate(fs, nd, srcs));
  case Op::StrConcat: fs.vals[uid] = emitStrConcat(srcs); return {};
  case Op::StrWrite: fs.vals[uid] = emitStrWrite(fs, nd, srcs); return {};
  case Op::Dup: emitDup(srcs[0], fs.nodeById[nd.src[0]]->ty); fs.vals[uid] = unitVal(); return {};
  case Op::Drop: emitDropOfTy(srcs[0], fs.nodeById[nd.src[0]]->ty, static_cast<DropKind>(nd.arg.sub)); fs.vals[uid] = unitVal(); return {};
  case Op::IsUnique: fs.vals[uid] = emitIsUnique(srcs[0], fs.nodeById[nd.src[0]]->ty); return {};
  case Op::Reset: fs.vals[uid] = emitReset(srcs[0], fs.nodeById[nd.src[0]]->ty); return {};
  case Op::Reuse: return assignVal(fs, uid, emitReuse(nd, srcs));
  case Op::Hole: return assignVal(fs, uid, emitHole(fs, nd, srcs));
  case Op::FrameOp: fs.vals[uid] = emitFrameOp(nd, srcs); return {};
  case Op::ExtCall: return assignVal(fs, uid, emitExtCall(nd, srcs));
  }
  return std::unexpected("unhandled Op in EmitLLVM");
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

Result<llvm::Value *> LlvmEmitter::emitGuard(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  llvm::Value *kTrue = llvm::ConstantInt::getTrue(ctx);
  llvm::Value *cond = [&]() -> llvm::Value * {
    switch (static_cast<GuardKind>(nd.arg.sub)) {
    case GuardKind::NonZero: return builder.CreateICmpNE(srcs[0], llvm::ConstantInt::get(srcs[0]->getType(), 0u));
    case GuardKind::InBounds: return builder.CreateICmpULT(srcs[0], srcs[1]);
    case GuardKind::InRange: {
      llvm::Value *z = ci64(0u);
      return builder.CreateAnd(
          builder.CreateAnd(builder.CreateICmpSGE(srcs[0], z), builder.CreateICmpSGE(srcs[1], z)),
          builder.CreateAnd(builder.CreateICmpSLE(srcs[0], srcs[2]), builder.CreateICmpSLE(srcs[1], builder.CreateSub(srcs[2], srcs[0]))));
    }
    case GuardKind::NonEmpty: return builder.CreateICmpNE(builder.CreateCall(rtStrBytesLen(), {srcs[0]}), ci64(0u));
    case GuardKind::Finite: {
      llvm::Value *inf = ci64(0x7FF0000000000000ULL);
      return builder.CreateICmpNE(builder.CreateAnd(builder.CreateBitCast(srcs[0], i64Ty), inf), inf);
    }
    case GuardKind::FitsByte:
      return (srcs[0]->getType()->getIntegerBitWidth() <= 8u)
                 ? kTrue : builder.CreateICmpULT(srcs[0], llvm::ConstantInt::get(srcs[0]->getType(), 256u));
    case GuardKind::HoldsString:
      return (srcs[0]->getType() == i64Ty)
                 ? static_cast<llvm::Value *>(builder.CreateCall(
                       declRt("idris_rt_handle_holds_string", i1Ty, {i64Ty}, llvm::MemoryEffects::readOnly()), {srcs[0]})) : kTrue;
    case GuardKind::DistinctBuf: return builder.CreateICmpNE(srcs[0], srcs[1]);
    }
    return kTrue;
  }();
  llvm::BasicBlock *failBB = mkBB("guard.fail", fs.llvmFn), *okBB = mkBB("guard.ok", fs.llvmFn);
  builder.CreateCondBr(cond, okBB, failBB);
  builder.SetInsertPoint(failBB);
  emitCrashCall(fs, static_cast<CrashCause>(nd.arg.sub2), nd.arg.loc, srcs);
  builder.CreateUnreachable();
  builder.SetInsertPoint(okBB);
  return srcs[0];
}

} // namespace idr::ll
