-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing flat-arena UOp builder.
|||
||| Pure ops hash-cons per lexical scope; heap-reading pure ops also anchor in
||| `stmts` and evict across memory-writing barriers. Isolated regions swap in
||| a fresh pure scope stack so outer pure nodes cannot leak across boundaries.
module Front.Builder

import Data.List
import Libraries.Data.IntMap
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

public export
record OpenRegion where
  constructor MkOpenRegion
  rgnId     : RegionId
  parent    : Maybe RegionId
  kind      : RegionKind
  paramsRev : List UOpId
  stmtsRev  : List UOpId

public export
record FnBuilder where
  constructor MkFnBuilder
  fnName          : String
  fnParams        : List (Ty, OwnershipMode)
  fnRetTy         : Ty
  nextNode        : UOpId
  nextRgn         : RegionId
  nodesRev        : List UOpNode
  nodeTys         : IntMap Ty
  finishedRgnsRev : List RegionNode
  curRgn          : OpenRegion
  rgnStack        : List OpenRegion
  scopes          : ScopedTable
  savedScopes     : List ScopedTable

||| Typed external C runtime symbol matching `UOp.ExtSym` dense IDs.
public export
record RtSym where
  constructor MkRtSym
  symId : Nat
  name  : String
  retTy : Ty

public export
rtFromExt : ExtSym -> RtSym
rtFromExt s = MkRtSym s.symId s.name s.ret

regionIsIsolated : RegionKind -> Bool
regionIsIsolated RgnLambda     = True
regionIsIsolated RgnMemo       = True
regionIsIsolated RgnUpdateBody = True
regionIsIsolated _             = False

allocRaw : Instruction -> Ty -> RegionId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
allocRaw ins ty home srcs b =
  let uid = b.nextNode; nd = MkUOpNode uid 0 ty home srcs ins
  in (uid, { nextNode := S uid, nodesRev := nd :: b.nodesRev, nodeTys $= insert (cast uid) ty } b)

allocParams : RegionId -> Nat -> List (Ty, OwnershipMode) -> FnBuilder -> (List UOpId, FnBuilder)
allocParams _ _ [] b = ([], b)
allocParams rid slot ((ty, mode) :: rest) b =
  let (uid, b1) = allocRaw (InstParam slot mode) ty rid [] b
      (uids, b2) = allocParams rid (S slot) rest b1
  in (uid :: uids, b2)

public export
initFnBuilder : String -> List (Ty, OwnershipMode) -> Ty -> (List UOpId, FnBuilder)
initFnBuilder name params retTy =
  let b0 = MkFnBuilder name params retTy 0 1 [] empty [] (MkOpenRegion 0 Nothing RgnFnBody [] []) [] [[]] []
      (pIds, b1) = allocParams 0 0 params b0
  in (pIds, { curRgn $= { paramsRev := reverse pIds } } b1)

public export
tyOfNode : FnBuilder -> UOpId -> Maybe Ty
tyOfNode b uid = lookup (cast uid) b.nodeTys

public export
enterSubRegion : RegionKind -> List (Ty, OwnershipMode) -> FnBuilder -> (RegionId, List UOpId, FnBuilder)
enterSubRegion kind params b =
  let rid = b.nextRgn
      (newScopes, newSaved) = if regionIsIsolated kind then ([[]], b.scopes :: b.savedScopes) else (pushScope b.scopes, b.savedScopes)
      b0 = { nextRgn := S rid, curRgn := MkOpenRegion rid (Just b.curRgn.rgnId) kind [] []
           , rgnStack := b.curRgn :: b.rgnStack, scopes := newScopes, savedScopes := newSaved } b
      (pIds, b1) = allocParams rid 0 params b0
  in (rid, pIds, { curRgn $= { paramsRev := reverse pIds } } b1)

public export
RegionEnd : Type
RegionEnd = (Instruction, List UOpId, FnBuilder)

public export
finishSubRegion : RegionEnd -> (RegionId, FnBuilder)
finishSubRegion (term, termSrcs, b) =
  let rid = b.curRgn.rgnId
      (termId, b1) = allocRaw term TUnit rid termSrcs b
      sealed = MkRegionNode rid b1.curRgn.parent b1.curRgn.kind (reverse b1.curRgn.paramsRev) (reverse b1.curRgn.stmtsRev) termId
      (restoredScopes, restoredSaved) =
        if regionIsIsolated b1.curRgn.kind
          then case b1.savedScopes of (sc :: scs) => (sc, scs); [] => ([[]], [])
          else (popScope b1.scopes, b1.savedScopes)
      (parentRgn, restStack) = case b1.rgnStack of (p :: ps) => (p, ps); [] => (b1.curRgn, [])
  in (rid, { finishedRgnsRev := sealed :: b1.finishedRgnsRev, curRgn := parentRgn, rgnStack := restStack
           , scopes := restoredScopes, savedScopes := restoredSaved } b1)

public export
finishRoot : RegionEnd -> FnGraph
finishRoot (term, termSrcs, b) =
  let rid = b.curRgn.rgnId
      (termId, b1) = allocRaw term TUnit rid termSrcs b
      sealed = MkRegionNode rid Nothing RgnFnBody (reverse b1.curRgn.paramsRev) (reverse b1.curRgn.stmtsRev) termId
  in MkFnGraph b1.fnName b1.fnParams b1.fnRetTy 0 (reverse b1.nodesRev) (reverse (sealed :: b1.finishedRgnsRev))

appendStmt : UOpId -> FnBuilder -> FnBuilder
appendStmt uid = { curRgn $= { stmtsRev $= (uid ::) } }

emitPure : PureKey -> Instruction -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitPure key ins ty srcs b =
  case lookupScope key b.scopes of
    Just existing => (existing, b)
    Nothing =>
      let (uid, b1) = allocRaw ins ty b.curRgn.rgnId srcs b
          b2 = { scopes := insertScope key uid b1.scopes } b1
      in (uid, if isHeapReadKey key then appendStmt uid b2 else b2)

emitStmt : Instruction -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStmt ins ty srcs b =
  let b0 = if opWritesMemory (instructionOp ins) then { scopes := evictHeapReads b.scopes } b else b
      (uid, b1) = allocRaw ins ty b0.curRgn.rgnId srcs b0
  in (uid, appendStmt uid b1)

public export
emitConst : ConstVal -> FnBuilder -> (UOpId, FnBuilder)
emitConst CEmptyBuilder = emitStmt (InstConst CEmptyBuilder) TBuilder []
emitConst cv            = emitPure (PKConst cv) (InstConst cv) (constTy cv) []
public export
emitAlu : AluOp -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitAlu aop ty srcs = emitPure (PKAlu aop ty srcs) (InstAlu aop) ty srcs
public export
emitCast : CastOp -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCast cop dstTy src = emitPure (PKCast cop dstTy src) (InstCast cop) dstTy [src]
public export
emitWhere : Ty -> UOpId -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitWhere ty c t f = emitPure (PKWhere ty c t f) InstWhere ty [c, t, f]
public export
emitField : Nat -> Nat -> Nat -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitField sid cid fidx fty cell = emitPure (PKField sid cid fidx fty cell) (InstField sid cid fidx) fty [cell]
public export
emitTag : UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitTag cell = emitPure (PKTag cell) InstTag (TInt W32 Unsigned) [cell]
public export
emitCon : Nat -> Nat -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCon sid cid []     = emitConst (CAtom sid cid)
emitCon sid cid fields = emitStmt (InstCon sid cid 0) (TSum sid) fields
public export
emitGuard : GuardKind -> CrashCause -> Loc -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitGuard gk cc loc = emitStmt (InstGuard gk cc loc)
public export
emitCall : Nat -> String -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCall fnIdx fnName = emitStmt (InstCall fnIdx fnName)
public export
emitExtCall : Nat -> String -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitExtCall symId symName retTy args =
  let ins = InstExtCall symId symName in
  if maybe False extCanHashCons (lookupExtSym symId coreExtSyms)
    then emitPure (PKExtPure symId retTy args) ins retTy args
    else emitStmt ins retTy args
public export
emitCoreExt : ExtSym -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCoreExt sym = emitExtCall sym.symId sym.name sym.ret
public export
emitRt : RtSym -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitRt sym = emitExtCall sym.symId sym.name sym.retTy
public export
emitRangeStmt : AxisKind -> UOpId -> RegionId -> FnBuilder -> (UOpId, FnBuilder)
emitRangeStmt axis ext bodyR = emitStmt (InstRange axis bodyR) TUnit [ext]
public export
emitAllocStmt : AllocKind -> UOpId -> Ty -> FnBuilder -> (UOpId, FnBuilder)
emitAllocStmt kind cnt resTy = emitStmt (InstAlloc kind) resTy [cnt]
public export
emitLoadStmt : LoadMode -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitLoadStmt mode = emitStmt (InstLoad mode)
public export
emitStoreStmt : StoreMode -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStoreStmt mode = emitStmt (InstStore mode) TUnit
public export
emitExchangeStmt : Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitExchangeStmt = emitStmt (InstExchange ScopeDevice CacheDefault)
public export
emitLambdaStmt : Nat -> RegionId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitLambdaStmt closId lamR = emitStmt (InstLambda closId lamR) (TClosure closId)
public export
emitApplyStmt : UOpId -> List UOpId -> Ty -> FnBuilder -> (UOpId, FnBuilder)
emitApplyStmt clos args resTy = emitStmt InstApply resTy (clos :: args)
public export
emitMemoDelayStmt : Ty -> Bool -> RegionId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitMemoDelayStmt resTy isCaf memoR = emitStmt (InstMemoDelay isCaf memoR) (TMemo resTy)
public export
emitMemoForceStmt : MemoMode -> Loc -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitMemoForceStmt mode loc resTy thunk = emitStmt (InstMemoForce mode loc) resTy [thunk]

public export
data LowerTarget = TargetReturn Ty | TargetSubReturn Ty | TargetJoin RegionId Ty | TargetIOReturn Ty

public export
targetTy : LowerTarget -> Ty
targetTy (TargetReturn t) = t; targetTy (TargetSubReturn t) = t; targetTy (TargetJoin _ t) = t; targetTy (TargetIOReturn t) = t

public export
terminateWith : LowerTarget -> UOpId -> FnBuilder -> RegionEnd
terminateWith (TargetJoin jr _) uid b = (InstJump jr, [uid], b)
terminateWith _ uid b                 = (InstReturn, [uid], b)
