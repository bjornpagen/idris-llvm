-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing flat-arena UOp builder.
|||
||| Pure ops hash-cons per lexical scope; heap-reading pure ops also anchor in
||| `stmts` and evict across memory-writing barriers. Isolated regions swap in
||| a fresh pure scope stack so outer pure nodes cannot leak across boundaries.
module Front.Builder

import Data.Bits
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

||| Typed external C runtime symbol matching `core/UOp/ExtSym.cpp` dense IDs.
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

allocRaw : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnBuilder -> (UOpId, FnBuilder)
allocRaw op fl ty home srcs arg b =
  let uid = b.nextNode; nd = MkUOpNode uid op fl ty home srcs arg
  in (uid, { nextNode := S uid, nodesRev := nd :: b.nodesRev, nodeTys $= insert (cast uid) ty } b)

allocParams : RegionId -> Nat -> List (Ty, OwnershipMode) -> FnBuilder -> (List UOpId, FnBuilder)
allocParams _ _ [] b = ([], b)
allocParams rid slot ((ty, mode) :: rest) b =
  let (uid, b1) = allocRaw OpParam 0 ty rid [] (ArgParamSlot slot mode) b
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
finishSubRegion : Op -> List UOpId -> ArgPayload -> FnBuilder -> (RegionId, FnBuilder)
finishSubRegion termOp termSrcs termArg b =
  let rid = b.curRgn.rgnId
      (termId, b1) = allocRaw termOp 0 TUnit rid termSrcs termArg b
      sealed = MkRegionNode rid b1.curRgn.parent b1.curRgn.kind (reverse b1.curRgn.paramsRev) (reverse b1.curRgn.stmtsRev) termId
      (restoredScopes, restoredSaved) =
        if regionIsIsolated b1.curRgn.kind
          then case b1.savedScopes of (sc :: scs) => (sc, scs); [] => ([[]], [])
          else (popScope b1.scopes, b1.savedScopes)
      (parentRgn, restStack) = case b1.rgnStack of (p :: ps) => (p, ps); [] => (b1.curRgn, [])
  in (rid, { finishedRgnsRev := sealed :: b1.finishedRgnsRev, curRgn := parentRgn, rgnStack := restStack
           , scopes := restoredScopes, savedScopes := restoredSaved } b1)

public export
finishRoot : Op -> List UOpId -> ArgPayload -> FnBuilder -> FnGraph
finishRoot termOp termSrcs termArg b =
  let rid = b.curRgn.rgnId
      (termId, b1) = allocRaw termOp 0 TUnit rid termSrcs termArg b
      sealed = MkRegionNode rid Nothing RgnFnBody (reverse b1.curRgn.paramsRev) (reverse b1.curRgn.stmtsRev) termId
  in MkFnGraph b1.fnName b1.fnParams b1.fnRetTy 0 (reverse b1.nodesRev) (reverse (sealed :: b1.finishedRgnsRev))

appendStmt : UOpId -> FnBuilder -> FnBuilder
appendStmt uid = { curRgn $= { stmtsRev $= (uid ::) } }

emitPure : PureKey -> Op -> Ty -> List UOpId -> ArgPayload -> FnBuilder -> (UOpId, FnBuilder)
emitPure key op ty srcs arg b =
  case lookupScope key b.scopes of
    Just existing => (existing, b)
    Nothing =>
      let (uid, b1) = allocRaw op 0 ty b.curRgn.rgnId srcs arg b
          b2 = { scopes := insertScope key uid b1.scopes } b1
      in (uid, if isHeapReadKey key then appendStmt uid b2 else b2)

emitStmt : Op -> Ty -> List UOpId -> ArgPayload -> FnBuilder -> (UOpId, FnBuilder)
emitStmt op ty srcs arg b =
  let b0 = if opWritesMemory op then { scopes := evictHeapReads b.scopes } b else b
      (uid, b1) = allocRaw op 0 ty b0.curRgn.rgnId srcs arg b0
  in (uid, appendStmt uid b1)

public export
emitConst : ConstVal -> FnBuilder -> (UOpId, FnBuilder)
emitConst CEmptyBuilder = emitStmt OpConst TBuilder [] (ArgConst CEmptyBuilder)
emitConst cv            = emitPure (PKConst cv) OpConst (constTy cv) [] (ArgConst cv)
public export
emitAlu : AluOp -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitAlu aop ty srcs = emitPure (PKAlu aop ty srcs) OpAlu ty srcs (ArgAlu aop)
public export
emitCast : CastOp -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCast cop dstTy src = emitPure (PKCast cop dstTy src) OpCast dstTy [src] (ArgCast cop)
public export
emitWhere : Ty -> UOpId -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitWhere ty c t f = emitPure (PKWhere ty c t f) OpWhere ty [c, t, f] ArgNone
public export
emitField : Nat -> Nat -> Nat -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitField sid cid fidx fty cell = emitPure (PKField sid cid fidx fty cell) OpField fty [cell] (ArgField sid cid fidx)
public export
emitTag : UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitTag cell = emitPure (PKTag cell) OpTag (TInt W32 Unsigned) [cell] ArgNone
public export
emitCon : Nat -> Nat -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCon sid cid []     = emitConst (CAtom sid cid)
emitCon sid cid fields = emitStmt OpCon (TSum sid) fields (ArgCon sid cid 0)
public export
emitGuard : GuardKind -> CrashCause -> Loc -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitGuard gk cc loc ty srcs = emitStmt OpGuard ty srcs (ArgGuard gk cc loc)
public export
emitCall : Nat -> String -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCall fnIdx fnName retTy args = emitStmt OpCall retTy args (ArgCall fnIdx fnName)
public export
emitExtCall : Nat -> String -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitExtCall symId symName retTy args =
  case lookupExtSym symId coreExtSyms of
    Just sym => if extCanHashCons sym
                  then emitPure (PKExtPure symId retTy args) OpExtCall retTy args (ArgExtSym symId symName)
                  else emitStmt OpExtCall retTy args (ArgExtSym symId symName)
    Nothing => emitStmt OpExtCall retTy args (ArgExtSym symId symName)
public export
emitCoreExt : ExtSym -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCoreExt sym = emitExtCall sym.symId sym.name sym.ret
public export
emitRt : RtSym -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitRt sym = emitExtCall sym.symId sym.name sym.retTy
public export
emitRangeStmt : AxisKind -> UOpId -> RegionId -> FnBuilder -> (UOpId, FnBuilder)
emitRangeStmt axis ext bodyR = emitStmt OpRange TUnit [ext] (ArgRange axis bodyR)
public export
emitAllocStmt : AllocKind -> UOpId -> Ty -> FnBuilder -> (UOpId, FnBuilder)
emitAllocStmt kind cnt resTy = emitStmt OpAlloc resTy [cnt] (ArgAlloc kind)
public export
emitLoadStmt : LoadMode -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitLoadStmt mode elemTy srcs = emitStmt OpLoad elemTy srcs (ArgLoad mode)
public export
emitStoreStmt : StoreMode -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStoreStmt mode srcs = emitStmt OpStore TUnit srcs (ArgStore mode)
public export
emitExchangeStmt : Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitExchangeStmt elemTy srcs = emitStmt OpExchange elemTy srcs ArgNone
public export
emitSwapStmt : List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitSwapStmt srcs = emitStmt OpSwap TUnit srcs ArgNone
public export
emitStrConcat : List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStrConcat pieces = emitStmt OpStrConcat TStr pieces ArgNone
public export
emitStrWrite : UOpId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStrWrite bld pieces = emitStmt OpStrWrite TBuilder (bld :: pieces) ArgNone
public export
emitLambdaStmt : Nat -> RegionId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitLambdaStmt closId lamR caps = emitStmt OpLambda (TClosure closId) caps (ArgLambda closId lamR)
public export
emitApplyStmt : UOpId -> List UOpId -> Ty -> FnBuilder -> (UOpId, FnBuilder)
emitApplyStmt clos args resTy = emitStmt OpApply resTy (clos :: args) ArgNone
public export
emitMemoDelayStmt : Ty -> Bool -> RegionId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitMemoDelayStmt resTy isCaf memoR caps = emitStmt OpMemoDelay (TMemo resTy) caps (ArgMemoDelay isCaf memoR)
public export
emitMemoForceStmt : MemoMode -> Loc -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitMemoForceStmt mode loc resTy thunk = emitStmt OpMemoForce resTy [thunk] (ArgMemoForce mode loc)

public export
data LowerTarget = TargetReturn Ty | TargetSubReturn Ty | TargetJoin RegionId Ty | TargetIOReturn Ty

public export
targetTy : LowerTarget -> Ty
targetTy (TargetReturn t) = t; targetTy (TargetSubReturn t) = t; targetTy (TargetJoin _ t) = t; targetTy (TargetIOReturn t) = t

public export
terminateWith : LowerTarget -> UOpId -> (Op, List UOpId, ArgPayload)
terminateWith (TargetJoin jr _) uid = (OpJump, [uid], ArgJump jr)
terminateWith _ uid                 = (OpReturn, [uid], ArgNone)
