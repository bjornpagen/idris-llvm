-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing flat-arena UOp builder.
|||
||| Pure ops hash-cons per lexical scope; heap-reading pure ops also anchor in
||| `stmts` and evict across memory-writing barriers. Isolated regions swap in
||| a fresh pure scope stack so outer pure nodes cannot leak across boundaries.
module Front.Builder

import Data.List
import public Front.Lower.Premise
import Data.SortedMap
import Libraries.Data.IntMap
import UOp.Arena
import UOp.Bits
import public UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

compareWidth : Width -> Width -> Ordering
compareWidth a b = compare (widthBits a) (widthBits b)

compareSign : Signedness -> Signedness -> Ordering
compareSign Signed   Signed   = EQ
compareSign Signed   Unsigned = LT
compareSign Unsigned Signed   = GT
compareSign Unsigned Unsigned = EQ

comparePacked4 : Packed4Kind -> Packed4Kind -> Ordering
comparePacked4 a b = compare (packed4Code a) (packed4Code b)

compareMode : OwnershipMode -> OwnershipMode -> Ordering
compareMode a b = compare (ownershipCode a) (ownershipCode b)

mutual
  export
  compareTy : Ty -> Ty -> Ordering
  compareTy a b = case compare (tyTag a) (tyTag b) of
    EQ => compareSame a b
    o  => o
    where
      compareSame : Ty -> Ty -> Ordering
      compareSame (TInt w1 s1)   (TInt w2 s2)   = case compareWidth w1 w2 of EQ => compareSign s1 s2; o => o
      compareSame (TSum x)       (TSum y)       = compare x y
      compareSame (TProd xs)     (TProd ys)     = compareTyList xs ys
      compareSame (TArray r1 x)  (TArray r2 y)  = case compare r1 r2 of EQ => compareTy x y; o => o
      compareSame (TLArray r1 x) (TLArray r2 y) = case compare r1 r2 of EQ => compareTy x y; o => o
      compareSame (TIORef x)     (TIORef y)     = compareTy x y
      compareSame (TIOArray x)   (TIOArray y)   = compareTy x y
      compareSame (TClosure x)   (TClosure y)   = compare x y
      compareSame (TMemo x)      (TMemo y)      = compareTy x y
      compareSame (THolePtr x)   (THolePtr y)   = compareTy x y
      compareSame (TForeign x)   (TForeign y)   = compare x y
      compareSame (TPacked4 x)   (TPacked4 y)   = comparePacked4 x y
      compareSame (TVec n1 x)    (TVec n2 y)    = case compare n1 n2 of EQ => compareTy x y; o => o
      compareSame _              _              = EQ

  compareTyList : List Ty -> List Ty -> Ordering
  compareTyList []        []        = EQ
  compareTyList []        (_ :: _)  = LT
  compareTyList (_ :: _)  []        = GT
  compareTyList (x :: xs) (y :: ys) = case compareTy x y of EQ => compareTyList xs ys; o => o

compareParamList : List (Ty, OwnershipMode) -> List (Ty, OwnershipMode) -> Ordering
compareParamList []        []        = EQ
compareParamList []        (_ :: _)  = LT
compareParamList (_ :: _)  []        = GT
compareParamList ((t1, m1) :: xs) ((t2, m2) :: ys) =
  case compareTy t1 t2 of
    EQ => case compareMode m1 m2 of
            EQ => compareParamList xs ys
            o  => o
    o  => o

||| Structural key for closure family signatures including per-parameter
||| ownership modes, preventing linear vs unrestricted closure family collisions.
public export
record ClosSigKey where
  constructor MkClosSigKey
  sigParams : List (Ty, OwnershipMode)
  sigRet    : Ty

public export
Eq ClosSigKey where
  a == b = a.sigParams == b.sigParams && a.sigRet == b.sigRet

public export
Ord ClosSigKey where
  compare a b = case compareParamList a.sigParams b.sigParams of
    EQ => compareTy a.sigRet b.sigRet
    o  => o

||| Sealed verified closure family handle pairing a closure ID with its
||| registered parameter signature `(Ty, OwnershipMode)` and return type.
||| Its constructor is private to `Front.Builder` and minted exclusively via `ClosTable`.
export
data ClosHandle : Type where
  MkClosHandle : Nat -> List (Ty, OwnershipMode) -> Ty -> ClosHandle

export
(.closId) : ClosHandle -> Nat
(.closId) (MkClosHandle cid _ _) = cid

export
(.argParams) : ClosHandle -> List (Ty, OwnershipMode)
(.argParams) (MkClosHandle _ ps _) = ps

export
(.argTys) : ClosHandle -> List Ty
(.argTys) (MkClosHandle _ ps _) = map Builtin.fst ps

export
(.argModes) : ClosHandle -> List OwnershipMode
(.argModes) (MkClosHandle _ ps _) = map Builtin.snd ps

export
(.retTy) : ClosHandle -> Ty
(.retTy) (MkClosHandle _ _ r) = r

export
Eq ClosHandle where
  a == b = a.closId == b.closId && a.argParams == b.argParams && a.retTy == b.retTy

||| Sealed bidirectional closure-family registry guaranteeing every `ClosHandle`
||| corresponds to a unique registered `(argParams, retTy)` signature.
export
record ClosTable where
  constructor MkClosTable
  nextClos  : Nat
  closIdMap : SortedMap ClosSigKey ClosHandle
  closSigs  : IntMap ClosHandle

export
emptyClosTable : ClosTable
emptyClosTable = MkClosTable 0 SortedMap.empty IntMap.empty

export
mintClosHandle : List (Ty, OwnershipMode) -> Ty -> ClosTable -> (ClosHandle, ClosTable)
mintClosHandle argParams retTy tbl =
  let key = MkClosSigKey argParams retTy in
  case SortedMap.lookup key tbl.closIdMap of
    Just h  => (h, tbl)
    Nothing =>
      let h = MkClosHandle tbl.nextClos argParams retTy
      in (h, { nextClos  := S h.closId
             , closIdMap $= SortedMap.insert key h
             , closSigs  $= IntMap.insert (cast h.closId) h } tbl)

export
lookupClosHandle : Nat -> ClosTable -> Maybe ClosHandle
lookupClosHandle cid tbl = IntMap.lookup (cast cid) tbl.closSigs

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

||| Witness that a `RegionKind` is valid for a nested sub-region (forbidding `RgnFnBody`).
public export
data IsSubRegionKind : RegionKind -> Type where
  SubJoin       : IsSubRegionKind RgnJoin
  SubLoop       : IsSubRegionKind RgnLoop
  SubSwitchArm  : IsSubRegionKind RgnSwitchArm
  SubLambda     : IsSubRegionKind RgnLambda
  SubMemo       : IsSubRegionKind RgnMemo
  SubArrayBody  : IsSubRegionKind RgnArrayBody
  SubRangeBody  : IsSubRegionKind RgnRangeBody
  SubReduceBody : IsSubRegionKind RgnReduceBody
  SubUpdateBody : IsSubRegionKind RgnUpdateBody
  SubWaitResume : IsSubRegionKind RgnWaitResume
  SubWaitCancel : IsSubRegionKind RgnWaitCancel

||| Structural region nesting / terminator / apply-arity error returned instead
||| of silently corrupting the graph.
public export
data RegionError
  = ErrCloseAtRoot
  | ErrFinishWithOpenSub RegionId
  | ErrNonTerminator Op
  | ErrUntrustedUnreachable
  | ErrApplyArityMismatch Nat Nat Nat

public export
Eq RegionError where
  ErrCloseAtRoot                == ErrCloseAtRoot                = True
  ErrFinishWithOpenSub a        == ErrFinishWithOpenSub b        = a == b
  ErrNonTerminator a            == ErrNonTerminator b            = a == b
  ErrUntrustedUnreachable       == ErrUntrustedUnreachable       = True
  ErrApplyArityMismatch c1 e1 g1 == ErrApplyArityMismatch c2 e2 g2 = c1 == c2 && e1 == e2 && g1 == g2
  _                             == _                             = False

public export
Show RegionError where
  show ErrCloseAtRoot = "finishSubRegion called at root region (unbalanced open/close)"
  show (ErrFinishWithOpenSub rid) = "finishRoot called with unclosed sub-region r" ++ show rid
  show (ErrNonTerminator op) = "region terminator requires a RoleTerm op, got " ++ show op
  show ErrUntrustedUnreachable = "untrusted InstUnreachable False is forbidden as a region terminator"
  show (ErrApplyArityMismatch cid expN gotN) =
    "closure apply clos#" ++ show cid ++ " expected " ++ show expN ++ " arg(s), got " ++ show gotN

data ScopeRestore = RestorePop | RestoreIsolated ScopedTable

record OpenRoot where
  constructor MkOpenRoot
  rgnId     : RegionId
  paramsRev : List UOpId
  stmtsRev  : List UOpId

record OpenSub where
  constructor MkOpenSub
  rgnId        : RegionId
  parentId     : RegionId
  kind         : RegionKind
  paramsRev    : List UOpId
  stmtsRev     : List UOpId
  scopeRestore : ScopeRestore

-- Non-empty active region stack: a root region plus zero or more nested
-- sub-regions, each storing its parent ID and scope-restoration rule.
data RegionStack : Type where
  AtRoot : OpenRoot -> RegionStack
  InSub  : OpenSub -> RegionStack -> RegionStack

export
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
  rgnStack        : RegionStack
  scopes          : ScopedTable
  origins         : List (UOpId, Origin)

export
remember : Origin -> UOpId -> FnBuilder -> FnBuilder
remember site uid = { origins $= ((uid, site) ::) }

export
rememberResult : Origin -> FnBuilder -> FnBuilder
rememberResult site b = remember site b.nextNode b

export
sitesFor : Nat -> FnBuilder -> Sites -> Sites
sitesFor fn b sites = foldl (\acc, (u, site) => (fn, u, site) :: acc) sites b.origins

regionIsIsolated : RegionKind -> Bool
regionIsIsolated RgnLambda     = True
regionIsIsolated RgnMemo       = True
regionIsIsolated RgnUpdateBody = True
regionIsIsolated _             = False

curRgnId : RegionStack -> RegionId
curRgnId (AtRoot r)  = r.rgnId
curRgnId (InSub s _) = s.rgnId

setCurParams : List UOpId -> RegionStack -> RegionStack
setCurParams ps (AtRoot r)  = AtRoot ({ paramsRev := ps } r)
setCurParams ps (InSub s u) = InSub ({ paramsRev := ps } s) u

consCurStmt : UOpId -> RegionStack -> RegionStack
consCurStmt uid (AtRoot r)  = AtRoot ({ stmtsRev $= (uid ::) } r)
consCurStmt uid (InSub s u) = InSub ({ stmtsRev $= (uid ::) } s) u

allocRaw : Instruction -> Ty -> RegionId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
allocRaw ins ty home srcs b =
  let uid = b.nextNode; nd = MkUOpNode uid 0 ty home srcs ins
  in (uid, { nextNode := S uid, nodesRev := nd :: b.nodesRev, nodeTys $= IntMap.insert (cast uid) ty } b)

allocParams : RegionId -> Nat -> List (Ty, OwnershipMode) -> FnBuilder -> (List UOpId, FnBuilder)
allocParams _ _ [] b = ([], b)
allocParams rid slot ((ty, mode) :: rest) b =
  let (uid, b1) = allocRaw (InstParam slot mode) ty rid [] b
      (uids, b2) = allocParams rid (S slot) rest b1
  in (uid :: uids, b2)

export
initFnBuilder : String -> List (Ty, OwnershipMode) -> Ty -> (List UOpId, FnBuilder)
initFnBuilder name params retTy =
  let b0 = MkFnBuilder name params retTy 0 1 [] IntMap.empty [] (AtRoot (MkOpenRoot 0 [] [])) [[]] []
      (pIds, b1) = allocParams 0 0 params b0
  in (pIds, { rgnStack $= setCurParams (reverse pIds) } b1)

export
tyOfNode : FnBuilder -> UOpId -> Maybe Ty
tyOfNode b uid = IntMap.lookup (cast uid) b.nodeTys

export
enterSubRegion : (kind : RegionKind) -> {auto 0 _ : IsSubRegionKind kind} ->
                 List (Ty, OwnershipMode) -> FnBuilder -> (RegionId, List UOpId, FnBuilder)
enterSubRegion kind params b =
  let rid = b.nextRgn
      parentId = curRgnId b.rgnStack
      (newScopes, restore) =
        if regionIsIsolated kind
          then ([[]], RestoreIsolated b.scopes)
          else (pushScope b.scopes, RestorePop)
      sub = MkOpenSub rid parentId kind [] [] restore
      b0 = { nextRgn := S rid
           , rgnStack := InSub sub b.rgnStack
           , scopes := newScopes } b
      (pIds, b1) = allocParams rid 0 params b0
  in (rid, pIds, { rgnStack $= setCurParams (reverse pIds) } b1)

public export
RegionEnd : Type
RegionEnd = (Instruction, List UOpId, FnBuilder)

validateTerm : Instruction -> Either RegionError ()
validateTerm (InstUnreachable False) = Left ErrUntrustedUnreachable
validateTerm ins =
  let op = instructionOp ins in
  if opRole op == RoleTerm then Right () else Left (ErrNonTerminator op)

export
finishSubRegion : RegionEnd -> Either RegionError (RegionId, FnBuilder)
finishSubRegion (term, termSrcs, b) = do
  validateTerm term
  case b.rgnStack of
    AtRoot _ => Left ErrCloseAtRoot
    InSub sub parent =>
      let (termId, b1) = allocRaw term TUnit sub.rgnId termSrcs b
          sealed = MkRegionNode sub.rgnId (Just sub.parentId) sub.kind
                     (reverse sub.paramsRev) (reverse sub.stmtsRev) termId
          restoredScopes = case sub.scopeRestore of
            RestorePop        => popScope b1.scopes
            RestoreIsolated s => s
      in Right (sub.rgnId, { finishedRgnsRev := sealed :: b1.finishedRgnsRev
                           , rgnStack := parent
                           , scopes := restoredScopes } b1)

export
finishRoot : RegionEnd -> Either RegionError FnGraph
finishRoot (term, termSrcs, b) = do
  validateTerm term
  case b.rgnStack of
    InSub sub _ => Left (ErrFinishWithOpenSub sub.rgnId)
    AtRoot root =>
      let (termId, b1) = allocRaw term TUnit root.rgnId termSrcs b
          sealed = MkRegionNode root.rgnId Nothing RgnFnBody
                     (reverse root.paramsRev) (reverse root.stmtsRev) termId
      in Right (MkFnGraph b1.fnName b1.fnParams b1.fnRetTy root.rgnId
                  (reverse b1.nodesRev) (reverse (sealed :: b1.finishedRgnsRev)))

appendStmt : UOpId -> FnBuilder -> FnBuilder
appendStmt uid = { rgnStack $= consCurStmt uid }

emitPure : PureKey -> Instruction -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitPure key ins ty srcs b =
  case lookupScope key b.scopes of
    Just existing => (existing, b)
    Nothing =>
      let (uid, b1) = allocRaw ins ty (curRgnId b.rgnStack) srcs b
          b2 = { scopes := insertScope key uid b1.scopes } b1
      in (uid, if isHeapReadKey key then appendStmt uid b2 else b2)

emitStmt : Instruction -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStmt ins ty srcs b =
  let b0 = if instInvalidatesHeapReads ins then { scopes := evictHeapReads b.scopes } b else b
      (uid, b1) = allocRaw ins ty (curRgnId b0.rgnStack) srcs b0
  in (uid, appendStmt uid b1)

export
emitConst : ConstVal -> FnBuilder -> (UOpId, FnBuilder)
emitConst CEmptyBuilder = emitStmt (InstConst CEmptyBuilder) TBuilder []
emitConst cv            = emitPure (PKConst cv) (InstConst cv) (constTy cv) []

export
emitAluUnary : AluOp -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitAluUnary aop ty x = emitPure (PKAlu aop ty [x]) (InstAlu aop) ty [x]

export
emitAluBin : AluOp -> Ty -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitAluBin aop ty x y = emitPure (PKAlu aop ty [x, y]) (InstAlu aop) ty [x, y]

export
emitAluTernary : (aop : AluOp) -> {auto 0 _ : aluArity aop = 3} -> Ty -> UOpId -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitAluTernary aop ty x y z = emitPure (PKAlu aop ty [x, y, z]) (InstAlu aop) ty [x, y, z]

export
emitCast : CastOp -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCast cop dstTy src = emitPure (PKCast cop dstTy src) (InstCast cop) dstTy [src]

export
emitWhere : Ty -> UOpId -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitWhere ty c t f = emitPure (PKWhere ty c t f) InstWhere ty [c, t, f]

export
emitField : Nat -> Nat -> Nat -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitField sid cid fidx fty cell = emitPure (PKField sid cid fidx fty cell) (InstField sid cid fidx) fty [cell]

export
emitTag : UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitTag cell = emitPure (PKTag cell) InstTag (TInt W32 Unsigned) [cell]

export
emitCon : Nat -> Nat -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCon sid cid []     = emitConst (CAtom sid cid)
emitCon sid cid fields = emitStmt (InstCon sid cid 0) (TSum sid) fields

export
emitGuardVal : GuardKind -> CrashCause -> Loc -> Ty -> UOpId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitGuardVal gk cc loc ty val extras = emitStmt (InstGuard gk cc loc) ty (val :: extras)

export
emitCall : Nat -> String -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCall fnIdx fnName = emitStmt (InstCall fnIdx fnName)

export
emitExtCall : Nat -> String -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitExtCall symId symName retTy args =
  let ins = InstExtCall symId symName in
  if maybe False (extCanHashCons . builtinExtSym) (resolveBuiltinSym symId symName)
    then emitPure (PKExtPure symId retTy args) ins retTy args
    else emitStmt ins retTy args

export
emitCoreExt : ExtSym -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCoreExt sym = emitExtCall sym.symId sym.name sym.ret

export
emitRt : RtSym -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitRt sym = emitExtCall sym.symId sym.name sym.retTy

export
emitRangeStmt : AxisKind -> UOpId -> RegionId -> FnBuilder -> (UOpId, FnBuilder)
emitRangeStmt axis ext bodyR = emitStmt (InstRange axis bodyR) TUnit [ext]

export
emitAllocStmt : AllocKind -> UOpId -> Ty -> FnBuilder -> (UOpId, FnBuilder)
emitAllocStmt kind cnt resTy = emitStmt (InstAlloc kind) resTy [cnt]

export
emitLoadRef : LoadMode -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitLoadRef mode ty ref = emitStmt (InstLoad mode) ty [ref]

export
emitLoadBytes : Ty -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitLoadBytes ty buf off = emitStmt (InstLoad LoadUnalignedBytes) ty [buf, off]

export
emitStoreRef : StoreMode -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStoreRef mode ref val = emitStmt (InstStore mode) TUnit [ref, val]

export
emitStoreBytes : UOpId -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStoreBytes buf off val = emitStmt (InstStore StoreUnalignedBytes) TUnit [buf, off, val]

||| Initialization loops use the same extent for allocation and iteration.
export
emitArrayFill : UOpId -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitArrayFill arr idx val = emitStmt (InstStore StoreRaw) TUnit [arr, idx, val]

||| A checked operation cannot carry its guarded offset into another region
||| or supply a different backing array for a subsequent store.
public export
data ArrayAccess = ReadSlot Ty | WriteSlot UOpId | ExchangeSlot Ty UOpId | SwapSlots Ty UOpId

export
emitArrayAccess : Loc -> UOpId -> UOpId -> ArrayAccess -> FnBuilder -> (UOpId, FnBuilder)
emitArrayAccess loc arr i op b =
  let (len, b1) = emitCoreExt (builtinExtSym SymIoArrayLen) [arr] b
      check = \idx => emitGuardVal GuardInBounds CrashIndexOutOfBounds loc ti64 idx [len]
      load = \ty, idx => emitStmt (InstLoad LoadBorrow) ty [arr, idx]
      (x, b2) = check i b1
  in case op of
    ReadSlot ty => load ty x b2
    WriteSlot val => emitArrayFill arr x val b2
    ExchangeSlot ty val => emitStmt (InstExchange ScopeDevice CacheDefault) ty [arr, x, val] b2
    SwapSlots ty j =>
      let (y, b3) = check j b2
          (a, b4) = load ty x b3
          (v, b5) = load ty y b4
          (_, b6) = emitArrayFill arr x v b5
      in (arr, snd (emitArrayFill arr y a b6))

export
emitLambdaHandle : ClosHandle -> RegionId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitLambdaHandle h lamR caps = emitStmt (InstLambda h.closId lamR) (TClosure h.closId) caps

export
data CallbackArg = ExistingClosure UOpId | FreshClosure UOpId

||| Capture the argument and its calling convention together. For an
||| immediate call, the newest lambda allocated while lowering this
||| argument has no previous use and cannot be named by the outer scope.
||| Only its reference transfers. The captured values can still be shared.
export
callbackArg : FnBuilder -> UOpId -> FnBuilder -> CallbackArg
callbackArg before u after = case after.nodesRev of
  MkUOpNode v 0 _ home _ (InstLambda _ _) :: _ =>
    if v == u && u >= before.nextNode && home == curRgnId after.rgnStack
       then FreshClosure u else ExistingClosure u
  _ => ExistingClosure u

export
callbackId : CallbackArg -> UOpId
callbackId (ExistingClosure u) = u
callbackId (FreshClosure u)    = u

export
callbackMode : CallbackArg -> OwnershipMode
callbackMode (ExistingClosure _) = Borrow
callbackMode (FreshClosure _)    = Owned

export
emitApplyHandle : ClosHandle -> UOpId -> List UOpId -> FnBuilder -> Either RegionError (UOpId, FnBuilder)
emitApplyHandle h clos args b =
  let expN = length h.argParams
      gotN = length args
  in if gotN == expN
       then Right (emitStmt InstApply h.retTy (clos :: args) b)
       else Left (ErrApplyArityMismatch h.closId expN gotN)

export
emitMemoDelayStmt : Ty -> Bool -> RegionId -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitMemoDelayStmt resTy isCaf memoR = emitStmt (InstMemoDelay isCaf memoR) (TMemo resTy)

export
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
