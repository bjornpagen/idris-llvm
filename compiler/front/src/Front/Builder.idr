-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing flat-arena UOp builder.
|||
||| Scalar recipes share within a lexical scope. Reads, guards and calls
||| bind their result in order. A child inherits the parent's bindings and
||| recipes together, unless it runs in isolation.
module Front.Builder

import Data.List
import Front.Diag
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

data LocalDef = Input BlockArg | Defined UOpNode

bindingId : LocalDef -> UOpId
bindingId (Input arg) = arg.argId
bindingId (Defined nd) = nd.nodeId

bindingTy : LocalDef -> Ty
bindingTy (Input arg) = arg.argTy
bindingTy (Defined nd) = nd.ty

record OpenRegion where
  constructor MkOpenRegion
  rgnId     : RegionId
  args      : List BlockArg
  spineRev  : List SpineItem
  bindings  : IntMap LocalDef
  scopes    : ScopedTable

data Parents = AtRoot | InSub RegionKind OpenRegion Parents

export
record FnBuilder where
  constructor MkFnBuilder
  fnName          : String
  fnRetTy         : Ty
  nextNode        : UOpId
  nextRgn         : RegionId
  nodesRev        : List UOpNode
  finishedRgnsRev : List RegionNode
  current         : OpenRegion
  parents         : Parents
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

-- Arguments occupy SSA IDs, never scheduled instructions. Only the current
-- region can gain bindings. Closing it restores the exact parent snapshot.
openRegion : RegionId -> List (Ty, OwnershipMode) -> UOpId ->
             IntMap LocalDef -> ScopedTable -> (OpenRegion, UOpId)
openRegion rid params start outer scopes =
  let (args, next, env) = bindArgs params start outer
  in (MkOpenRegion rid args [] env scopes, next)
  where
    bindArgs : List (Ty, OwnershipMode) -> UOpId -> IntMap LocalDef ->
               (List BlockArg, UOpId, IntMap LocalDef)
    bindArgs [] uid env = ([], uid, env)
    bindArgs ((ty, mode) :: rest) uid env =
      let arg = MkBlockArg uid 0 ty mode
          (args, next, env') = bindArgs rest (S uid) (IntMap.insert (cast uid) (Input arg) env)
      in (arg :: args, next, env')

export
initFnBuilder : String -> List (Ty, OwnershipMode) -> Ty -> (List UOpId, FnBuilder)
initFnBuilder name params retTy =
  let (root, next) = openRegion 0 params 0 IntMap.empty [[]]
  in (map argId root.args, MkFnBuilder name retTy next 1 [] [] root AtRoot [])

binding : FnBuilder -> UOpId -> Maybe LocalDef
binding b uid = do
  val <- IntMap.lookup (cast uid) b.current.bindings
  -- The dense map uses machine Int keys. The SSA identity is the full Nat.
  if bindingId val == uid then Just val else Nothing

export
tyOfNode : FnBuilder -> UOpId -> Maybe Ty
tyOfNode b uid = bindingTy <$> binding b uid

export
enterSubRegion : (kind : RegionKind) -> {auto 0 _ : IsSubRegionKind kind} ->
                 List (Ty, OwnershipMode) -> FnBuilder -> (RegionId, List UOpId, FnBuilder)
enterSubRegion kind params b =
  let rid = b.nextRgn
      (env, scopes) = if isIsolatedKind kind then (IntMap.empty, [[]])
                        else (b.current.bindings, pushScope b.current.scopes)
      (sub, next) = openRegion rid params b.nextNode env scopes
  in (rid, map argId sub.args, { nextRgn := S rid, nextNode := next, current := sub
                             , parents := InSub kind b.current b.parents } b)

public export
RegionEnd : Type
RegionEnd = (Instruction, List UOpId, FnBuilder)

validateTerm : Instruction -> Either RegionError ()
validateTerm (InstUnreachable False) = Left ErrUntrustedUnreachable
validateTerm ins =
  let op = instructionOp ins in
  if opRole op == RoleTerm then Right () else Left (ErrNonTerminator op)

seal : OpenRegion -> Maybe RegionId -> RegionKind -> UOpId -> RegionNode
seal r parent kind term =
  regionFromSpine r.rgnId parent kind r.args (reverse r.spineRev) term

declare : RegionKind -> RegionId -> OpenRegion -> OpenRegion
declare kind rid parent =
  if kind == RgnJoin || kind == RgnLoop
     then { spineRev $= (Declare rid ::) } parent
     else parent

export
finishSubRegion : RegionEnd -> Either RegionError (RegionId, FnBuilder)
finishSubRegion (term, termSrcs, b) = do
  validateTerm term
  case b.parents of
    AtRoot => Left ErrCloseAtRoot
    InSub kind parent rest =>
      let sub = b.current
          nd = MkUOpNode b.nextNode 0 TUnit sub.rgnId termSrcs term
          sealed = seal sub (Just parent.rgnId) kind b.nextNode
      in Right (sub.rgnId, { finishedRgnsRev $= (sealed ::), nodesRev $= (nd ::)
                           , nextNode $= S, parents := rest
                           , current := declare kind sub.rgnId parent } b)

export
finishRoot : RegionEnd -> Either RegionError FnGraph
finishRoot (term, termSrcs, b) = do
  validateTerm term
  case b.parents of
    InSub _ _ _ => Left (ErrFinishWithOpenSub b.current.rgnId)
    AtRoot =>
      let root = b.current
          nd = MkUOpNode b.nextNode 0 TUnit root.rgnId termSrcs term
          sealed = seal root Nothing RgnFnBody b.nextNode
      in Right (MkFnGraph b.fnName b.fnRetTy root.rgnId
                  (reverse (nd :: b.nodesRev)) (reverse (sealed :: b.finishedRgnsRev)))

define : UOpNode -> OpenRegion -> FnBuilder -> (UOpId, FnBuilder)
define nd scope b =
  let here = { bindings $= IntMap.insert (cast nd.nodeId) (Defined nd) } scope
  in (nd.nodeId, { nextNode $= S, nodesRev $= (nd ::), current := here } b)

emitPure : PureKey -> FnBuilder -> (UOpId, FnBuilder)
emitPure key b =
  case lookupScope key b.current.scopes of
    Just existing => (existing, b)
    Nothing => define (recipeNode b.nextNode b.current.rgnId key)
                      ({ scopes $= insertScope key b.nextNode } b.current) b

emitStmt : Instruction -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStmt ins ty srcs b =
  let nd = MkUOpNode b.nextNode 0 ty b.current.rgnId srcs ins
  in define nd ({ spineRev $= (Execute b.nextNode ::) } b.current) b

export
emitConst : ConstVal -> FnBuilder -> (UOpId, FnBuilder)
emitConst CEmptyBuilder = emitStmt (InstConst CEmptyBuilder) TBuilder []
emitConst cv            = emitPure (PKConst cv)

badOperand : Loc -> String -> FrontErr
badOperand loc msg = ErrDiag (MkDiag RefType msg loc "check the primitive's operands and their types")

resolveOperand : Loc -> FnBuilder -> UOpId -> Either FrontErr LocalDef
resolveOperand loc b uid = case binding b uid of
  Just val => Right val
  Nothing => Left (badOperand loc ("value v" ++ show uid ++ " is not available in " ++ b.fnName))

-- A literal or the result of the very same unary check carries its own
-- evidence. No fact is attached to the unchecked source of the guard.
established : GuardKind -> LocalDef -> Bool
established kind (Defined nd) = case (kind, nd.instr) of
  (GuardNonZero, InstConst c) => nonZeroLiteral c
  (GuardNonZero, InstGuard GuardNonZero _ _) => True
  (GuardFinite, InstConst (CF64 bits)) => isFiniteF64Bits bits
  (GuardFinite, InstGuard GuardFinite _ _) => True
  _ => False
established _ (Input _) = False

guardValue : GuardKind -> CrashCause -> Loc -> LocalDef -> List UOpId ->
             FnBuilder -> Either FrontErr (UOpId, FnBuilder)
guardValue kind cause loc v extras b = do
  let ty = bindingTy v
  ts <- traverse (map bindingTy . resolveOperand loc b) extras
  if not (guardTypesOk kind (ty :: ts) ty)
    then Left (badOperand loc ("invalid " ++ guardKindName kind ++ " guard on " ++ show (ty :: ts)))
    else if established kind v then Right (bindingId v, b)
         else Right (emitStmt (InstGuard kind cause loc) ty (bindingId v :: extras) b)

||| The first operand fixes the result type, even for a guard emitted
||| solely to preserve the original crash.
export
emitGuardVal : GuardKind -> CrashCause -> Loc -> UOpId -> List UOpId ->
               FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitGuardVal kind cause loc val extras b = do
  v <- resolveOperand loc b val
  guardValue kind cause loc v extras b

||| Dynamic primitives and clock projections use one typing decision.
||| Only the division alternative needs evidence about its second operand.
export
emitPrimAlu : Loc -> AluOp -> Ty -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitPrimAlu loc op ty ids b = do
  vals <- traverse (resolveOperand loc b) ids
  let ts = map bindingTy vals
  case decideAluTyping op ts ty of
    Nothing => Left (badOperand loc ("invalid " ++ aluOpName op ++ " on " ++ show ts ++ " returning " ++ show ty))
    Just (ATDiv _) => case vals of
      [x, y] => do
        (rhs, b1) <- guardValue GuardNonZero CrashDivisionByZero loc y [] b
        Right (emitPure (PKAlu op ty [bindingId x, rhs]) b1)
      _ => Left (badOperand loc "integer division requires two operands")
    Just _ => Right (emitPure (PKAlu op ty ids) b)

castValue : Loc -> CastOp -> Ty -> LocalDef -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
castValue loc cop dstTy v b = do
  let srcTy = bindingTy v
  Just _ <- pure (decideCastTyping cop srcTy dstTy)
    | Nothing => Left (badOperand loc ("invalid " ++ show cop ++ " from " ++ show srcTy ++ " to " ++ show dstTy))
  (uid, b1) <- case cop of
    CastFPToSI => guardValue GuardFinite CrashNonFiniteCast loc v [] b
    CastFPToUI => guardValue GuardFinite CrashNonFiniteCast loc v [] b
    _ => Right (bindingId v, b)
  Right $ if scalarCast srcTy dstTy then emitPure (PKCast cop dstTy uid) b1
          else emitStmt (InstCast cop) dstTy [uid] b1

export
emitCast : Loc -> CastOp -> Ty -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCast loc cop dstTy src b = do
  v <- resolveOperand loc b src
  castValue loc cop dstTy v b

||| Use the actual source width and interpretation even for identity casts.
export
emitIntConvert : Loc -> Width -> Signedness -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitIntConvert loc w s src b = do
  v <- resolveOperand loc b src
  let convert = \op => castValue loc op (TInt w s) v b
  case bindingTy v of
    TInt from sign => case compareWidth from w of
      EQ => if sign == s then Right (src, b) else convert CastBitcast
      LT => convert (case sign of Signed => CastSExt; Unsigned => CastZExt)
      GT => convert CastTrunc
    t => Left (badOperand loc ("expected integer input, got " ++ show t))

export
emitWhere : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitWhere loc c t f b = do
  testTy <- bindingTy <$> resolveOperand loc b c
  ty <- bindingTy <$> resolveOperand loc b t
  alt <- bindingTy <$> resolveOperand loc b f
  if testTy /= TBool || ty /= alt
    then Left (badOperand loc ("invalid selection on " ++ show [testTy, ty, alt]))
    else Right $ if isManagedTy ty then emitStmt InstWhere ty [c,t,f] b
                 else emitPure (PKWhere ty c t f) b

export
emitField : Nat -> Nat -> Nat -> Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitField sid cid fidx fty cell = emitStmt (InstField sid cid fidx) fty [cell]

export
emitTag : UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitTag cell = emitStmt InstTag (TInt W32 Unsigned) [cell]

export
emitCon : Nat -> Nat -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCon sid cid []     = emitConst (CAtom sid cid)
emitCon sid cid fields = emitStmt (InstCon sid cid 0) (TSum sid) fields

export
emitCall : Nat -> String -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitCall fnIdx fnName = emitStmt (InstCall fnIdx fnName)

export
emitExtCall : Nat -> String -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitExtCall symId symName = emitStmt (InstExtCall symId symName)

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
emitArrayAccess : Loc -> UOpId -> UOpId -> ArrayAccess -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitArrayAccess loc arr i op b = do
  let (len, b1) = emitCoreExt (builtinExtSym SymIoArrayLen) [arr] b
      check = \idx => emitGuardVal GuardInBounds CrashIndexOutOfBounds loc idx [len]
      load = \ty, idx => emitStmt (InstLoad LoadBorrow) ty [arr, idx]
  (x, b2) <- check i b1
  case op of
    ReadSlot ty => Right (load ty x b2)
    WriteSlot val => Right (emitArrayFill arr x val b2)
    ExchangeSlot ty val => Right (emitStmt (InstExchange ScopeDevice CacheDefault) ty [arr, x, val] b2)
    SwapSlots ty j => do
      (y, b3) <- check j b2
      let (a, b4) = load ty x b3
          (v, b5) = load ty y b4
          (_, b6) = emitArrayFill arr x v b5
      Right (arr, snd (emitArrayFill arr y a b6))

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
    if v == u && u >= before.nextNode && home == after.current.rgnId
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
