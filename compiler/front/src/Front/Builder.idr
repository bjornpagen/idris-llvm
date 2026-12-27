-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing flat-arena UOp builder.
|||
||| Scalar recipes share within a lexical scope. Reads, guards and calls
||| bind their result in order. A child inherits the parent's bindings and
||| recipes together, unless it runs in isolation.
module Front.Builder

import Core.Name
import Data.List
import Data.Maybe
import Front.Diag
import public Front.Lower.Premise
import Data.SortedMap
import Libraries.Data.IntMap
import UOp.Arena
import UOp.Bits
import public UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.RewritePure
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
      compareSame (TFin a)       (TFin b)       = compare a b
      compareSame (TSum x)       (TSum y)       = compare x y
      compareSame (TProd xs)     (TProd ys)     = compareTyList xs ys
      compareSame (TArray r1 x)  (TArray r2 y)  = case compare r1 r2 of EQ => compareTy x y; o => o
      compareSame (TLArray r1 x) (TLArray r2 y) = case compare r1 r2 of EQ => compareTy x y; o => o
      compareSame (TIORef x)     (TIORef y)     = compareTy x y
      compareSame (TIOArray x)   (TIOArray y)   = compareTy x y
      compareSame (TClosure x)   (TClosure y)   = compare x y
      compareSame (TMemo x)      (TMemo y)      = compareTy x y
      compareSame (THolePtr x)   (THolePtr y)   = compareTy x y
      compareSame (TPacked4 x)   (TPacked4 y)   = comparePacked4 x y
      compareSame (TVec n1 x)    (TVec n2 y)    = case compare n1 n2 of EQ => compareTy x y; o => o
      compareSame _              _              = EQ

  compareTyList : List Ty -> List Ty -> Ordering
  compareTyList []        []        = EQ
  compareTyList []        (_ :: _)  = LT
  compareTyList (_ :: _)  []        = GT
  compareTyList (x :: xs) (y :: ys) = case compareTy x y of EQ => compareTyList xs ys; o => o

||| Each application consumes one source argument. Only a runtime
||| binder contributes an operand to the closure calling convention.
public export
data ClosBinder = ErasedBinder | RuntimeBinder Ty OwnershipMode

public export
Eq ClosBinder where
  ErasedBinder == ErasedBinder = True
  RuntimeBinder t m == RuntimeBinder u n = t == u && m == n
  _ == _ = False

Ord ClosBinder where
  compare ErasedBinder ErasedBinder = EQ
  compare ErasedBinder (RuntimeBinder {}) = LT
  compare (RuntimeBinder {}) ErasedBinder = GT
  compare (RuntimeBinder t m) (RuntimeBinder u n) = case compareTy t u of
    EQ => compareMode m n
    o => o

record ClosSigKey where
  constructor MkClosSigKey
  sigBinder : ClosBinder
  sigRet    : Ty

Eq ClosSigKey where
  a == b = a.sigBinder == b.sigBinder && a.sigRet == b.sigRet

Ord ClosSigKey where
  compare a b = case compare a.sigBinder b.sigBinder of
    EQ => compareTy a.sigRet b.sigRet
    o  => o

||| Only the registry can pair a family ID with its signature.
export
data ClosHandle : Type where
  MkClosHandle : Nat -> ClosSigKey -> ClosHandle

export
(.closId) : ClosHandle -> Nat
(.closId) (MkClosHandle cid _) = cid

export
(.closBinder) : ClosHandle -> ClosBinder
(.closBinder) (MkClosHandle _ k) = k.sigBinder

export
(.argParams) : ClosHandle -> List (Ty, OwnershipMode)
(.argParams) h = case h.closBinder of
  ErasedBinder => []
  RuntimeBinder t m => [(t, m)]

export
(.retTy) : ClosHandle -> Ty
(.retTy) (MkClosHandle _ k) = k.sigRet

export
Eq ClosHandle where
  MkClosHandle i a == MkClosHandle j b = i == j && a == b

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
mintClosHandle : ClosBinder -> Ty -> ClosTable -> (ClosHandle, ClosTable)
mintClosHandle arg retTy tbl =
  let key = MkClosSigKey arg retTy in
  case SortedMap.lookup key tbl.closIdMap of
    Just h  => (h, tbl)
    Nothing =>
      let h = MkClosHandle tbl.nextClos key
      in (h, { nextClos  := S h.closId
             , closIdMap $= SortedMap.insert key h
             , closSigs  $= IntMap.insert (cast h.closId) h } tbl)

export
lookupClosHandle : Nat -> ClosTable -> Maybe ClosHandle
lookupClosHandle cid tbl = IntMap.lookup (cast cid) tbl.closSigs

||| Emit each registered family once, in ascending family ID order.
export
closureSignatures : ClosTable -> Maybe ClosEnv
closureSignatures tbl = collect 0 (IntMap.values tbl.closSigs) []
  where
    collect : Nat -> List ClosHandle -> ClosEnv -> Maybe ClosEnv
    collect next [] acc = if next == tbl.nextClos then Just (reverse acc) else Nothing
    collect next (h :: hs) acc =
      if h.closId == next
         then collect (S next) hs (MkClosSig h.argParams h.retTy :: acc)
         else Nothing

||| A specialization reserves its complete signature before lowering the
||| body. Recursive and ordinary calls both use that reservation.
public export
record CtorInfo where
  constructor MkCtorInfo
  ctorSum      : Nat
  ctorName     : Name
  ctorId       : Nat
  arity        : Nat
  erasedPos    : List Bool
  fieldTys     : List Ty
  isImpossible : Bool

public export
record FnInfo where
  constructor MkFnInfo
  fnId        : FnId
  mangledName : String
  paramTys    : List (Ty, OwnershipMode)
  retTy       : Ty

||| Structural region nesting / terminator / apply-arity error returned instead
||| of silently corrupting the graph.
public export
data RegionError
  = ErrCloseAtRoot
  | ErrFinishWithOpenSub RegionId
  | ErrMissingValue UOpId
  | ErrSignature String (List Ty) (List Ty)
  | ErrBinding String

public export
Show RegionError where
  show ErrCloseAtRoot = "finishSubRegion called at root region (unbalanced open/close)"
  show (ErrFinishWithOpenSub rid) = "finishRoot called with unclosed sub-region r" ++ show rid
  show (ErrMissingValue uid) = "value v" ++ show uid ++ " is not in scope"
  show (ErrSignature name want got) = name ++ " expected " ++ show want ++ ", got " ++ show got
  show (ErrBinding msg) = msg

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
  result    : Ty
  args      : List BlockArg
  stepsRev  : List UOpId
  bindings  : SortedMap UOpId LocalDef
  recipes   : SortedMap PureKey UOpId

data Body = Arm | LambdaBody ClosHandle (List UOpId) | MemoBody Ty (List UOpId) | ArrayBody UOpId

bodyKind : Body -> RegionKind
bodyKind Arm = RgnSwitchArm
bodyKind (LambdaBody _ _) = RgnLambda
bodyKind (MemoBody _ _) = RgnMemo
bodyKind (ArrayBody _) = RgnArrayBody

data Parents = AtRoot | InSub Body OpenRegion Parents

export
record FnBuilder where
  constructor MkFnBuilder
  self            : FnInfo
  nextNode        : Bound Definitions
  nextRgn         : Bound Regions
  nodesRev        : List UOpNode
  finishedRgnsRev : List RegionNode
  current         : OpenRegion
  parents         : Parents
  origins         : List (UOpId, Origin)

-- What the next node to be emitted will be called.
nextId : FnBuilder -> UOpId
nextId b = fst (allot b.nextNode)

export
remember : Origin -> UOpId -> FnBuilder -> FnBuilder
remember site uid = { origins $= ((uid, site) ::) }

export
rememberResult : Origin -> FnBuilder -> FnBuilder
rememberResult site b = remember site (nextId b) b

export
sitesFor : FnBuilder -> Sites
sitesFor b = foldl (\acc, (u, site) => (b.self.fnId, u, site) :: acc) [] b.origins

-- Arguments occupy SSA IDs, never scheduled instructions. Only the current
-- region can gain bindings. Closing it restores the exact parent snapshot.
openRegion : RegionId -> Ty -> List (Ty, OwnershipMode) -> Bound Definitions ->
             SortedMap UOpId LocalDef -> SortedMap PureKey UOpId -> (OpenRegion, Bound Definitions)
openRegion rid result params start outer recipes =
  let (args, next, env) = bindArgs params start outer
  in (MkOpenRegion rid result args [] env recipes, next)
  where
    bindArgs : List (Ty, OwnershipMode) -> Bound Definitions -> SortedMap UOpId LocalDef ->
               (List BlockArg, Bound Definitions, SortedMap UOpId LocalDef)
    bindArgs [] end env = ([], end, env)
    bindArgs ((ty, mode) :: rest) end env =
      let (uid, end') = allot end
          arg = MkBlockArg uid ty mode
          (args, next, env') = bindArgs rest end' (SortedMap.insert uid (Input arg) env)
      in (arg :: args, next, env')

export
initFnBuilder : FnInfo -> (List UOpId, FnBuilder)
initFnBuilder info =
  let (rid, rgns) = allot emptyBound
      (root, next) = openRegion rid info.retTy info.paramTys emptyBound SortedMap.empty SortedMap.empty
  in (map argId root.args, MkFnBuilder info next rgns [] [] root AtRoot [])

binding : FnBuilder -> UOpId -> Maybe LocalDef
binding b uid = SortedMap.lookup uid b.current.bindings

export
tyOfNode : FnBuilder -> UOpId -> Maybe Ty
tyOfNode b uid = bindingTy <$> binding b uid

export
builderFn : FnBuilder -> FnId
builderFn b = b.self.fnId

-- For the text of a fault; `builderFn` says which function it is.
export
builderFnName : FnBuilder -> String
builderFnName b = b.self.mangledName

export
builderRegionId : FnBuilder -> RegionId
builderRegionId b = b.current.rgnId

export
builderStepsRev : FnBuilder -> List UOpId
builderStepsRev b = b.current.stepsRev

-- A call between a witness and this import could split them into separate
-- continuations. Reuse only an adjacent extent or extent-and-guard pair.
export
establishedPrefix : FnBuilder -> UOpId -> UOpId -> Bool
establishedPrefix b buf n = case b.current.stepsRev of
  [] => False
  last :: older => last == n && bufferPrefix (recent (head' older)) buf n
  where
    recent : Maybe UOpId -> UOpId -> Maybe UOpNode
    recent prior u = do
      guard (n == u || prior == Just u)
      Defined nd <- binding b u | _ => Nothing
      Just nd

operandTypes : FnBuilder -> List UOpId -> Either RegionError (List Ty)
operandTypes b = traverse (\u => maybe (Left (ErrMissingValue u)) Right (tyOfNode b u))

checkOperands : FnBuilder -> List UOpId -> List Ty -> Lazy String -> Either RegionError ()
checkOperands b ids expected label = do
  actual <- operandTypes b ids
  unless (actual == expected) $ Left (ErrSignature label expected actual)

badOperand : Loc -> String -> FrontErr
badOperand loc msg = refuseAt RefType loc msg "check the primitive's operands and their types"

atSite : Loc -> Either RegionError a -> Either FrontErr a
atSite loc = either (Left . badOperand loc . show) Right

enter : Body -> Ty -> List (Ty, OwnershipMode) -> FnBuilder -> (List UOpId, FnBuilder)
enter body ret params b =
  let (env, recipes) = if not (isIsolatedKind (bodyKind body)) then (b.current.bindings, b.current.recipes)
                         else (SortedMap.empty, SortedMap.empty)
      (rid, rgns) = allot b.nextRgn
      (sub, next) = openRegion rid ret params b.nextNode env recipes
  in (map argId sub.args, { nextRgn := rgns, nextNode := next, current := sub
                          , parents := InSub body b.current b.parents } b)

export
enterArm : FnBuilder -> FnBuilder
enterArm b = snd (enter Arm b.current.result [] b)

-- Resolve the environment before entering isolation. The same captures
-- that determine the parameter types will be stored when the body closes.
enterCaptured : Loc -> (List UOpId -> Body) -> Ty -> List (Ty, OwnershipMode) ->
                List (UOpId, Ty) -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
enterCaptured loc body ret params captures b = atSite loc $ do
  let (ids, expected) = unzip captures
  checkOperands b ids expected "captures"
  pure (enter (body ids) ret (params ++ map (\ty => (ty, Owned)) expected) b)

export
enterLambda : Loc -> ClosHandle -> List (UOpId, Ty) -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
enterLambda loc h = enterCaptured loc (LambdaBody h) h.retTy h.argParams

export
enterMemo : Loc -> Ty -> List (UOpId, Ty) -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
enterMemo loc ty = enterCaptured loc (MemoBody ty) ty []

-- A tail call carries the reserved signature until the actual result
-- destination and all its arguments can be checked together.
public export
data RegionExit
  = YieldValue UOpId
  | BranchOn UOpId (List (Integer, RegionId)) RegionId
  | TailTo FnInfo (List UOpId)
  | CrashAt CrashCause Loc
  | CrashMessage Loc UOpId

public export
RegionEnd : Type
RegionEnd = (RegionExit, FnBuilder)

checkedCall : FnBuilder -> FnInfo -> List UOpId -> Ty -> CallKind -> Either RegionError ()
checkedCall b info ids ret kind = do
  ts <- operandTypes b ids
  let sig = MkFnSig info.fnId info.paramTys info.retTy
  either (Left . ErrBinding . show) Right
    (checkSignature (nextId b) sig ts ret kind)

terminal : RegionExit -> FnBuilder -> Either RegionError UOpNode
terminal exit b =
  let uid = nextId b; home = b.current.rgnId in case exit of
    YieldValue u => do
      checkOperands b [u] [b.current.result] "return"
      pure (mkTermNode uid home [u] InstReturn).node
    BranchOn u arms def => do
      [t] <- operandTypes b [u] | _ => Left (ErrMissingValue u)
      unless (isScrutTyBool t) $ Left (ErrBinding ("invalid switch on " ++ show t))
      pure (mkTermNode uid home [u] (InstSwitch arms def)).node
    TailTo info args => do
      checkedCall b info args b.current.result TailCall
      pure (mkTermNode uid home args (InstTailCall info.fnId)).node
    CrashAt cause loc => crash cause loc []
    CrashMessage loc u => crash CrashUserMessage loc [u]
  where
    crash : CrashCause -> Loc -> List UOpId -> Either RegionError UOpNode
    crash cause loc ids = do
      ts <- operandTypes b ids
      unless (crashTypesOk cause ts) $ Left (ErrBinding ("invalid operand for " ++ crashCauseName cause))
      pure (mkTermNode (nextId b) b.current.rgnId ids (InstCrash cause loc)).node

seal : OpenRegion -> Maybe RegionId -> RegionKind -> UOpId -> RegionNode
seal r parent kind term = MkRegionNode r.rgnId parent kind r.args [] (reverse r.stepsRev) term

close : RegionEnd -> Either RegionError (Body, RegionId, FnBuilder)
close (exit, b) = do
  InSub body parent rest <- pure b.parents | AtRoot => Left ErrCloseAtRoot
  nd <- terminal exit b
  let sub = b.current
      sealed = seal sub (Just parent.rgnId) (bodyKind body) nd.nodeId
  Right (body, sub.rgnId, { finishedRgnsRev $= (sealed ::), nodesRev $= (nd ::)
                          , nextNode $= snd . allot, parents := rest, current := parent } b)

export
finishSubRegion : RegionEnd -> Either RegionError (RegionId, FnBuilder)
finishSubRegion term = do
  (Arm, rid, b) <- close term | _ => Left (ErrBinding "expected switch arm")
  pure (rid, b)

export
finishRoot : RegionEnd -> Either RegionError FnGraph
finishRoot (exit, b) = do
  case b.parents of
    InSub _ _ _ => Left (ErrFinishWithOpenSub b.current.rgnId)
    AtRoot => do
      nd <- terminal exit b
      let root = b.current
          sealed = seal root Nothing RgnFnBody nd.nodeId
      Right (MkFnGraph b.self.fnId b.self.mangledName root.result root.rgnId
                  (reverse (nd :: b.nodesRev)) (reverse (sealed :: b.finishedRgnsRev)))

define : UOpNode -> OpenRegion -> FnBuilder -> (UOpId, FnBuilder)
define nd scope b =
  let here = { bindings $= SortedMap.insert nd.nodeId (Defined nd) } scope
  in (nd.nodeId, { nextNode $= snd . allot, nodesRev $= (nd ::), current := here } b)

emitPure : PureKey -> FnBuilder -> (UOpId, FnBuilder)
emitPure key b =
  case SortedMap.lookup key b.current.recipes of
    Just existing => (existing, b)
    Nothing => define (recipeNode (nextId b) b.current.rgnId key)
                      ({ recipes $= SortedMap.insert key (nextId b) } b.current) b

0 Binding : Type -> Type
Binding r = (ins : Instruction) -> (t : Ty) -> (xs : List UOpId) ->
            {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins t} ->
            {auto 0 bindable : (opRole (instructionOp ins) == RoleTerm) = False} -> FnBuilder -> r

emitStmt : Binding (UOpId, FnBuilder)
emitStmt ins ty srcs b =
  let nd = bindNode (nextId b) ty b.current.rgnId srcs ins
  in define nd ({ stepsRev $= (nd.nodeId ::) } b.current) b

export
finishBody : Loc -> RegionEnd -> Either FrontErr (UOpId, FnBuilder)
finishBody loc end = do
  (body, rid, b) <- atSite loc (close end)
  case body of
    Arm => Left (badOperand loc "expected a binding body")
    LambdaBody h caps => Right (emitStmt (InstLambda h.closId rid) (TClosure h.closId) caps b)
    MemoBody ty caps => Right (emitStmt (InstMemoDelay (null caps) rid) (TMemo ty) caps b)
    ArrayBody extent => Right (emitStmt (InstArrayBuild 1 rid) (TIOArray (snd end).current.result) [extent] b)

-- The initializer is evaluated once outside the array body. Repeating a
-- value requires a retainable element even if this extent happens to be one.
export
emitArrayRepeat : Loc -> Ty -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitArrayRepeat loc el extent value b = do
  atSite loc (checkOperands b [extent] [ti64] "array size")
  unless (slotElementOk RetainSlot el) $ Left (badOperand loc ("cannot repeat array element " ++ show el))
  let (_, body) = enter (ArrayBody extent) el [(ti64, Borrow)] b
  finishBody loc (YieldValue value, body)

export
emitConst : ConstVal -> FnBuilder -> (UOpId, FnBuilder)
emitConst cv = emitPure (PKConst (case cv of CBits w s n => CBits w s (maskBits w n); _ => cv)) -- as the wire spells it

export
emitBuilder : FnBuilder -> (UOpId, FnBuilder)
emitBuilder = emitStmt (InstAlloc AllocBuilder) TBuilder []

resolveOperand : Loc -> FnBuilder -> UOpId -> Either FrontErr LocalDef
resolveOperand loc b uid = case binding b uid of
  Just val => Right val
  Nothing => Left (badOperand loc ("value v" ++ show uid ++ " is not available in " ++ b.self.mangledName))

export
operandTy : Loc -> FnBuilder -> UOpId -> Either FrontErr Ty
operandTy loc b uid = bindingTy <$> resolveOperand loc b uid

data Operands : (0 ids : List UOpId) -> Type where
  Resolved : (vs : List LocalDef) -> (0 same : length (map Front.Builder.bindingTy vs) = length ids) -> Operands ids

operands : Loc -> FnBuilder -> (xs : List UOpId) -> Either FrontErr (Operands xs)
operands _ _ [] = Right (Resolved [] Refl)
operands loc b (x :: xs) = do
  v <- resolveOperand loc b x
  Resolved vs same <- operands loc b xs
  Right (Resolved (v :: vs) (cong S same))

-- A literal or the result of the very same unary check carries its own
-- evidence. No fact is attached to the unchecked source of the guard.
established : GuardKind -> LocalDef -> Bool
established kind (Defined nd) = establishesUnary kind nd
established _ (Input _) = False

guardValue : GuardKind -> CrashCause -> Loc -> LocalDef -> List UOpId ->
             FnBuilder -> Either FrontErr (UOpId, FnBuilder)
guardValue kind cause loc v extras b = do
  let ty = bindingTy v
  Resolved vs same <- operands loc b extras
  Just view <- pure (guardTyping kind cause (ty :: map bindingTy vs) ty)
    | Nothing => Left (badOperand loc ("invalid " ++ guardKindName kind ++ " guard on " ++ show (ty :: map bindingTy vs)))
  if established kind v then Right (bindingId v, b)
    else Right (emitStmt (InstGuard kind cause loc) ty (bindingId v :: extras)
                         {arity = trans view.exact (cong S same)} b)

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
  Resolved vals same <- operands loc b ids
  checked vals (map bindingTy vals) same
  where
    checked : List LocalDef -> (ts : List Ty) -> (0 size : length ts = length ids) ->
              Either FrontErr (UOpId, FnBuilder)
    checked vs ts size = case decideAluTyping op ts ty of
      Nothing => Left (badOperand loc ("invalid " ++ aluOpName op ++ " on " ++ show ts ++ " returning " ++ show ty))
      Just (ATDiv law) => case vs of
        [x, y] => do
          (rhs, b1) <- guardValue GuardNonZero CrashDivisionByZero loc y [] b
          Right (emitPure (PKAlu op ty [bindingId x, rhs] {size = typedArity (ATDiv law)}) b1)
        _ => Left (badOperand loc "integer division requires two operands")
      Just law => Right (emitPure (PKAlu op ty ids {size = trans (typedArity law) size}) b)

castValue : Loc -> CastOp -> Ty -> LocalDef -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
castValue loc cop dstTy v b = do
  let srcTy = bindingTy v
  Just _ <- pure (decideCastTyping cop srcTy dstTy)
    | Nothing => Left (badOperand loc ("invalid " ++ show cop ++ " from " ++ show srcTy ++ " to " ++ show dstTy))
  (uid, b1) <- if castNeedsFinite cop
                  then guardValue GuardFinite CrashNonFiniteCast loc v [] b
                  else Right (bindingId v, b)
  Right $ case decideBool (scalarCast cop dstTy) of
    IsTrue scalar => emitPure (PKCast cop dstTy uid {scalar}) b1
    IsFalse _ => emitStmt (InstCast cop) dstTy [uid] b1

export
emitCast : Loc -> CastOp -> Ty -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCast loc cop dstTy src b = do
  False <- pure (case dstTy of TFin _ => True; _ => False) | True => Left (badOperand loc "only emitFinWrap makes a Fin")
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
  testTy <- operandTy loc b c
  ty <- operandTy loc b t
  alt <- operandTy loc b f
  if testTy /= TBool || ty /= alt
    then Left (badOperand loc ("invalid selection on " ++ show [testTy, ty, alt]))
    else Right $ case decideBool (isManagedTy ty) of
      IsTrue _ => emitStmt InstWhere ty [c,t,f] b
      IsFalse scalar => emitPure (PKWhere ty c t f {scalar}) b

public export total
finBoundOfTy : Ty -> Maybe Integer
finBoundOfTy TUnit             = Just 1
finBoundOfTy (TFin b)          = Just (cast b)
finBoundOfTy (TInt w Unsigned) = Just (pow2Width w)
finBoundOfTy _                 = Nothing

||| Raw bits known to be under `below` stop unless they are under `bnd` as well.
export
emitBelow : Loc -> UOpId -> (below, bnd : Integer) -> FnBuilder -> Either FrontErr FnBuilder
emitBelow loc raw below bnd b0 = if below <= bnd then Right b0 else do
  TInt w Unsigned <- operandTy loc b0 raw | t => Left (badOperand loc ("expected raw Fin bits, got " ++ show t))
  let (lim, b1) = emitConst (CBits w Unsigned bnd) b0
      (one, b2) = emitConst (CBits W8 Unsigned 1) b1
      (zero, b3) = emitConst (CBits W8 Unsigned 0) b2
  (fits, b4) <- emitPrimAlu loc AluULt TBool [raw, lim] b3
  (flag, b5) <- emitWhere loc fits one zero b4
  snd <$> emitGuardVal GuardNonZero CrashPremiseFalse loc flag [] b5

||| The only maker of a bounded `Fin`, whose bound LLVM trusts. `below` is the one
||| the raw bits keep; where the type asks for less, bits that do not fit stop.
export
emitFinWrap : Loc -> UOpId -> (below : Integer) -> Ty -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitFinWrap loc raw below ty b0 = do
  Just bnd <- pure (finBoundOfTy ty) | Nothing => Left (badOperand loc ("expected bounded Fin destination, got " ++ show ty))
  b1 <- emitBelow loc raw below bnd b0
  case ty of
    TFin b => do
      (bits, b2) <- emitIntConvert loc (finBoundWidth b) Unsigned raw b1
      v <- resolveOperand loc b2 bits
      castValue loc CastBitcast ty v b2
    TInt v _ => emitIntConvert loc v Unsigned raw b1
    _ => Right (emitConst CUnit b1)

checkCell : Loc -> CtorInfo -> UOpId -> FnBuilder -> Either FrontErr ()
checkCell loc ci cell b = do
  ty <- operandTy loc b cell
  unless (ty == TSum ci.ctorSum && not ci.isImpossible) $
    Left (badOperand loc ("cannot project " ++ show ci.ctorName ++ " from " ++ show ty))

export
emitField : Loc -> CtorInfo -> Nat -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitField loc ci i cell b = do
  checkCell loc ci cell b
  t :: _ <- pure (drop i ci.fieldTys)
    | [] => Left (badOperand loc ("missing field " ++ show i ++ " of " ++ show ci.ctorName))
  Right (emitStmt (InstField ci.ctorSum ci.ctorId i) t [cell] b)

-- Bulk projection consumes the layout once, including for large closure environments.
export
emitFields : Loc -> CtorInfo -> UOpId -> FnBuilder -> Either FrontErr (List (UOpId, Ty), FnBuilder)
emitFields loc ci cell b = do
  checkCell loc ci cell b
  Right (go 0 ci.fieldTys b)
  where
    go : Nat -> List Ty -> FnBuilder -> (List (UOpId, Ty), FnBuilder)
    go _ [] st = ([], st)
    go i (t :: ts) st =
      let (u, st1) = emitStmt (InstField ci.ctorSum ci.ctorId i) t [cell] st
          (us, st2) = go (S i) ts st1
      in ((u, t) :: us, st2)

export
emitTag : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitTag loc cell b = do
  TSum _ <- operandTy loc b cell | t => Left (badOperand loc ("tag of " ++ show t))
  Right (emitStmt InstTag (TInt W32 Unsigned) [cell] b)

export
emitCon : Loc -> CtorInfo -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCon loc ci fields b = do
  when ci.isImpossible $ Left (badOperand loc ("impossible constructor " ++ show ci.ctorName))
  atSite loc (checkOperands b fields ci.fieldTys (show ci.ctorName))
  Right $ case fields of
    [] => emitConst (CAtom ci.ctorSum ci.ctorId) b
    _  => emitStmt (InstCon ci.ctorSum ci.ctorId FreshCell) (TSum ci.ctorSum) fields b

-- Bind the operand order seen by projection to the real scheduled
-- instructions. The checks refer to the state before each emission.
0 freshPairOrder : (loc : Loc) -> (ci : CtorInfo) -> (x, y : UOpId) -> (b : FnBuilder) ->
  (t, other : Ty) -> ci.isImpossible = False -> ci.fieldTys = [t, other] ->
  atSite loc (checkOperands b [x,y] [t,other] (show ci.ctorName)) = Right () ->
  let (u, mid) = emitStmt (InstCon ci.ctorSum ci.ctorId FreshCell) (TSum ci.ctorSum) [x,y] b
      (v, out) = emitStmt (InstField ci.ctorSum ci.ctorId 0) t [u] mid
  in checkCell loc ci u mid = Right () ->
     (emitCon loc ci [x,y] b = Right (u, mid),
      emitField loc ci 0 u mid = Right (v, out),
      builderStepsRev out = v :: u :: builderStepsRev b,
      fieldAccess (packedField (holeMask FreshCell) 0) [x,y] = FirstInput {xs = [y]} x)
freshPairOrder loc ci x y (MkFnBuilder _ _ _ _ _ (MkOpenRegion _ _ _ _ _ _) _ _) t other live fields supplied cell =
  (rewrite live in rewrite fields in rewrite supplied in Refl,
   rewrite cell in rewrite fields in Refl, Refl, Refl)

export
emitCall : Loc -> FnInfo -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCall loc info args b = do
  let ty = info.retTy
  atSite loc (checkedCall b info args ty DirectCall)
  pure (emitStmt (InstCall info.fnId) ty args b)

emitExternal : Loc -> RustRegistry -> External -> Ty -> List UOpId -> FnBuilder ->
               Either FrontErr (UOpId, FnBuilder)
emitExternal loc imports target ret ids b = do
  ts <- atSite loc (operandTypes b ids)
  Right () <- pure (checkExternal imports target ts ret) | Left e => Left (badOperand loc (show e))
  pure (emitStmt (InstExtCall target) ret ids b)

export
emitBuiltin : Loc -> BuiltinSym -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitBuiltin loc bs = emitExternal loc noImports (BuiltinCall bs) (builtinExtSym bs).ret

export
emitImport : Loc -> RustRegistry -> RustLeaf -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitImport loc imports leaf = emitExternal loc imports (RustCall leaf.symbol) leaf.result

export
emitAllocStmt : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitAllocStmt loc input ty b = case ty of
  TBuffer => allocate AllocBuffer
  TIORef _ => allocate AllocIORef
  _ => Left (badOperand loc ("unsupported allocation of " ++ show ty))
  where
    allocate : (k : AllocKind) -> {auto 0 one : allocArity k = 1} -> Either FrontErr (UOpId, FnBuilder)
    allocate k {one} = do
      ts <- atSite loc (operandTypes b [input])
      unless (allocTypesOk k ts ty) $
        Left (badOperand loc ("invalid allocation operand " ++ show ts ++ " for " ++ show ty))
      pure (emitStmt (InstAlloc k) ty [input] {arity = one} b)

access : Loc -> Binding (Either FrontErr (UOpId, FnBuilder))
access loc op ty ids b = do
  ts <- atSite loc (operandTypes b ids)
  Just _ <- pure (viewBufferAccess op ty (zip ts ids))
    | Nothing => Left (badOperand loc ("invalid " ++ show (instructionOp op) ++ " on " ++ show ts ++ " returning " ++ show ty))
  pure (emitStmt op ty ids b)

export
emitLoadRef : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitLoadRef loc ref b = do
  Just (TIORef ty) <- pure (tyOfNode b ref) | _ => Left (badOperand loc "expected a reference")
  access loc InstLoad ty [ref] b

export
emitExtent : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitExtent loc obj b = do
  unless (maybe False hasStoredExtent (tyOfNode b obj)) $
    Left (badOperand loc "expected a buffer or IO array with a stored extent")
  access loc InstLoad ti64 [obj] b

export
emitLoadBytes : Loc -> Ty -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitLoadBytes loc ty buf off = access loc InstLoad ty [buf, off]

export
emitStoreRef : Loc -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitStoreRef loc ref val = access loc InstStore TUnit [ref, val]

export
emitStoreBytes : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitStoreBytes loc buf off val = access loc InstStore TUnit [buf, off, val]

||| A checked operation cannot carry its guarded offset into another region
||| or supply a different backing array for a subsequent store.
public export
data ArrayAccess = ReadSlot | WriteSlot UOpId | ExchangeSlot UOpId | SwapSlots UOpId

export
emitArrayAccess : Loc -> UOpId -> UOpId -> ArrayAccess -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitArrayAccess loc arr i op b = do
  Just (TIOArray ty) <- pure (tyOfNode b arr) | _ => Left (badOperand loc "expected an IO array")
  (len, b1) <- emitExtent loc arr b
  let check = \idx => emitGuardVal GuardInBounds CrashIndexOutOfBounds loc idx [len]
      load = \idx => access loc InstLoad ty [arr, idx]
      store = \idx, val => access loc InstStore TUnit [arr, idx, val]
  (x, b2) <- check i b1
  case op of
    ReadSlot => load x b2
    WriteSlot val => store x val b2
    ExchangeSlot val => access loc (InstExchange ScopeDevice CacheDefault) ty [arr, x, val] b2
    SwapSlots j => do
      (y, b3) <- check j b2
      (a, b4) <- load x b3
      (v, b5) <- load y b4
      (_, b6) <- store x v b5
      (_, b7) <- store y a b6
      Right (arr, b7)

export
emitApplyHandle : ClosHandle -> UOpId -> List UOpId -> FnBuilder -> Either RegionError (UOpId, FnBuilder)
emitApplyHandle h clos args b = do
  let ids = clos :: args
      expected = TClosure h.closId :: map Builtin.fst h.argParams
      ty = h.retTy
  checkOperands b ids expected ("closure application #" ++ show h.closId)
  pure (emitStmt InstApply ty ids b)

export
emitMemoForce : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, Ty, FnBuilder)
emitMemoForce loc thunk b = do
  Just (TMemo ty) <- pure (tyOfNode b thunk) | _ => Left (badOperand loc "force expects a delayed value")
  let (u, next) = emitStmt (InstMemoForce loc) ty [thunk] b
  pure (u, ty, next)

||| Whether leaving this region returns from the function. The body of a closure, a
||| thunk or an array yields to its own reader instead.
export
returnsFromFn : FnBuilder -> Bool
returnsFromFn b = go b.parents
  where
    go : Parents -> Bool
    go AtRoot = True
    go (InSub Arm _ outer) = go outer
    go (InSub (LambdaBody _ _) _ _) = False
    go (InSub (MemoBody _ _) _ _) = False
    go (InSub (ArrayBody _) _ _) = False

public export
data LowerTarget = TargetReturn Ty | TargetIOReturn Ty

public export
targetTy : LowerTarget -> Ty
targetTy (TargetReturn t) = t
targetTy (TargetIOReturn t) = t
