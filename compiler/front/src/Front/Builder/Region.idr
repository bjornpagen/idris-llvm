-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing flat-arena UOp builder.
|||
||| Scalar recipes share within a lexical scope. Reads, guards and calls
||| bind their result in order. A child inherits the parent's bindings and
||| recipes together, unless it runs in isolation.
module Front.Builder.Region

import Core.Case.CaseTree
import Core.Context
import Core.TT.Stored
import Data.Buffer
import Data.List
import Data.List.HasLength
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Front.Diag
import Front.Lower.Env
import Front.Lower.Premise
import Idris.Snapshot
import Libraries.Data.List.SizeOf
import Libraries.Data.NatSet
import Data.SortedMap
import Libraries.Data.IntMap
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Proofs.Alu
import UOp.Typed
import UOp.Types
import Front.Builder.Signature
import Front.Builder.Literal
import Front.Builder.Sequence
import Front.Builder.Service
import Front.Builder.Sums

%default total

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

data LocalDef = Input RegionId BlockArg | Defined UOpNode

bindingId : LocalDef -> UOpId
bindingId (Input _ arg) = arg.argId
bindingId (Defined nd) = nd.nodeId

bindingTy : LocalDef -> Ty
bindingTy (Input _ arg) = arg.argTy
bindingTy (Defined nd) = nd.ty

record OpenRegion where
  constructor MkOpenRegion
  rgnId     : RegionId
  result    : Ty
  args      : List BlockArg
  stepsRev  : List UOpId
  stepCount : Nat
  bindings  : SortedMap UOpId LocalDef
  recipes   : SortedMap PureKey UOpId

public export
record ScopeFrontier where
  constructor MkScopeFrontier
  sfFnName    : String
  sfRegionId  : RegionId
  sfStepCount : Nat
  sfTopStep   : Maybe UOpId

public export
Eq ScopeFrontier where
  a == b = a.sfFnName == b.sfFnName && a.sfRegionId == b.sfRegionId
        && a.sfStepCount == b.sfStepCount && a.sfTopStep == b.sfTopStep

-- Only the body of the resolved declaration can license dropping this call.
export
data Crossing : (0 w : CheckedWorld) -> (0 gd : GlobalDef) -> (0 args : List (Term vs)) -> Type where
  Structural : Declaration w gd -> Name -> Name -> SequenceLayout -> (dir : BoundaryDirection) ->
               (x : Term vs) -> (0 chosen : getAt (operandIndex dir) actuals = Just x) -> Crossing w gd actuals

export
checkCrossing : {auto c : Ref Ctxt Defs} -> {0 w : CheckedWorld} -> {0 fam : DeclHandle w} ->
                (gd : GlobalDef) -> Declaration w gd ->
                (actuals : List (Term vs)) -> (family : Name) ->
                CertifiedSequence w fam -> BoundaryDirection ->
                Core (Maybe (Crossing w gd actuals))
checkCrossing gd decl actuals family cert dir = do
  let spec = certifiedLayout cert
  PMDef _ xs body <- pure gd.definition | _ => pure Nothing
  let ar = length xs
  True <- pure (ar == S (operandIndex dir) && length actuals == ar) | False => pure Nothing
  fnTy <- toFullNames gd.type
  Just (famFromTy, dirFromTy, aPos) <- pure (carrierShapeOf ar fnTy) | Nothing => pure Nothing
  True <- pure (exactNameEq famFromTy family && dirFromTy == dir) | False => pure Nothing
  fn <- toFullNames (declarationName decl)
  let nonScrutOk : {0 ws : Scope} -> Nat -> (Nat, Term ws) -> Bool
      nonScrutOk nCargs (k, r) =
        if k == operandIndex dir then False
        else NatSet.elem k gd.eraseArgs || isSeqLocalPos (nCargs + ar) k r
      run : {0 src,dst : Nat} -> Name -> ConsShape src -> Name -> ConsShape dst -> Core (Either () ())
      run srcNil srcCons dstNil dstCons = matchTwoCtorCase body (operandIndex dir) srcNil srcCons ()
        (\nCargs, rhs => case unwindApp (stripWrap rhs) of
          (Ref _ (DataCon 0 1) cn, [argA]) =>
            if exactNameEq cn dstNil && (isLocalIdx 0 argA || isSeqLocalPos (nCargs + ar) aPos argA)
              then Right () else Left ()
          _ => Left ())
        (\nCargs, h, t, rhs => do
          (Ref _ (DataCon 1 size) cn, args) <- pure (unwindApp (stripWrap rhs)) | _ => Left ()
          Just (x,rest) <- pure (fields dstCons.order args) | Nothing => Left ()
          (Ref _ Func callee, rec) <- pure (unwindApp (stripWrap rest)) | _ => Left ()
          let recOk = all (\(k, r) => if k == operandIndex dir then isLocalIdx t r
                                      else nonScrutOk nCargs (k, r))
                          (zip [0 .. length rec] rec)
          if exactNameEq cn dstCons.ctorName && size == length args && isLocalIdx h x
             && exactNameEq callee fn && length rec == ar && recOk
            then Right () else Left ())
  Right () <- (case dir of
    ToCarrier => run spec.sourceNil spec.sourceCons spec.carrier.carrierNil spec.carrier.carrierCons
    FromCarrier => run spec.carrier.carrierNil spec.carrier.carrierCons spec.sourceNil spec.sourceCons)
    | Left () => pure Nothing
  select spec fn
  where
    select : SequenceLayout -> Name -> Core (Maybe (Crossing w gd actuals))
    select spec n with (getAt (operandIndex dir) actuals) proof chosen
      _ | Just x = pure (Just (Structural decl n family spec dir x chosen))
      _ | Nothing = pure Nothing

data RegionBody = Arm | LambdaBody ClosHandle (List UOpId) | MemoBody Ty (List UOpId) | ArrayBody UOpId

bodyKind : RegionBody -> RegionKind
bodyKind Arm = RgnSwitchArm
bodyKind (LambdaBody _ _) = RgnLambda
bodyKind (MemoBody _ _) = RgnMemo
bodyKind (ArrayBody _) = RgnArrayBody

data Parents = AtRoot | InSub RegionBody OpenRegion Parents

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

-- Arguments occupy SSA IDs, never scheduled instructions. Only the current
-- region can gain bindings. Closing it restores the exact parent snapshot.
openRegion : RegionId -> Ty -> List (Ty, OwnershipMode) -> Bound Definitions ->
             SortedMap UOpId LocalDef -> SortedMap PureKey UOpId -> (OpenRegion, Bound Definitions)
openRegion rid result params start outer recipes =
  let (args, next, env) = bindArgs params start outer
  in (MkOpenRegion rid result args [] 0 env recipes, next)
  where
    bindArgs : List (Ty, OwnershipMode) -> Bound Definitions -> SortedMap UOpId LocalDef ->
               (List BlockArg, Bound Definitions, SortedMap UOpId LocalDef)
    bindArgs [] end env = ([], end, env)
    bindArgs ((ty, mode) :: rest) end env =
      let (uid, end') = allot end
          arg = MkBlockArg uid ty mode
          (args, next, env') = bindArgs rest end' (SortedMap.insert uid (Input rid arg) env)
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
builderFrontier : FnBuilder -> ScopeFrontier
builderFrontier b =
  MkScopeFrontier b.self.mangledName b.current.rgnId b.current.stepCount (head' b.current.stepsRev)

export
builderPrevFrontier : FnBuilder -> Maybe ScopeFrontier
builderPrevFrontier b = case b.current.stepsRev of
  [] => Nothing
  [_] => Just (MkScopeFrontier b.self.mangledName b.current.rgnId 0 Nothing)
  (_ :: prev :: _) => Just (MkScopeFrontier b.self.mangledName b.current.rgnId (pred b.current.stepCount) (Just prev))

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

export
badOperand : Loc -> String -> FrontErr
badOperand loc msg = refuseAt RefType loc msg "check the primitive's operands and their types"

atSite : Loc -> Either RegionError a -> Either FrontErr a
atSite loc = either (Left . badOperand loc . show) Right

enter : RegionBody -> Ty -> List (Ty, OwnershipMode) -> FnBuilder -> (List UOpId, FnBuilder)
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
enterCaptured : Loc -> (List UOpId -> RegionBody) -> Ty -> List (Ty, OwnershipMode) ->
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

public export
CallOut : CallDest -> Type
CallOut DestExpr = (UOpId, FnBuilder)
CallOut DestTail = RegionEnd

public export
liftCallOut : (m : CallDest) -> (UOpId, FnBuilder) -> CallOut m
liftCallOut DestExpr r      = r
liftCallOut DestTail (u, b) = (YieldValue u, b)

public export
selected : {0 args : List (Term vs)} -> Crossing w gd args -> Term vs
selected (Structural _ _ _ _ _ x _) = x

public export
data LowerTarget = TargetReturn Ty | TargetIOReturn Ty

public export
targetTy : LowerTarget -> Ty
targetTy (TargetReturn t) = t
targetTy (TargetIOReturn t) = t

checkedCall : FnBuilder -> FnInfo -> List UOpId -> Ty -> CallKind -> Either RegionError ()
checkedCall b info ids ret kind = do
  ts <- operandTypes b ids
  let sig = MkFnSig info.fnId info.paramTys info.retTy
  either (Left . ErrBinding . show) Right
    (checkSignature (nextId b) sig ts ret kind)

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
      unless (returnsFromFn b) $ Left (ErrBinding "tail call inside non-returning region")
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

close : RegionEnd -> Either RegionError (RegionBody, RegionId, FnBuilder)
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

completeBody : RegionEnd -> Either RegionError (FnGraph, Sites)
completeBody (exit, b) = do
  AtRoot <- pure b.parents | InSub {} => Left (ErrFinishWithOpenSub b.current.rgnId)
  nd <- terminal exit b
  let root = b.current
      sealed = seal root Nothing RgnFnBody nd.nodeId
      graph = MkFnGraph b.self.fnId b.self.mangledName root.result root.rgnId
                (reverse (nd :: b.nodesRev)) (sealed :: reverse b.finishedRgnsRev)
      sites = foldl (\acc, (u, site) => (graph.fnId, u, site) :: acc) [] b.origins
  Right (graph, sites)

public export
record BuiltBody where
  constructor MkBuiltBody
  bodyGraph : FnGraph
  bodySites : Sites

export bodyInfo : BuiltBody -> FnInfo
bodyInfo b = let g = b.bodyGraph in MkFnInfo g.fnId g.fnName g.params g.retTy

export
finishRoot : RegionEnd -> Either RegionError BuiltBody
finishRoot end = uncurry MkBuiltBody <$> completeBody end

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
  in define nd ({ stepsRev $= (nd.nodeId ::), stepCount $= S } b.current) b

export
finishBody : Loc -> RegionEnd -> Either FrontErr (UOpId, FnBuilder)
finishBody loc end = do
  (body, rid, b) <- atSite loc (close end)
  case body of
    Arm => Left (badOperand loc "expected a binding body")
    LambdaBody h caps => Right (emitStmt (InstLambda h.closId rid) (TClosure h.closId) caps b)
    MemoBody ty caps => Right (emitStmt (InstMemoDelay False rid) (TMemo ty) caps b)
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
emitConst cv = emitPure (PKConst (normConstVal cv)) -- as the wire spells it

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
  Resolved : (vs : List LocalDef) -> (0 same : length (map Front.Builder.Region.bindingTy vs) = length ids) -> Operands ids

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
established _ (Input _ _) = False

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
    TInt from sign => case compare (widthBits from) (widthBits w) of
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

||| Unwrapped unsigned scalar bundled with its exact static upper bound.
public export
record FinVal where
  constructor MkFinVal
  fvRaw     : UOpId
  fvWidth   : Width
  fvBound   : Integer
  fvBuilder : FnBuilder

||| Extract unsigned raw bits and exact upper bound (`cast b` for canonical
||| `TFin b`, `pow2Width w` for `TInt w Unsigned`).
export
emitFinUnwrap : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr FinVal
emitFinUnwrap loc u (TFin b) b0 =
  if not (isValidFinBound b)
    then Left (badOperand loc ("non-canonical Fin bound " ++ show b))
    else let w = finBoundWidth b
         in map (\(v, b1) => MkFinVal v w (cast b) b1)
                (emitCast loc CastBitcast (TInt w Unsigned) u b0)
emitFinUnwrap _ u (TInt w Unsigned) b0 =
  Right (MkFinVal u w (pow2Width w) b0)
emitFinUnwrap loc _ ty _ =
  Left (refuseAt RefType loc ("expected bounded unsigned Fin scalar, got " ++ show ty) "internal Fin scalar unwrap")

||| Unconditionally emit a dominating unsigned `< bnd` guard.
export
guardFinBelow : Loc -> (raw : UOpId) -> (bnd : Integer) -> (b0 : FnBuilder) ->
                Either FrontErr FnBuilder
guardFinBelow loc raw bnd b0 = do
  TInt w Unsigned <- operandTy loc b0 raw | t => Left (badOperand loc ("expected raw Fin bits, got " ++ show t))
  let (lim, b1) = emitConst (CBits w Unsigned bnd) b0
      (one, b2) = emitConst (CBits W8 Unsigned 1) b1
      (zero, b3) = emitConst (CBits W8 Unsigned 0) b2
  (fits, b4) <- emitPrimAlu loc AluULt TBool [raw, lim] b3
  (flag, b5) <- emitWhere loc fits one zero b4
  (_, b6) <- emitGuardVal GuardNonZero CrashPremiseFalse loc flag [] b5
  Right b6

||| Narrow `below` to `min below bnd`, omitting the runtime guard only when `below <= bnd`.
export
emitBelow : Loc -> (raw : UOpId) -> (below : Integer) -> (b0 : FnBuilder) -> (bnd : Integer) ->
            Either FrontErr FnBuilder
emitBelow loc raw below b0 bnd =
  if below <= bnd then Right b0 else guardFinBelow loc raw bnd b0

emitFinWrapChecked : Loc -> (raw : UOpId) -> (b1 : FnBuilder) -> (ty : Ty) -> Either FrontErr (UOpId, FnBuilder)
emitFinWrapChecked loc raw b1 ty =
  case ty of
    TFin b => do
      (bits, b2) <- emitIntConvert loc (finBoundWidth b) Unsigned raw b1
      v <- resolveOperand loc b2 bits
      castValue loc CastBitcast ty v b2
    TInt v _ => emitIntConvert loc v Unsigned raw b1
    _ => Right (emitConst CUnit b1)

||| The sole constructor of a bounded `Fin` whose bound LLVM trusts. Narrows
||| with a dominating guard whenever `below > dstBnd`.
export
emitFinWrap : Loc -> (raw : UOpId) -> (below : Integer) -> (b0 : FnBuilder) ->
              (ty : Ty) -> Either FrontErr (UOpId, FnBuilder)
emitFinWrap loc raw below b0 ty = do
  Just bnd <- pure (tyFinBound ty) | Nothing => Left (badOperand loc ("expected bounded Fin destination, got " ++ show ty))
  b1 <- emitBelow loc raw below b0 bnd
  emitFinWrapChecked loc raw b1 ty

||| Construct `FS` on a bounded `Fin`/`TInt Unsigned`, guarding overflow when
||| `predBound + 1` exceeds the destination width.
export
emitFinSucc : Loc -> (xU : UOpId) -> (predTy : Ty) -> (dstTy : Ty) -> (b0 : FnBuilder) ->
              Either FrontErr (UOpId, FnBuilder)
emitFinSucc loc xU predTy dstTy b0 = do
  fv <- emitFinUnwrap loc xU predTy b0
  let w = case dstTy of TFin b => finBoundWidth b; TInt v _ => v; _ => W64
  (wid, b1) <- emitIntConvert loc w Unsigned fv.fvRaw fv.fvBuilder
  let (one, b2) = emitConst (CBits w Unsigned 1) b1
  (sumU, b3) <- emitPrimAlu loc AluAdd (TInt w Unsigned) [wid, one] b2
  let nextBnd = fv.fvBound + 1
  if nextBnd <= pow2Width w
    then emitFinWrap loc sumU nextBnd b3 dstTy
    else do
      Just dstBnd <- pure (tyFinBound dstTy) | Nothing => Left (badOperand loc ("expected bounded Fin destination, got " ++ show dstTy))
      b4 <- guardFinBelow loc sumU dstBnd b3
      emitFinWrapChecked loc sumU b4 dstTy

||| Branch on `fv.fvRaw == 0`, invoking `onSucc` with the nonzero successor builder.
export
emitFinZeroSuccSwitch : Monad eff =>
  (loc : Loc) -> (fv : FinVal) ->
  (onZero : FnBuilder -> eff (Either FrontErr RegionEnd)) ->
  (onSucc : FnBuilder -> eff (Either FrontErr RegionEnd)) ->
  eff (Either FrontErr RegionEnd)
emitFinZeroSuccSwitch loc fv onZero onSucc =
  let (zU, b1) = emitConst (CBits fv.fvWidth Unsigned 0) fv.fvBuilder in
  case emitPrimAlu loc AluEq TBool [fv.fvRaw, zU] b1 of
    Left err => pure (Left err)
    Right (isZ, b2) => do
      Right zeroEnd <- onZero (enterArm b2) | Left err => pure (Left err)
      case mapFst (ErrInternal (builderFnName (snd zeroEnd)) . Misbuilt . show) (finishSubRegion zeroEnd) of
        Left err => pure (Left err)
        Right (zRgn, b3) => do
          Right succEnd <- onSucc (enterArm b3) | Left err => pure (Left err)
          case mapFst (ErrInternal (builderFnName (snd succEnd)) . Misbuilt . show) (finishSubRegion succEnd) of
            Left err => pure (Left err)
            Right (sRgn, b4) => pure (Right (BranchOn isZ [(1, zRgn)] sRgn, b4))

||| Predecessor for a nonzero `Fin` scalar, returning `CUnit` when `predTy = TUnit`
||| and rejecting bounds `<= 1`.
export
emitFinPred : Loc -> FinVal -> (b0 : FnBuilder) -> (predTy : Ty) -> Either FrontErr (UOpId, FnBuilder)
emitFinPred _ _ b0 TUnit = Right (emitConst CUnit b0)
emitFinPred loc fv b0 predTy =
  if fv.fvBound <= 1
    then Left (badOperand loc ("Fin predecessor requires bound > 1, got " ++ show fv.fvBound))
    else do
      let (oneU, b1) = emitConst (CBits fv.fvWidth Unsigned 1) b0
      (subU, b2) <- emitPrimAlu loc AluSub (TInt fv.fvWidth Unsigned) [fv.fvRaw, oneU] b1
      emitFinWrap loc subU (fv.fvBound - 1) b2 predTy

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

guardTagIfNeeded : Loc -> Bool -> CtorInfo -> UOpId -> FnBuilder -> Either FrontErr FnBuilder
guardTagIfNeeded _   True  _  _    b = Right b
guardTagIfNeeded loc False ci cell b = do
  (actual, next) <- emitTag loc cell b
  let (expected, lit) = emitConst (CBits W32 Unsigned (cast ci.ctorId)) next
  snd <$> emitGuardVal GuardTag CrashPremiseFalse loc actual [expected] lit

||| Select a constructor (guarding the tag when non-sole) and project field `idx`.
export
emitSelectField : Loc -> (isSole : Bool) -> CtorInfo -> Nat -> UOpId -> FnBuilder ->
                  Either FrontErr (UOpId, FnBuilder)
emitSelectField loc isSole ci idx cell b =
  guardTagIfNeeded loc isSole ci cell b >>= emitField loc ci idx cell

||| Select and project a constructor payload (guarding the tag when non-sole).
export
emitSelectMember : Loc -> (isSole : Bool) -> CtorInfo -> UOpId -> FnBuilder ->
                   Either FrontErr (UOpId, FnBuilder)
emitSelectMember loc isSole ci cell b =
  if isNil ci.fieldTys
    then emitConst CUnit <$> guardTagIfNeeded loc isSole ci cell b
    else emitSelectField loc isSole ci 0 cell b

export
emitCon : Loc -> CtorInfo -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCon loc ci fields b = do
  when ci.isImpossible $ Left (badOperand loc ("impossible constructor " ++ show ci.ctorName))
  atSite loc (checkOperands b fields ci.fieldTys (show ci.ctorName))
  Right $ case fields of
    [] => emitConst (CAtom ci.ctorSum ci.ctorId) b
    _  => emitStmt (InstCon ci.ctorSum ci.ctorId FreshCell) (TSum ci.ctorSum) fields b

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
emitBuiltin : Loc -> (bs : BuiltinSym) -> {auto 0 nonService : isServiceSym bs = False} ->
              List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitBuiltin loc bs = emitExternal loc noImports (BuiltinCall bs) (builtinExtSym bs).ret

export
emitImport : Loc -> (imports : RustRegistry) -> {0 sources : Providers hook w imports} ->
             {0 decl : Declaration w gd} -> (leaf : RustLeaf) -> (0 allowed : Granted sources decl (ImportLeaf leaf)) ->
             List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitImport loc imports leaf _ = emitExternal loc imports (RustCall leaf.symbol) leaf.result

export
emitService : Loc -> {0 sources : Providers hook w imports} -> {0 decl : Declaration w gd} ->
              (sym : BuiltinSym) -> (0 allowed : Granted sources decl (Service sym)) ->
              List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitService loc sym _ = emitExternal loc noImports (BuiltinCall sym) (builtinExtSym sym).ret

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

export
coerceFinDirect : (loc : Loc) -> (u : UOpId) -> (actTy, expTy : Ty) ->
                  (plan : DirectFin) -> (b0 : FnBuilder) ->
                  Either FrontErr (UOpId, FnBuilder)
coerceFinDirect _   u _     _     FCKeep             b0 = Right (u, b0)
coerceFinDirect _   _ _     _     (FCUnitZeroLit cv) b0 = Right (emitConst cv b0)
coerceFinDirect loc u actTy expTy (FCFinBounded bnd) b0 = do
  fv <- emitFinUnwrap loc u actTy b0
  b2 <- emitBelow loc fv.fvRaw fv.fvBound fv.fvBuilder bnd
  if expTy == TBig
    then emitCast loc CastNumWiden TBig fv.fvRaw b2
    else emitFinWrapChecked loc fv.fvRaw b2 expTy

||| Total check for `Front.Builder` emitters used by `buildSynthRecipe` and
||| `Accounted.DerivedSynth`.
export
switchArmE : FnBuilder -> (FnBuilder -> Either FrontErr RegionEnd) -> Either FrontErr (RegionId, FnBuilder)
switchArmE b0 f = f (enterArm b0) >>= \end => mapFst (ErrInternal (builderFnName (snd end)) . Misbuilt . show) (finishSubRegion end)

export
natCmpZeroB : Loc -> AluOp -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
natCmpZeroB loc op a b s = do
  (ord, s1) <- emitBuiltin loc SymBigCmp [a, b] s
  let (z, s2) = emitConst (CBits W32 Signed 0) s1
  emitPrimAlu loc op TBool [ord, z] s2

lowBitsB : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, UOpId, FnBuilder)
lowBitsB loc x b0 = do
  let (mask, b1) = emitConst (CBits W64 Unsigned (pow2Width W64 `div` 4 - 1)) b0
  (raw, b2) <- emitCast loc CastNumNarrow (TInt W64 Unsigned) x b1
  (low, b3) <- emitPrimAlu loc AluAnd (TInt W64 Unsigned) [raw, mask] b2
  (back, b4) <- emitCast loc CastNumWiden TBig low b3
  (whole, b5) <- natCmpZeroB loc AluEq x back b4
  Right (low, whole, b5)

export
emitFinToI64 : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitFinToI64 _   _ TUnit b0 = Right (emitConst (CBits W64 Signed 0) b0)
emitFinToI64 loc u TBig  b0 = do
  (low, whole, b1) <- lowBitsB loc u b0
  (raw, b2) <- emitCast loc CastBitcast ti64 low b1
  uncurry (emitWhere loc whole raw) (emitConst (CBits W64 Signed (pow2Width W64 `div` 4)) b2)
emitFinToI64 loc u ty    b0 = do
  fv <- emitFinUnwrap loc u ty b0
  emitCast loc (if fv.fvWidth == W64 then CastBitcast else CastZExt) ti64 fv.fvRaw fv.fvBuilder

FinChoiceB : Type
FinChoiceB = Either FrontErr (UOpId, FnBuilder -> Either FrontErr (UOpId, FnBuilder), FnBuilder)

narrowBelowB : Loc -> UOpId -> Maybe Integer -> Ty -> FnBuilder -> FinChoiceB
narrowBelowB loc x Nothing ty b0 = do
  (ok, b1) <- uncurry (\zero => natCmpZeroB loc AluSLe zero x) (emitConst (CBig 0) b0)
  Right (ok, \b => Right (if ty == TUnit then emitConst CUnit b else (x, b)), b1)
narrowBelowB loc x (Just below) ty b0 = do
  (raw, natural, under, b1) <- if below <= pow2Width W64 `div` 4
    then do
      (low, whole, b1) <- lowBitsB loc x b0
      (under, b2) <- uncurry (\lim => emitPrimAlu loc AluULt TBool [low, lim]) (emitConst (CBits W64 Unsigned below) b1)
      Right (low, whole, under, b2)
    else do
      (natural, b1) <- uncurry (\zero => natCmpZeroB loc AluSLe zero x) (emitConst (CBig 0) b0)
      (under, b2) <- uncurry (natCmpZeroB loc AluSLt x) (emitConst (CBig below) b1)
      (raw, b3) <- emitCast loc CastNumNarrow (TInt W64 Unsigned) x b2
      Right (raw, natural, under, b3)
  (fits, b2) <- emitWhere loc natural under natural b1
  Right (fits, \b => case ty of TBig => Right (x, b); TUnit => Right (emitConst CUnit b); _ => emitFinWrap loc raw below b ty, b2)

liveBelowB : Loc -> UOpId -> UOpId -> Ty -> FnBuilder -> FinChoiceB
liveBelowB loc n x ty b = do
  (under, b1) <- natCmpZeroB loc AluSLt x n b
  (fits, value, b2) <- narrowBelowB loc x (tyFinBound ty) ty b1
  (both, b3) <- emitWhere loc under fits under b2
  Right (both, value, b3)

export
yieldB : Either FrontErr (UOpId, FnBuilder) -> Either FrontErr RegionEnd
yieldB = map (\(u, b) => (YieldValue u, b))

-- The bounded operand exists only inside the successful arm.
public export
data FinExit = RequireFin CrashCause | OptionalFin CtorInfo CtorInfo

branchFin : Loc -> FinExit -> FinChoiceB -> Either FrontErr RegionEnd
branchFin loc dest choice = do
  (cond, onOk, b0) <- choice
  (yesArm, b1) <- switchArmE b0 $ \ba => do
    (v, bb) <- onOk ba
    case dest of
      RequireFin _ => Right (YieldValue v, bb)
      OptionalFin _ some => yieldB (emitCon loc some [v] bb)
  (noArm, b2) <- switchArmE b1 $ \bb => case dest of
    RequireFin cause => Right (CrashAt cause loc, bb)
    OptionalFin none _ => yieldB (emitCon loc none [] bb)
  Right (BranchOn cond [(1, yesArm)] noArm, b2)

export
emitLiveFin : Loc -> FinExit -> UOpId -> UOpId -> Ty -> FnBuilder -> Either FrontErr RegionEnd
emitLiveFin loc dest n x ty b = branchFin loc dest (liveBelowB loc n x ty b)

export
emitNarrowFin : Loc -> CrashCause -> UOpId -> Maybe Integer -> Ty -> FnBuilder -> Either FrontErr RegionEnd
emitNarrowFin loc cause x bound ty b =
  if maybe False (<= 0) bound then Right (CrashAt cause loc, b)
  else branchFin loc (RequireFin cause) (narrowBelowB loc x bound ty b)

export
emitStrengthenFin : Loc -> CtorInfo -> CtorInfo -> UOpId -> Ty -> Ty -> Integer -> FnBuilder ->
                    Either FrontErr RegionEnd
emitStrengthenFin loc none some x src dst bound b =
  if bound <= 0 then yieldB (emitCon loc none [] b)
  else let lim = maybe bound (min bound) (tyFinBound dst) in case src of
    TBig => branchFin loc (OptionalFin none some) (narrowBelowB loc x (Just lim) dst b)
    _ => do
      fv <- emitFinUnwrap loc x src b
      let (limit, b1) = emitConst (CBits fv.fvWidth Unsigned lim) fv.fvBuilder
      (ok, b2) <- emitPrimAlu loc AluULt TBool [fv.fvRaw, limit] b1
      let value = if dst == TBig then emitCast loc CastNumWiden TBig fv.fvRaw
                  else \ba => emitFinWrap loc fv.fvRaw lim ba dst
      branchFin loc (OptionalFin none some) (Right (ok, value, b2))
