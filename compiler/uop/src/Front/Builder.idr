-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing flat-arena UOp builder.
|||
||| Scalar recipes share within a lexical scope. Reads, guards and calls
||| bind their result in order. A child inherits the parent's bindings and
||| recipes together, unless it runs in isolation.
module Front.Builder

import Algebra
import Core.Binary.Prims
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.TT
import Core.TT.Stored
import Core.TT.Term
import Core.TTC
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Front.Diag
import Front.Lower.Env
import public Front.Lower.Premise
import Hash.KT128
import Hash.KT128.Raw
import Idris.Snapshot
import Libraries.Data.List.SizeOf
import Libraries.Data.NatSet
import Libraries.Utils.Binary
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
import UOp.Wire

%default total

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
  compare (RuntimeBinder t m) (RuntimeBinder u n) = cmpTy t u <+> compare (ownershipCode m) (ownershipCode n)

record ClosSigKey where
  constructor MkClosSigKey
  sigBinder : ClosBinder
  sigRet    : Ty

Eq ClosSigKey where
  a == b = a.sigBinder == b.sigBinder && a.sigRet == b.sigRet

Ord ClosSigKey where
  compare a b = compare a.sigBinder b.sigBinder <+> cmpTy a.sigRet b.sigRet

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

-- Inserting the erased length never exchanges the two live fields.
public export
data ConsOrder : Nat -> Type where
  ListOrder : ConsOrder 3
  BeforeType : ConsOrder 4
  BeforeHead : ConsOrder 4
  BeforeTail : ConsOrder 4

public export
record ConsShape (arity : Nat) where
  constructor MkConsShape
  ctorName : Name
  order : ConsOrder arity

public export
record CarrierInfo where
  constructor MkCarrierInfo
  carrierNil : Name
  carrierCons : ConsShape 3

public export
record SequenceLayout where
  constructor Realization
  familyKey : Digest
  eliminator, sourceNil : Name
  sourceCons : ConsShape 4
  carrier : CarrierInfo

public export
data BoundaryDirection = ToCarrier | FromCarrier

public export
operandIndex : BoundaryDirection -> Nat
operandIndex ToCarrier = 2
operandIndex FromCarrier = 1

public export
data CallDest = DestExpr | DestTail

export
slots : ConsOrder ar -> (Nat, Nat)
slots ListOrder  = (1,2)
slots BeforeType = (2,3)
slots BeforeHead = (2,3)
slots BeforeTail = (1,3)

export
fields : ConsOrder ar -> List a -> Maybe (a, a)
fields order args = do
  let (h,t) = slots order
  guard (length args == S t)
  [| MkPair (getAt h args) (getAt t args) |]

-- Conversion and elimination require the same two distinct arms.
export
matchTwoCtorCase : {auto c : Ref Ctxt Defs} -> {0 pmArgs : Scope} ->
                   Body pmArgs -> Nat -> Name -> ConsShape ar -> e ->
                   ({0 vs : Scope} -> Nat -> Term vs -> Either e ()) ->
                   ({0 vs : Scope} -> Nat -> Nat -> Nat -> Term vs -> Either e ()) -> Core (Either e ())
matchTwoCtorCase body scrutPos nilCon shape wrong checkNil checkCons =
  walkTree body $ \leaf, tree => case tree of
    Case idx _ _ [a1, a2] => do
      True <- pure (idx == scrutPos) | False => pure (Left wrong)
      Right r1 <- checkAlt leaf a1 | Left err => pure (Left err)
      Right r2 <- checkAlt leaf a2 | Left err => pure (Left err)
      pure (if r1 /= r2 then Right () else Left wrong)
    _ => pure (Left wrong)
  where
    checkAlt : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> CaseAlt' t vs -> Core (Either e Int)
    checkAlt leaf (ConCase cn tag cargs (STerm _ rhs)) = do
      fullC <- toFullNames cn
      rtm <- leafTerm leaf rhs >>= toFullNames
      let nCargs = length cargs
      pure $ map (const tag) $
        if fullC == nilCon && tag == 0 && nCargs == 1 then checkNil nCargs rtm
        else if fullC == shape.ctorName && tag == 1 then
          let (h,t) = slots shape.order in if nCargs == S t then checkCons nCargs h t rtm else Left wrong
        else Left wrong
    checkAlt _ _ = pure (Left wrong)

-- Only the body of the resolved declaration can license dropping this call.
export
data Crossing : (0 w : CheckedWorld) -> (0 gd : GlobalDef) -> (0 args : List (Term vs)) -> Type where
  Structural : Declaration w gd -> Name -> Name -> SequenceLayout -> (dir : BoundaryDirection) ->
               (x : Term vs) -> (0 chosen : getAt (operandIndex dir) args = Just x) -> Crossing w gd args

export
isLocalIdx : Nat -> Term vs -> Bool
isLocalIdx want tm = case stripWrap tm of Local _ _ i _ => i == want; _ => False

export
checkCrossing : {auto c : Ref Ctxt Defs} -> (gd : GlobalDef) -> Declaration w gd ->
                (actuals : List (Term vs)) -> Name -> SequenceLayout -> BoundaryDirection ->
                Core (Maybe (Crossing w gd actuals))
checkCrossing gd decl actuals family spec dir = do
  PMDef _ xs body <- pure gd.definition | _ => pure Nothing
  fn <- toFullNames (declarationName decl)
  let run : {0 src,dst : Nat} -> Name -> ConsShape src -> Name -> ConsShape dst -> Core (Either () ())
      run srcNil srcCons dstNil dstCons = matchTwoCtorCase body (operandIndex dir) srcNil srcCons ()
        (\_, rhs => case unwindApp (stripWrap rhs) of
          (Ref _ (DataCon 0 1) cn, [_]) => if cn == dstNil then Right () else Left ()
          _ => Left ())
        (\_, h, t, rhs => do
          (Ref _ (DataCon 1 size) cn, args) <- pure (unwindApp (stripWrap rhs)) | _ => Left ()
          Just (x,rest) <- pure (fields dstCons.order args) | Nothing => Left ()
          (Ref _ Func callee, rec) <- pure (unwindApp (stripWrap rest)) | _ => Left ()
          if cn == dstCons.ctorName && size == length args && isLocalIdx h x && callee == fn && length rec == length xs
             && maybe False (isLocalIdx t) (getAt (operandIndex dir) rec) then Right () else Left ())
  Right () <- (case dir of
    ToCarrier => run spec.sourceNil spec.sourceCons spec.carrier.carrierNil spec.carrier.carrierCons
    FromCarrier => run spec.carrier.carrierNil spec.carrier.carrierCons spec.sourceNil spec.sourceCons)
    | Left () => pure Nothing
  select fn dir actuals
  where
    select : Name -> (d : BoundaryDirection) -> (args : List (Term vs)) -> Core (Maybe (Crossing w gd args))
    select n ToCarrier [_,_,x] = pure (Just (Structural decl n family spec ToCarrier x Refl))
    select n FromCarrier [_,x] = pure (Just (Structural decl n family spec FromCarrier x Refl))
    select _ _ _ = throw (InternalError "unsaturated carrier operand")

-- Use the checker’s own binder, locale and full-name tables. One arena
-- shares the actuals (including erased ones), refinements and captures.
valueWriter : {auto b : BinCursor} -> {auto sp : Spelling} -> LocalVal -> Freeze (Core ())
valueWriter VErased = pure (tag 4)
valueWriter (VRuntime u ty) = pure (tag 5 >> putNatural u.ordinal >> toBuf (encodeTy ty))
valueWriter (VStatic t) = (\i => tag 6 >> writePos i) <$> freeze t
valueWriter (VRefined u ty t) = (\i => tag 7 >> putNatural u.ordinal >> toBuf (encodeTy ty) >> writePos i) <$> freeze t
valueWriter (VStaticCap t caps) = (\i => tag 8 >> writePos i >> toBuf (encodeList (encodePair encodeId encodeTy) caps)) <$> freeze t

scopeWriter : {auto b : BinCursor} -> {auto sp : Spelling} -> LocalEnv vs -> Freeze (Core ())
scopeWriter LNil = pure (tag 0)
scopeWriter (LIndex x xs) = (\next => do tag 1; putNatural x.varIdx; next) <$> scopeWriter xs
scopeWriter (LWitness pairs xs) = do
  ps <- traverse (\(l,r) => [| MkPair (freeze l) (freeze r) |]) pairs
  next <- scopeWriter xs
  pure $ do tag 2; putNatural (length ps); for_ ps (\(l,r) => writePos l >> writePos r); next
scopeWriter (LTerm t v xs) = [| (\i, here, next => tag 3 >> writePos i >> here >> next) (freeze t) (valueWriter v) (scopeWriter xs) |]
scopeWriter (LCons v xs) = [| (\here, next => here >> next) (valueWriter v) (scopeWriter xs) |]

-- The digest only binds replay to this independently checked application.
-- It can never issue a conversion or select its operand.
application : {auto c : Ref Ctxt Defs} -> Maybe Name -> FC -> List Name ->
              LocalEnv vs -> List (Term vs) -> Core Digest
application owner fc names env args = do
  buf <- initBinaryS 256
  sp <- initSpelling
  toBuf !(traverseOpt toFullNames owner)
  toBuf fc
  toBuf !(traverse toFullNames names)
  let (arena,(roots,writeScope)) = frozenArena [| MkPair (traverse freeze args) (scopeWriter env) |]
  writeArena (!(get Ctxt)).gamma arena
  putNatural (length roots)
  traverse_ writePos roots
  writeScope
  putTables sp
  putSpellings sp
  image <- freezeBinary buf
  Just bytes <- coreLift (slice image.buf 0 image.used) | Nothing => throw (InternalError "invalid application extent")
  coreLift (hashRawSlices [bytes])

data CarrierUse : Type where
  Elided : RegionId -> (depth : Nat) -> Loc -> (producer,family,substitution : Digest) ->
           ConsOrder 4 -> BoundaryDirection -> Ty -> CallDest -> UOpId -> {0 actuals : List (Term vs)} ->
           {0 bindings : LocalEnv vs} -> (0 license : Crossing w gd actuals) -> CarrierUse

-- The prefix ends at the reserved ordinal. Its operand starts immediately
-- after it, even when both select the same value or tail terminator.
data UseSpan : (0 lo, hi : Nat) -> Type where
  NoUses : UseSpan i i
  NestedUse : (i : Nat) -> UseSpan lo i -> CarrierUse -> UseSpan start hi ->
              (0 adjacent : start = S i) -> UseSpan lo hi

data Reservations : Type where
  Span : (lo, hi : Nat) -> UseSpan lo hi -> Reservations

export
data CarrierOutcome = Kept FnId Nat CarrierUse

orderedUses : FnId -> UseSpan lo hi -> List CarrierOutcome -> List CarrierOutcome
orderedUses _ NoUses rest = rest
orderedUses f (NestedUse i prior use nested _) rest =
  orderedUses f prior (Kept f i use :: orderedUses f nested rest)

export
carrierSite : CarrierOutcome -> (FnId, RegionId, Nat, UOpId)
carrierSite (Kept f i (Elided r _ _ _ _ _ _ _ _ _ u _)) = (f,r,i,u)

export
carrierBytes : CarrierOutcome -> List Bits8
carrierBytes (Kept f i (Elided r depth loc key family substitution slots dir ty dest u _)) =
  encodeId f ++ encodeId r ++ encodeNat i ++ encodeNat depth ++ encodeLoc loc ++
  digest key ++ digest family ++ digest substitution ++
  [order slots, cast (operandIndex dir), case dest of DestExpr => 0; DestTail => 1] ++
  encodeTy ty ++ encodeId u
  where
    order : ConsOrder 4 -> Bits8
    order BeforeType = 0
    order BeforeHead = 1
    order BeforeTail = 2
    digest : Digest -> List Bits8
    digest d = let (a,b,c,e) = toWordsLE d in concatMap encodeBits64LE [a,b,c,e]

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
  uses            : Reservations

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
  in (map argId root.args, MkFnBuilder info next rgns [] [] root AtRoot [] (Span 0 0 NoUses))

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

selected : {0 args : List (Term vs)} -> Crossing w gd args -> Term vs
selected (Structural _ _ _ _ _ x _) = x

reserve : FnBuilder -> FnBuilder
reserve b = let Span _ i _ = b.uses in { uses := Span (S i) (S i) NoUses } b

discharge : (m : CallDest) -> (args : List (Term vs)) -> Crossing w gd args ->
            FC -> LocalEnv vs -> Ty -> FnBuilder -> Digest -> CallOut m -> Either FrontErr (CallOut m)
discharge m args permit@(Structural decl _ _ rep dir _ _) fc env ty b key result =
  let Span lo i prior = b.uses
      loc = fcToLoc fc
      keep : UOpId -> FnBuilder -> Either FrontErr FnBuilder
      keep u out = do
        True <- pure (builderFn b == builderFn out && builderRegionId b == builderRegionId out)
          | False => Left (badOperand loc "carrier left its lexical region")
        let Span start hi nested = out.uses
        Yes adjacent <- pure (decNat start (S i))
          | No _ => Left (badOperand loc "carrier returned a different reservation")
        let site = Elided (builderRegionId b) (envSize env).size loc
                          (producerKey decl) rep.familyKey key rep.sourceCons.order dir ty m u
                          {actuals=args} {bindings=env} permit
        Right ({ uses := Span lo hi (NestedUse i prior site nested adjacent) } out)
  in case m of
    DestExpr => let (u,out) = result in do
      atSite loc (checkOperands out [u] [ty] "carrier")
      (u,) <$> keep u out
    DestTail => let (exit,out) = result in (exit,) <$> keep (nextId out) out

-- A local can only return its own slot. An application must account for
-- its operand from the reserved builder before consuming that result.
export
data Lowered : CheckedWorld -> Maybe Name -> LocalEnv vs -> Ty -> (Term vs, List (Term vs)) ->
               FnBuilder -> (m : CallDest) -> CallOut m -> Type where
  ReadLocal : {0 p : IsVar nm i vs} -> (0 read : rtValOf (lookupLocal i env p) = Just (u,ty)) ->
              Lowered w owner env ty (Local fc hint i p, []) b m (liftCallOut m (u,b))
  Crossed : {0 args : List (Term vs)} -> (0 law : Crossing w gd args) ->
            (0 operand : Lowered w owner env ty (unwindApp (selected law)) (reserve b) m result) ->
            (0 exact : discharge m args law fc env ty b key result = Right out) ->
            Lowered w owner env ty (Ref fc Func gd.fullname, args) b m out

export 0 localRead : {0 p : IsVar nm i vs} -> rtValOf (lookupLocal i env p) = Just (u,ty) ->
                     Lowered w owner env ty (Local fc hint i p, []) b m (liftCallOut m (u,b))
localRead read = ReadLocal read

public export
0 OperandLowering : CheckedWorld -> Maybe Name -> LocalEnv vs -> Ty -> CallDest -> Type
OperandLowering {vs} w owner env ty m = (x : Term vs) -> (start : FnBuilder) ->
  Core (Either FrontErr (Subset (CallOut m) (Lowered w owner env ty (unwindApp x) start m)))

export
lowerCrossing : {auto c : Ref Ctxt Defs} -> (m : CallDest) -> (args : List (Term vs)) ->
                Crossing w gd args -> (owner : Maybe Name) -> (fc : FC) -> (env : LocalEnv vs) -> (ty : Ty) ->
                (b : FnBuilder) -> OperandLowering w owner env ty m ->
                Core (Either FrontErr (Subset (CallOut m) (Lowered w owner env ty (Ref fc Func gd.fullname, args) b m)))
lowerCrossing m args law@(Structural _ fn fam rep _ x _) owner fc env ty b lower = do
  key <- application owner fc [fn,fam,rep.eliminator,rep.sourceNil,rep.sourceCons.ctorName,
                              rep.carrier.carrierNil,rep.carrier.carrierCons.ctorName] env args
  Right (Element result operand) <- lower x (reserve b) | Left err => pure (Left err)
  pure (finish key result operand)
  where
    finish : (key : Digest) -> (result : CallOut m) ->
             (0 operand : Lowered w owner env ty (unwindApp (selected law)) (reserve b) m result) ->
             Either FrontErr (Subset (CallOut m) (Lowered w owner env ty (Ref fc Func gd.fullname, args) b m))
    finish key result operand with (discharge m args law fc env ty b key result) proof exact
      _ | Left err = Left err
      _ | Right out = Right (Element out (Crossed law operand exact))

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

-- A nested operand may finish a region, but only a complete function owns
-- the prefix starting at zero. Release the builder's scope tables here.
completeBody : RegionEnd -> Either RegionError (FnGraph, Sites, List CarrierOutcome)
completeBody (exit, b) = do
  AtRoot <- pure b.parents | InSub {} => Left (ErrFinishWithOpenSub b.current.rgnId)
  Span Z _ uses <- pure b.uses | Span (S _) _ _ => Left (ErrBinding "unfinished carrier reservation")
  nd <- terminal exit b
  let root = b.current
      sealed = seal root Nothing RgnFnBody nd.nodeId
      graph = MkFnGraph b.self.fnId b.self.mangledName root.result root.rgnId
                (reverse (nd :: b.nodesRev)) (reverse (sealed :: b.finishedRgnsRev))
      sites = foldl (\acc, (u, site) => (graph.fnId, u, site) :: acc) [] b.origins
  Right (graph, sites, orderedUses graph.fnId uses [])

export
data BuiltBody : Type where
  Finalized : (0 end : RegionEnd) -> (body : (FnGraph, Sites, List CarrierOutcome)) ->
              (0 exact : completeBody end = Right body) -> BuiltBody

export bodyGraph : BuiltBody -> FnGraph
bodyGraph (Finalized _ (graph, _, _) _) = graph
export bodyInfo : BuiltBody -> FnInfo
bodyInfo b = let g = bodyGraph b in MkFnInfo g.fnId g.fnName g.params g.retTy
export 0 bodyId : (b : BuiltBody) -> (bodyGraph b).fnId = (bodyInfo b).fnId
bodyId b = Refl
export bodySites : BuiltBody -> Sites
bodySites (Finalized _ (_, sites, _) _) = sites
export bodyUses : BuiltBody -> List CarrierOutcome
bodyUses (Finalized _ (_, _, uses) _) = uses

export
finishRoot : RegionEnd -> Either RegionError BuiltBody
finishRoot end with (completeBody end) proof exact
  _ | Left err = Left err
  _ | Right body = Right (Finalized end body exact)

-- A direct worker starts with exactly its declared arguments in order.
-- Projected environments, IO execution and branching require their own rules.
public export
data Specialized : {0 gd : GlobalDef} -> Declaration w gd -> Bool -> BuiltBody -> Type where
  DirectLeaf : {0 gd : GlobalDef} -> {0 decl : Declaration w gd} -> {0 b : BuiltBody} ->
               (0 pm : gd.definition = PMDef meta vs source) -> (0 tree : TreeOf source (STerm i rhs)) ->
               (0 runtime : gd.eraseArgs = NatSet.empty) ->
               (0 bound : prependLocalsExact vs (zipWith (\u,p => VRuntime u (fst p))
                            (fst (initFnBuilder (bodyInfo b))) (bodyInfo b).paramTys) LNil = Just env) ->
               (0 lowered : Lowered w (Just (declarationName decl)) env (bodyInfo b).retTy
                             (unwindApp (ownScope rhs)) (snd (initFnBuilder (bodyInfo b))) DestTail end) ->
               (0 sealed : finishRoot end = Right b) -> Specialized decl False b

public export
data Accounted : CheckedWorld -> BuiltBody -> Type where
  Worker : {0 decl : Declaration w gd} -> (0 source : Specialized decl execIO b) -> Accounted w b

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
freshPairOrder loc ci x y (MkFnBuilder _ _ _ _ _ (MkOpenRegion _ _ _ _ _ _) _ _ _) t other live fields supplied cell =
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

public export
data Provider hook = LibraryHook hook | Service BuiltinSym | ImportLeaf RustLeaf

-- The approved image fixes the declaration, including its complete type,
-- and the operation. Resolving the same name in a new image is insufficient.
0 Permitted : RustRegistry -> Provider hook -> Type
Permitted imports (ImportLeaf leaf) = resolveImport imports leaf.symbol = Just leaf
Permitted _ (Service sym) = elem sym [SymIoGrant, SymIoJobs, SymKt128Init, SymKt128Update, SymKt128Finalize, SymKt128Oneshot] = True
Permitted _ (LibraryHook _) = ()

export
record Providers (0 hook : Type) (0 w : CheckedWorld) (0 imports : RustRegistry) where
  constructor ApprovedImages
  0 rows : List (Digest, GlobalDef, Provider hook)
  choose : (gd : GlobalDef) -> (decl : Declaration w gd) ->
           Maybe (Subset (Provider hook) (\op => (Elem (producerKey decl, gd, op) rows, Permitted imports op)))

export 0 Granted : Providers hook w imports -> Declaration w gd -> Provider hook -> Type
Granted {gd} {imports} sources decl op = (Elem (producerKey decl, gd, op) sources.rows, Permitted imports op)

export
provider : (sources : Providers hook w imports) -> (gd : GlobalDef) -> (decl : Declaration w gd) ->
           Maybe (Subset (Provider hook) (Granted sources decl))
provider sources = sources.choose

export
emitImport : Loc -> (imports : RustRegistry) -> {0 sources : Providers hook w imports} ->
             {0 decl : Declaration w gd} -> (leaf : RustLeaf) -> (0 allowed : Granted sources decl (ImportLeaf leaf)) ->
             List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitImport loc imports leaf _ = emitExternal loc imports (RustCall leaf.symbol) leaf.result

export
emitService : Loc -> {0 sources : Providers hook w imports} -> {0 decl : Declaration w gd} ->
              (sym : BuiltinSym) -> (0 allowed : Granted sources decl (Service sym)) ->
              List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitService loc sym _ = emitBuiltin loc sym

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
