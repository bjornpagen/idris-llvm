-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Call, constructor, primitive, union-coercion, and closure-application lowering.
module Front.Lower.Call

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Normalise
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TT.Var
import Core.Value
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import Decidable.Equality
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.Hooks.Strings
import Front.Lower.Hooks.Util
import Front.Lower.Refine
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Lower.Unify
import Front.Prims.Hooks
import Front.Prims.Types
import Idris.Snapshot
import Libraries.Data.IntMap
import Libraries.Data.NatSet
import Libraries.Data.StringMap
import System.Path
import Data.SortedMap
import System.File
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

-- The terms in a plan have already been read with total definitions only.
peelClosTerms : FC -> ClosedTerm -> (ClosedTerm, ClosedTerm)
peelClosTerms fc (Bind _ _ (Pi _ _ _ dom) cod) = (dom, subst (Erased fc Placeholder) cod)
peelClosTerms fc ty = (Erased fc Placeholder, fromMaybe (Erased fc Placeholder) (ioHead ty))

evaluated : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
evaluated tm = normaliseOpts indexOpts !(get Ctxt) Env.empty tm >>= toFullNames

innerOf : ClosedTerm -> ClosedTerm
innerOf (TDelayed _ _ t) = t
innerOf t = t

-- A key finds a candidate. Only the actual scoped type can identify
-- a shared subtree or a recursive call of the same transport helper.
shapeId : {auto ls : Ref LSt (LowerState world)} -> FC -> Ty -> ClosedTerm -> Core (Either FrontErr Nat)
shapeId fc layout t = do
  (next, ids) <- (.castShapes) <$> get LSt
  let key = (layout, termKey t)
  case SortedMap.lookup key ids of
    Just (i, old) => if sameIndex Reopening old t then ok i else
      failE (refuse RefType fc "ambiguous transport endpoint" "use a concrete payload type")
    Nothing => do
      update LSt { castShapes := (S next, SortedMap.insert key (next, t) ids) }
      ok next

-- Storage can establish a closed range. An open Fin is a pending
-- obligation even where both endpoints use the very same big integer.
data RangeNeed = InLayout | FinInLayout Integer | CheckFin Integer | UnknownFin | Inspect | UnknownRange

isInLayout : RangeNeed -> Bool
isInLayout InLayout        = True
isInLayout (FinInLayout _) = True
isInLayout _               = False

isFinRange : RangeNeed -> Bool
isFinRange (FinInLayout _) = True
isFinRange (CheckFin _)    = True
isFinRange UnknownFin      = True
isFinRange _               = False

isEmptyFinRange : RangeNeed -> Bool
isEmptyFinRange (FinInLayout 0) = True
isEmptyFinRange (CheckFin 0)    = True
isEmptyFinRange _               = False

isUnknownRange : RangeNeed -> Bool
isUnknownRange UnknownFin   = True
isUnknownRange UnknownRange = True
isUnknownRange _            = False

record CastEnd (0 layout : Ty) where
  constructor AtBounds
  payload : ClosedTerm
  bounds : RangeNeed

demands : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
          FC -> ClosedTerm -> (ty : Ty) -> Core (Either FrontErr (CastEnd ty))
demands fc tm ty = do
  Right payload <- transportPayload fc tm | Left err => failE err
  ok (AtBounds payload !(own payload))
 where
  own : ClosedTerm -> Core RangeNeed
  own t = do
    True <- pure (finStorage ty)
      | False => pure (if isFloatTy ty || ty == TStr || ty == TBool || ty == TChar ||
                          (case ty of TInt _ Signed => True; _ => False) then InLayout else Inspect)
    Just index <- finIndex t
      | Nothing => case t of
          Ref _ (TyCon _) tn => pure (if classifyTyConName !(toFullNames tn) == Just STNat then Inspect else InLayout)
          PrimVal _ (PrT _) => pure InLayout
          _ => pure (if ty == TBig then UnknownRange else InLayout)
    Just n <- closedNatBound index | Nothing => pure UnknownFin
    pure (if maybe True (n <) (tyFinBound ty) then CheckFin n else FinInLayout n)

-- A total proof is not a range certificate. A move across an erased
-- premise always owes the destination its invariants.
data Basis = ByWitness | SameType

byWitness : Basis -> Bool
byWitness ByWitness = True
byWitness SameType = False

-- A closed contradiction refutes even a proof accepted as total. Conversely
-- compatible indices need not have the same physical representation.
data IndexAgreement = CompatibleIndices | ConflictingIndices
data CastPlan : (0 originTy, targetForm : Ty) -> Type where
  KeepValue : Basis -> (0 same : originTy = targetForm) -> CastPlan originTy targetForm
  CheckValue : IndexAgreement -> CastEnd originTy -> CastEnd targetForm -> NatSet -> CastPlan originTy targetForm

isTSum : Ty -> Bool
isTSum (TSum _) = True
isTSum _        = False

-- A passage compares its two indices in one scope. Closing them for
-- layout first would erase the identity of every captured parameter.
data IndexScope : Basis -> Type where
  StoredFields : IndexScope basis
  CrossingAt : Passage -> List (Term vs) -> LocalEnv vs -> Term vs -> Term vs -> IndexScope ByWitness

transportEvidence : {auto c : Ref Ctxt Defs} -> IndexScope basis -> Core TransportEvidence
transportEvidence StoredFields = pure NoEvidence
transportEvidence (CrossingAt (Transfer bs _ srcPat dstPat) actuals env from to) =
  case (srcPat, dstPat) of
    (App _ fPat _, App _ gPat _) =>
      if sameIndex Transporting fPat gPat then
        case substEnvFor bs (reverse actuals) of
          Just (sub, []) => CommonPred <$> toFullNames (substStaticEnv env (instantiateAll sub fPat))
          _ => callerEvidence (PassageTerms srcPat dstPat from to)
      else callerEvidence (PassageTerms srcPat dstPat from to)
    _ => callerEvidence (PassageTerms srcPat dstPat from to)
  where
    callerEvidence : TransportEvidence -> Core TransportEvidence
    callerEvidence fallback = case (from, to) of
      (App _ f _, App _ g _) =>
        if sameIndex Transporting f g
          then CommonPred <$> toFullNames (substStaticEnv env f)
          else pure fallback
      _ => pure fallback
transportEvidence (CrossingAt UnverifiedTransfer _ env from to) =
  case (from, to) of
    (App _ f _, App _ g _) =>
      if sameIndex Transporting f g
        then CommonPred <$> toFullNames (substStaticEnv env f)
        else pure NoEvidence
    _ => pure NoEvidence

casting : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
          FC -> (basis : Basis) -> TransportEvidence -> ClosedTerm -> (s : Ty) -> ClosedTerm -> (d : Ty) -> Core (Either FrontErr (CastPlan s d))
casting fc basis ev srcTm srcTy dstTm dstTy = do
  src <- evaluated srcTm; dst <- evaluated dstTm
  -- Changing which arguments exist at runtime contradicts the function
  -- type even when its domain and codomain would each transport.
  let compatible = case (src, dst) of
        (Bind _ _ (Pi _ r _ _) _, Bind _ _ (Pi _ s _ _) _) =>
          isErased r == isErased s && termCompat src dst
        _ => termCompat src dst
      same = decEqTy srcTy dstTy
      direct = case same of
        Yes eq => toMaybe (compatible && (not (byWitness basis) || sameIndex Transporting src dst)) eq
        No _ => Nothing
  Nothing <- pure direct | Just eq => ok (KeepValue SameType eq)
  Right s <- demands fc src srcTy | Left err => failE err
  Right d <- demands fc dst dstTy | Left err => failE err
  let slotsIfSum : Core NatSet
      slotsIfSum = if byWitness basis && compatible && isTSum srcTy && isTSum dstTy
                     then snd <$> analyzeTransport False ev s.payload d.payload
                     else pure NatSet.empty
  case (same, compatible, s.bounds, d.bounds) of
    (Yes eq, False, Inspect, InLayout) =>
      if byWitness basis && srcTy == TBig && integerToNat d.payload s.payload
        then ok (KeepValue basis eq)
        else ok (CheckValue ConflictingIndices s d NatSet.empty)
    (Yes eq, True, sB, dB) =>
      if isInLayout sB && isInLayout dB
        then ok (KeepValue basis eq)
        else case (sB, dB) of
          (Inspect, Inspect) => do
            (sameRoles, unchanged) <- analyzeTransport True ev s.payload d.payload
            ok (if sameRoles then KeepValue basis eq else CheckValue CompatibleIndices s d unchanged)
          _ => CheckValue CompatibleIndices s d <$> slotsIfSum >>= ok
    _ => do
      unchanged <- slotsIfSum
      ok (CheckValue (if compatible then CompatibleIndices else ConflictingIndices) s d unchanged)

layoutMismatch : FC -> Ty -> Ty -> Core (Either FrontErr a)
layoutMismatch fc actTy expTy = failE (refuse RefType fc
  ("type mismatch: value has type " ++ show actTy ++ ", expected " ++ show expTy)
  "ensure expressions have consistent concrete types across calls and branches")

mutual
  ensureSumTransportFn : FC -> Basis -> NatSet -> CastEnd src -> SumInfo -> CastEnd dst -> SumInfo -> LowerM {world} FnInfo
  ensureSumTransportFn fc basis unchanged (AtBounds srcTyTm _) srcInfo (AtBounds dstTyTm _) dstInfo = do
    Right src <- shapeId fc (TSum srcInfo.sumId) srcTyTm | Left err => failE err
    Right dst <- shapeId fc (TSum dstInfo.sumId) dstTyTm | Left err => failE err
    st <- get LSt
    let loc = fcToLoc fc
        building = "__idr_transport_sum[" ++ show srcInfo.sumId ++ "," ++ show dstInfo.sumId
              ++ "," ++ show (byWitness basis) ++ "," ++ show (NatSet.toList unchanged) ++ "@" ++ show loc ++ "]"
        key = building ++ show (src, dst)
        pairFields : List (ClosedTerm, Ty) -> List (ClosedTerm, Ty) -> List Bool ->
                     List (UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder)))
        pairFields ((sTm, sTy) :: ss) ((dTm, dTy) :: ds) (fixed :: fs) =
          (\fU, b1 => if fixed && sTy == dTy then ok (fU, b1) else coerceTransport fc basis fU sTm sTy dTm dTy b1)
            :: pairFields ss ds fs
        pairFields ((sTm, sTy) :: ss) ((dTm, dTy) :: ds) [] =
          (\fU, b1 => coerceTransport fc basis fU sTm sTy dTm dTy b1)
            :: pairFields ss ds []
        pairFields _ _ _ = []
    -- An unseen recursive obligation does not prove the premise false.
    False <- pure (isJust (StringMap.lookup building st.fnMap) && isNothing (StringMap.lookup key st.fnMap))
      | True => failE (refuse RefType fc "recursive transport changes its index obligations"
                         "transport the elements before building the recursive value")
    withMemoFn key "idr___transport_sum" [(TSum srcInfo.sumId, Owned)] (TSum dstInfo.sumId) $ \fnI => do
      update LSt { fnMap $= StringMap.insert building (SpecPending fnI) }
      res <- buildSumTransport {originTy = srcTyTm} {targetForm = dstTyTm} loc fnI srcInfo dstInfo $
        \sCtor, dCtor, inDst, sameName => do
          Right (AvailableFields srcFlds) <- transportFields fc srcTyTm sCtor
            | Right (TransportBlocked excluded) => ok (ArmBlocked (OutsideSource excluded))
            | Left err => failE err
          Right (AvailableFields dstFlds) <- transportFields fc dstTyTm dCtor
            | Right (TransportBlocked excluded) => ok (ArmBlocked (OutsideTarget inDst sameName excluded))
            | Left err => failE err
          fixedMask <- if NatSet.isEmpty unchanged then pure []
                         else case !(constructorDecl sCtor.ctorName) of
                           Just (DeclaredCtor _ _ _ _ cTy (Just parent)) => do
                             sameFam <- (==) <$> toFullNames parent <*> toFullNames srcInfo.tyName
                             pure (if sameFam then unchangedCtorFieldMask unchanged cTy else [])
                           _ => pure []
          ok (ArmFields (pairFields srcFlds dstFlds fixedMask))
      update LSt { fnMap $= StringMap.delete building }
      case res of
        Left err => failE err
        Right (body ** acc) => do
          st' <- get LSt
          st'.installSupport body acc
          ok ()

  ||| The one walk that brings a value to the layout of another type (`Fin 6 -> Fin 1`,
  ||| `(Nat -> Fin 6) -> (Nat -> Fin 1)`, `Maybe (Fin 6) -> Maybe (Fin 1)`). Every number
  ||| on the way meets the bound of its new layout or ends the run. Two sums are one type
  ||| only if they were laid out for it: types known to differ are refused.
  coerceTransport : FC -> Basis -> UOpId -> ClosedTerm -> Ty -> ClosedTerm -> Ty ->
                    FnBuilder -> LowerM (UOpId, FnBuilder)
  coerceTransport fc basis uid srcGiven srcTy dstGiven dstTy b0 = do
    srcTyTm <- stated srcGiven srcTy; dstTyTm <- stated dstGiven dstTy
    bindL (casting fc basis NoEvidence srcTyTm srcTy dstTyTm dstTy) $ \case
      KeepValue _ _ => ok (uid, b0)
      CheckValue why src dst unchanged => case (basis, why) of
        (SameType, CompatibleIndices) => crossFamily fc uid srcTy dstTy src dst b0
        _ => checkTransport fc basis unchanged why uid srcTy dstTy src dst b0
    where
      stated : ClosedTerm -> Ty -> Core ClosedTerm
      stated tm (TSum sid) = if byWitness basis then pure tm else
        (\st => case lookupSumInfoReg sid st.sumReg of
          Just si => case si.origin of
            Nominal args => foldl (App fc) (Ref fc (TyCon (length args)) si.tyName) args
            _ => tm
          _ => tm) <$> get LSt
      stated tm _ = pure tm

  checkTransport : FC -> Basis -> NatSet -> IndexAgreement -> UOpId -> (src, dst : Ty) -> CastEnd src -> CastEnd dst ->
                   FnBuilder -> LowerM (UOpId, FnBuilder)
  checkTransport fc basis unchanged why uid srcTy dstTy src dst b0 = do
    when (traceLower !(get LSt)) $ coreLift (ignore $ fPutStrLn stderr
      ("[transport] " ++ show src.payload ++ " (" ++ show srcTy ++ ") -> " ++ show dst.payload ++ " (" ++ show dstTy ++ ") at " ++ show fc))
    let loc = fcToLoc fc
        mDstBnd = case dst.bounds of CheckFin n => Just n; _ => Nothing
        missing = isUnknownRange dst.bounds && byWitness basis
    let failOrCrash : Core (Either FrontErr (UOpId, FnBuilder))
        -- No look at the elements of an array or a cell would settle it: they can be
        -- written later through the old type.
        failOrCrash = case (basis, why) of
          (SameType, _) => layoutMismatch fc srcTy dstTy
          (ByWitness, ConflictingIndices) => bindL (ensureFinCrashFn fc dstTy) $ \info => pure (emitCall loc info [] b0)
          (ByWitness, CompatibleIndices) => failE (refuse RefType fc
            "the cast requires an index check through an opaque value" "transport the element before storing it")
    -- Refuting the equation rules out a free cast. A Fin can still meet
    -- its new bound, as can the fields of a constructor or a call result.
    let inspectable = case (basis, why, srcTy, dstTy) of
          (_, CompatibleIndices, _, _) => True
          (SameType, _, _, _) => False
          (_, _, TClosure _, TClosure _) => True
          (_, _, TMemo _, TMemo _) => True
          (_, _, TSum _, TSum _) => case (tyConHead src.payload, tyConHead dst.payload) of
            (Just (s, _), Just (d, _)) => s == d
            _ => False
          _ => (srcTy == TBig && dstTy == TBig && integerToNat src.payload dst.payload) ||
               (isFinRange src.bounds && isFinRange dst.bounds)
    if not inspectable then failOrCrash
      else if isEmptyFinRange src.bounds
        then do st <- get LSt; bindL (ensureFinCrashFn fc dstTy) $ \info => pure (emitCall (crashLoc st fc) info [] b0)
      else if missing
        then failE (refuse RefType fc "cannot establish the destination Fin bound for this transport"
                      "keep the bound live and transport the element before storing it")
      else bindL (emitFinCoerce fc mDstBnd uid srcTy dstTy b0) $ \case
        Just res => ok res
        Nothing => case (srcTy, dstTy) of
          (TClosure srcCid, TClosure dstCid) =>
            bindL (requireClosHandle fc srcCid) $ \srcH =>
            bindL (requireClosHandle fc dstCid) $ \dstH => do
              let (srcDomTm, srcCodTm) = peelClosTerms fc src.payload
                  (dstDomTm, dstCodTm) = peelClosTerms fc dst.payload
              bindL (pure (enterLambda loc dstH [(uid, TClosure srcCid)] b0)) $ \(pIds, b1) =>
                case (dstH.closBinder, srcH.closBinder, pIds) of
                  (RuntimeBinder dArgTy dMode, RuntimeBinder sArgTy sMode, [argU, capU]) =>
                    if dMode /= sMode then layoutMismatch fc srcTy dstTy else bindL (coerceTransport fc basis argU dstDomTm dArgTy srcDomTm sArgTy b1) $ \(argU', b2) =>
                    bindL (emitApplyHandleM fc srcH capU [argU'] b2) $ \(rawRes, b3) =>
                    bindL (coerceTransport fc basis rawRes srcCodTm srcH.retTy dstCodTm dstH.retTy b3) $ \(res', b4) =>
                      pure (finishBody loc (YieldValue res', b4))
                  (ErasedBinder, ErasedBinder, [capU]) =>
                    bindL (emitApplyHandleM fc srcH capU [] b1) $ \(rawRes, b2) =>
                    bindL (coerceTransport fc basis rawRes srcCodTm srcH.retTy dstCodTm dstH.retTy b2) $ \(res', b3) =>
                      pure (finishBody loc (YieldValue res', b3))
                  _ => failOrCrash
          (TSum srcSid, TSum dstSid) =>
            bindL (lookupSumInfo srcSid) $ \mSrc =>
            bindL (lookupSumInfo dstSid) $ \mDst =>
            case (mSrc, mDst) of
              (Just srcInfo, Just dstInfo) => case (srcInfo.origin, dstInfo.origin) of
                (Nominal _, Nominal _) => bindL (ensureSumTransportFn fc basis unchanged src srcInfo dst dstInfo) $ \info => pure (emitCall loc info [uid] b0)
                _ => failOrCrash
              _ => failE (refuse RefType fc ("missing sum layout during transport from " ++ show srcTy ++ " to " ++ show dstTy) "report this issue")
          (TMemo srcInner, TMemo dstInner) => do
            bindL (pure (enterMemo loc dstInner [(uid, TMemo srcInner)] b0)) $ \case
              ([capU], b1) => do
                st <- get LSt
                Right (forced, _, b2) <- pure (emitMemoForce (crashLoc st fc) capU b1) | Left err => failE err
                bindL (coerceTransport fc basis forced (innerOf src.payload) srcInner (innerOf dst.payload) dstInner b2) $ \(res', b3) =>
                  pure (finishBody loc (YieldValue res', b3))
              (_, b1) => failE (ErrInternal (builderFnName b1) Misfit)
          _ => failOrCrash

  -- A refined family may sit inside a field or the result of a closure.
  -- Its tag is checked at the point of projection, at any nesting depth.
  crossFamily : FC -> UOpId -> (s, d : Ty) -> CastEnd s -> CastEnd d -> FnBuilder -> LowerM (UOpId, FnBuilder)
  crossFamily fc uid s d src dst b = do
    reg <- (.sumReg) <$> get LSt
    let loc = fcToLoc fc
    Nothing <- pure (unionOf reg d >>= unionMember s)
      | Just ci => pure (emitCon loc ci (if s == TUnit then [] else [uid]) b)
    Just info <- pure (unionOf reg s)
      | Nothing => checkTransport fc SameType NatSet.empty CompatibleIndices uid s d src dst b
    let sole = case info.ctors of [_] => True; _ => False
        project = \ci, ty => bindL (pure (emitSelectMember loc sole ci uid b)) $ \(u, next) =>
          coerceTransport fc SameType u (Erased fc Placeholder) ty dst.payload d next
        member = unionMember d info
        held = numbers info
        numeric = finStorage d && maybe (not (isNil held)) (\ci => any (\arm => arm.ctorId == ci.ctorId) held) member
    case (numeric, held, member) of
      (True, [ci], _) => case ci.fieldTys of
        [] => project ci TUnit
        [ty] => project ci ty
        _ => layoutMismatch fc s d
      (True, _, _) => bindL (ensureUnionFinFn fc info) $ \fn =>
        bindL (pure (emitCall loc fn [uid] b)) $ \(n, next) =>
          coerceTransport fc SameType n (Erased fc Placeholder) TBig dst.payload d next
      (False, _, Just ci) => project ci d
      (False, _, Nothing) => layoutMismatch fc s d
    where
      unionOf : {0 w : CheckedWorld} -> SumRegistry w -> Ty -> Maybe SumInfo
      unionOf reg (TSum sid) = lookupSumInfoReg sid reg >>= \si => toMaybe si.isUnion si
      unionOf _ _ = Nothing

ctorFields : List Bool -> List (Term vars) -> List Ty -> Maybe (List (Term vars, Ty))
ctorFields mask args tys = sourceMask (length args) mask >>= \es => go es args tys
  where
    go : List Bool -> List (Term vars) -> List Ty -> Maybe (List (Term vars, Ty))
    go (True :: es) (_ :: as) ts = go es as ts
    go (False :: es) (a :: as) (t :: ts) = map ((a, t) ::) (go es as ts)
    go [] [] [] = Just []
    go _ _ _ = Nothing

export
coerceUnionValProof : {0 world : CheckedWorld} -> FC -> (uid : UOpId) -> (src, dst : Ty) -> (b : FnBuilder) ->
                      LowerM {world} (Subset (UOpId, FnBuilder) (\p => CoercedEnd world uid src dst b p))
coerceUnionValProof fc uid src dst b = case decEqTy src dst of
  Yes eq => ok (Element (uid, b) (CoerceSame eq))
  No neq => bindL (coerceTransport fc SameType uid (Erased fc Placeholder) src (Erased fc Placeholder) dst b) $ \out =>
              ok (Element out (CoerceDiff neq))

public export
coerceUnionVal : {0 world : CheckedWorld} -> FC -> UOpId -> Ty -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
coerceUnionVal fc uid s d b = map (\(Element out _) => out) <$> coerceUnionValProof fc uid s d b

-- An open-bound Fin producer (such as `toFin : Nat -> {0 n : Nat} -> Fin n`
-- using a partial proof) lowers to `TBig`. Preserve that `TBig` binding at a
-- `let` site so `finToNat` reads the un-truncated natural while any fixed-bound
-- consumer checks `< N` on narrowing.
isUntrustedOpenFinCall : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                         Term vars -> Core Bool
isUntrustedOpenFinCall tm = case fst (unwindApp tm) of
  Ref _ Func fn => do
    fullN <- toFullNames fn
    Just call <- fileCall fullN | _ => pure False
    Nothing <- pure (knownCall call) | Just _ => pure False
    let gdef = call.callee
    let PMDef {} = gdef.definition | _ => pure False
    False <- checksPayload fullN gdef | True => pure False
    if !(isOpenFinRet gdef.type) then not <$> isProofTermTrusted (Ref EmptyFC Func fullN) else pure False
  _ => pure False
  where
    isOpenFinRet : ClosedTerm -> Core Bool
    isOpenFinRet rawTy = normaliseHead rawTy >>= \case
      Bind _ _ (Pi {}) sc => isOpenFinRet (subst (Erased EmptyFC Placeholder) sc)
      ty => finIndex ty >>= maybe (pure False) (map isNothing . closedNatBound)

||| Classify and lower a `Let`/`PLet`/beta-reduced `Lam` argument into a `LocalVal`.
public export
bindLocalArg : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> RigCount -> Term vars -> Term vars ->
               FnBuilder -> LowerM {world} (LocalVal, FnBuilder)
bindLocalArg cb fc lenv rig val ty b0 =
  if isErased rig then ok (VStatic (substStaticEnv lenv val), b0)
  else
    let closedTy = substStaticEnv lenv ty in
    bindL (bindStaticArg cb fc lenv rig closedTy val b0) $ \case
      Just (lv, b1) => case rtValOf lv of
        Nothing => ok (lv, b1)
        Just _  => failE (ErrInternal (builderFnName b1) Misfit)
      Nothing => bindL (lowerTypeTerm fc closedTy) $ \vTy => do
        useBig <- if isJust (tyFinBound vTy) then isUntrustedOpenFinCall val else pure False
        let bindTy = if useBig then TBig else vTy
        bindL (lowerExprU cb fc lenv val bindTy b0) $ \(vUid, b1) =>
          ok (VRuntime vUid bindTy, b1)

||| Classify and lower a `Let`/`PLet` argument into a `LocalVal`, skipping runtime
||| evaluation of unused inert pattern/as-pattern reconstructions.
public export
bindLetArg : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> RigCount -> Term vars -> Term vars ->
             Term (x :: rest) -> FnBuilder -> LowerM {world} (LocalVal, FnBuilder)
bindLetArg cb fc lenv rig val ty sc b0 =
  if isErased rig then ok (VStatic (substStaticEnv lenv val), b0)
  else if not (NatSet.elem 0 (liveFreeIndicesSet 0 sc)) && not (isLinear rig) && !(inertValue lenv val)
    then ok (VStatic (substStaticEnv lenv val), b0)
    else bindLocalArg cb fc lenv rig val ty b0

-- A family can store a function that computes between any two binders.
-- Specialize just the next application, even when its input is erased.
polyArgument : FC -> ClosedTerm -> Term vars -> LocalEnv vars ->
               LowerM (Either ClosedTerm (Ty, OwnershipMode), ClosedTerm)
polyArgument fc rawTy a lenv = do
  Bind _ _ (Pi _ rig _ dom) cod <- normaliseHead rawTy
    | _ => failE (refuse RefType fc "expected a polymorphic function binder"
                    "supply exactly the parameters of the function or closure")
  Right stat <- (if isErased rig then ok True else specializeArg lenv rig dom a) | Left e => failE e
  known <- if isErased rig then pure True else if stat then not <$> hasRuntimeArg lenv a else pure False
  if known
    then do
      actual <- (if isErased rig then normaliseHead else closedActual pure dom) (substStaticEnv lenv a)
      ok (Left actual, subst actual cod)
    else bindL (lowerParameter fc rig dom) $ \arg =>
           ok (Right arg, subst (Erased fc Placeholder) cod)

invalidApplication : FC -> Ty -> Core (Either FrontErr a)
invalidApplication fc t = failE (refuse RefType fc ("unexpected application of " ++ show t)
                             "supply exactly the parameters of the function or closure")

public export
applyClosureArgs : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> UOpId -> Ty ->
                   List (Term vars) -> FnBuilder -> LowerM {world} (UOpId, Ty, FnBuilder)
applyClosureArgs _ _ _ curUid curTy [] b = ok (curUid, curTy, b)
applyClosureArgs cb fc lenv curUid curTy@(TSum sid) (a :: rest) b0 = do
  st <- get LSt
  case (.origin) <$> lookupSumInfoReg sid st.sumReg of
    Just (Functions polyTy) =>
      bindL (polyArgument fc polyTy a lenv) $ \(arg, remRetTy) =>
      bindL (lowerTypeTerm fc remRetTy) $ \retTy => do
        st1 <- get LSt
        let key : ApplyKey
            key = (sid, either (Left . termKey) (\(t,m) => Right (t, ownershipCode m)) arg, retTy)
        site <- case SortedMap.lookup key st1.polySites of
          Just s  => pure s
          Nothing => do
            info <- newFn ("__idris_poly_apply_" ++ show sid) ((TSum sid, Owned) :: either (const []) singleton arg) retTy
            let s = MkPolyApplySite info sid fc arg (SiteUnbuilt info)
            update LSt (registerPolySite sid key s)
            pure s
        let apply : List UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, Ty, FnBuilder))
            apply xs b = bindL (pure (emitCall (fcToLoc fc) site.function (curUid :: xs) b)) $ \(u, next) =>
                           applyClosureArgs cb fc lenv u retTy rest next
        case arg of
          Left _ => apply [] b0
          Right (dom, _) => bindL (lowerExprU cb fc lenv a dom b0) $ \(u, next) => apply [u] next
    _ => invalidApplication fc curTy
applyClosureArgs cb fc lenv uid ty@(TClosure cid) (a :: rest) b =
  bindL (requireClosHandle fc cid) $ \h =>
    let apply : List UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, Ty, FnBuilder))
        apply xs start = bindL (emitApplyHandleM fc h uid xs start) $ \(next, done) =>
                           applyClosureArgs cb fc lenv next h.retTy rest done
    in case h.closBinder of
      ErasedBinder => apply [] b
      RuntimeBinder dom _ => bindL (lowerExprU cb fc lenv a dom b) $ \(u, next) => apply [u] next
applyClosureArgs _ fc _ _ ty (_ :: _) _ = invalidApplication fc ty

-- Classify once before a possible union injection. The same declaration
-- and argument vector determine the inner representation.
lowerNamedCon : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> (name : Name) -> (kind : Maybe KnownDataCon) ->
                (0 origin : classifyDataCon name = kind) -> Int -> Nat ->
                List (Term vars) -> LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerNamedCon cb fc fullN kind origin tag arity args lenv expTy b0 = do
  let emitConstCoerce : ConstVal -> Core (Either FrontErr (UOpId, FnBuilder))
      emitConstCoerce cv = let (u, b1) = emitConst cv b0 in coerceUnionVal fc u (constTy cv) expTy b1
      succOf : Term vars -> Core (Either FrontErr (UOpId, FnBuilder))
      succOf nTm = bindL (lowerExprU cb fc lenv nTm TBig b0) $ \(nU, b1) =>
        let (one, b2) = emitConst (CBig 1) b1 in
        bindL (pure (emitBuiltin (fcToLoc fc) SymBigAdd [nU, one] b2)) $ \(res, b3) =>
          coerceUnionVal fc res TBig expTy b3
      partialCtor : Core (Either FrontErr (UOpId, FnBuilder))
      partialCtor = lowerPartialApp cb fc (DataCon tag arity) fullN arity args lenv expTy b0
      lowerFZ : List (Term vars) -> Core (Either FrontErr (UOpId, FnBuilder))
      lowerFZ fzArgs = do
        ty <- case (expTy, fzArgs) of
          (TSum _, [kTm]) => maybe TBig (\k => finTyForBound (k + 1)) <$> closedNatBound (substStaticEnv lenv kTm)
          _ => pure expTy
        emitConstCoerce (fromMaybe (CBig 0) (finLiteral ty Nothing 0))
      lowerFS : Term vars -> Term vars -> Core (Either FrontErr (UOpId, FnBuilder))
      lowerFS kTm nTm = case expTy of
        -- A successor never fits a singleton. Evaluate its argument
        -- before reporting the false premise, even when no bits survive.
        TUnit => do
          own <- maybe TBig finTyForBound <$> closedNatBound (substStaticEnv lenv kTm)
          bindL (lowerExprU cb fc lenv nTm own b0) $ \(_, b1) =>
            bindL (ensureFinCrashFn fc TUnit) $ \bad => pure (emitCall (fcToLoc fc) bad [] b1)
        TFin 2 => do
          own <- maybe TBig finTyForBound <$> closedNatBound (substStaticEnv lenv kTm)
          bindL (lowerExprU cb fc lenv nTm own b0) $ \(u, b1) =>
            bindL (coerceUnionVal fc u own TUnit b1) $ \(_, b2) => ok (emitConst (CFin 2 1) b2)
        TSum _ => do
          finTy <- maybe TBig (\k => finTyForBound (k + 1)) <$> closedNatBound (substStaticEnv lenv kTm)
          bindL (lowerNamedCon cb fc fullN kind origin tag arity args lenv finTy b0) $ \(u, b1) =>
            coerceUnionVal fc u finTy expTy b1
        -- The target's bound decides, not the constructor's own index: they differ
        -- under a false proof, and then the operand's coercion checks it.
        _ => flip (maybe (succOf nTm)) (tyFinBound expTy) $ \bnd =>
          let loc = fcToLoc fc; predTy = finTyForBound (bnd - 1) in
          bindL (lowerExprU cb fc lenv nTm predTy b0) $ \(xU, b1) =>
            pure (emitFinSucc loc xU predTy expTy b1)
  case kind of
    Just DCMkUnit  => emitConstCoerce CUnit
    Just DCFalse   => emitConstCoerce (CBool False)
    Just DCTrue    => emitConstCoerce (CBool True)
    Just DCZ       => emitConstCoerce (CBig 0)
    Just DCFZ      => lowerFZ args
    Just DCS       => case args of [nTm] => succOf nTm; _ => partialCtor
    Just DCFS      => case args of [kTm, nTm] => lowerFS kTm nTm; _ => partialCtor
    _ => case !(lookupWrapperCon fullN) of
      Just ws => case ws.wsTokIdx of
        Just tokIdx =>
          if length args == ws.wsDConArity
            then if !(condHoldsForDConArgs ws.wsTokenCond (AtCall lenv) args)
                   then case (getAt ws.wsValIdx args, getAt tokIdx args) of
                          (Just valTm, Just tokTm) =>
                            if ws.wsValIdx < tokIdx
                              then lowerWithIOVect cb fc lenv [(valTm, expTy)] [tokTm] expTy
                                     (\xs, done => Right (head xs, done)) b0
                              else bindL (lowerExprU cb fc lenv tokTm TUnit b0) $ \(_, b1) =>
                                     lowerExprU cb fc lenv valTm expTy b1
                          _ => partialCtor
                   else lowerSumCtor Nothing
            else partialCtor
        Nothing => case (length args == ws.wsDConArity, getAt ws.wsValIdx args) of
          (True, Just fnTm) =>
            if !(condHoldsForDConArgs ws.wsTokenCond (AtCall lenv) args)
              then lowerExprU cb fc lenv fnTm expTy b0
              else partialCtor
          _ => if ws.wsIsBuiltin then partialCtor else lowerSumCtor Nothing
      Nothing => case !(lookupSequenceCtor fullN) of
        Left rej => failE (refuseSequenceRep fc rej)
        Right projection => lowerSumCtor projection
  where
    emitDirectSumCtor : SumInfo -> Maybe (CtorProjection fullN) -> Core (Either FrontErr (UOpId, FnBuilder))
    emitDirectSumCtor sinfo projection = do
      let unavailable = refuse RefUnsupported fc ("constructor " ++ show fullN ++ " unavailable in sum#" ++ show sinfo.sumId)
                          "check constructor declaration and type arguments"
      Just (Element (ci, _, mask) _) <- pure (placeCtorProof sinfo fullN projection) | Nothing => failE unavailable
      False <- pure (ci.isImpossible || (isJust projection && (tag /= cast ci.ctorId || arity /= length mask)))
        | True => failE unavailable
      Just fields <- pure (ctorFields mask args ci.fieldTys)
        | Nothing => failE (refuse RefUnsupported fc ("constructor argument mismatch for " ++ show fullN)
                       "check the constructor arguments and erased parameters")
      bindL (lowerExprListH cb fc lenv fields b0) $ \(fUids, b1) => do
        Right (cUid, b2) <- pure (emitCon (fcToLoc fc) ci fUids b1) | Left err => failE err
        ignore (cb.cbRecordPureCon cUid fullN args lenv fUids expTy b2)
        ok (cUid, b2)

    lowerSumCtor : Maybe (CtorProjection fullN) -> Core (Either FrontErr (UOpId, FnBuilder))
    lowerSumCtor projection =
      if length args < arity then lowerPartialApp cb fc (DataCon tag arity) fullN arity args lenv expTy b0
      else case expTy of
        TSum sid =>
          bindL (lookupSumInfo sid) $ \case
            Nothing => failE (refuse RefUnsupported fc ("missing sum info for sum#" ++ show sid) "report this issue")
            Just sinfo =>
              if sinfo.isUnion
                then do
                  Just (cdef ** _) <- resolveDeclW fullN
                    | Nothing => failE (refuse RefUnsupported fc ("unknown constructor " ++ show fullN) "check constructor declaration")
                  bindL (partitionCallArgs fc arity cdef args lenv) $ \(params, _) =>
                    bindL (lowerTypeTerm fc params.result) $ \innerTy =>
                      case (innerTy, unionMember innerTy sinfo) of
                        (TSum _, Just uci) =>
                          bindL (lowerNamedCon cb fc fullN kind origin tag arity args lenv innerTy b0) $ \(innerU, b1) =>
                            pure (emitCon (fcToLoc fc) uci [innerU] b1)
                        _ => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " returns " ++ show innerTy ++ " outside union sum#" ++ show sid)
                                     "ensure the constructor has a concrete result type")
                else emitDirectSumCtor sinfo projection
        TUnit => do
          case !(resolveDeclW fullN) of
            Just (cdef ** _) =>
              bindL (partitionCallArgs fc arity cdef args lenv) $ \(params, rtTerms) =>
                map (map (emitConst CUnit)) (evaluateArgs cb fc params.steps rtTerms b0)
            Nothing => failE (refuse RefUnsupported fc ("unknown constructor " ++ show fullN)
                                 "import its declaration so every live argument can be evaluated")
        _     => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " has non-sum expected type " ++ show expTy)
                          "ensure constructor applications have concrete algebraic data types")

public export
lowerDataCon : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Name -> Int -> Nat -> List (Term vars) -> LocalEnv vars ->
               Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerDataCon cb fc dconName tag arity args lenv expTy b0 = do
  fullN <- toFullNames dconName
  lowerNamedCon cb fc fullN (classifyDataCon fullN) Refl tag arity args lenv expTy b0


-- Evaluate the declared operand even when the result is discarded.
-- Additional actuals apply only to the computed result, in source order.
supplied : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
           (Term vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)) ->
           Term vars -> Term vars -> List (Term vars) -> FnBuilder -> LowerM {world} (UOpId, Ty, FnBuilder)
supplied cb fc lenv evaluate tyTm value extra b0 =
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \source =>
  bindL (evaluate value source b0) $ \(u, paid) =>
    applyClosureArgs cb fc lenv u source extra paid

asResult : FC -> Ty -> (UOpId, Ty, FnBuilder) -> LowerM (UOpId, FnBuilder)
asResult fc target (v, ty, done) = coerceUnionVal fc v ty target done

data TailCompat : (m : CallDest) -> (0 b : FnBuilder) -> (0 fnRet, expTy : Ty) -> Type where
  DirectTail  : (0 same : fnRet = expTy) -> (0 inFn : returnsFromFn b = True) -> TailCompat DestTail b fnRet expTy
  CoerceValue : TailCompat m b fnRet expTy

total
tailCompat : (m : CallDest) -> (b : FnBuilder) -> (fnRet, expTy : Ty) -> TailCompat m b fnRet expTy
tailCompat DestExpr _ _ _ = CoerceValue
tailCompat DestTail b fnRet expTy = case (decEqTy fnRet expTy, decideBool (returnsFromFn b)) of
  (Yes same, IsTrue inFn) => DirectTail same inFn
  _                       => CoerceValue

data CallArity : (0 ar : Nat) -> (0 xs : List a) -> Type where
  UnderApp : (0 short : LT (length xs) ar) -> CallArity ar xs
  ExactApp : (0 exact : length xs = ar) -> CallArity ar xs
  OverApp  : (callArgs : List a) -> (firstExtra : a) -> (moreExtra : List a) ->
             (0 exact : length callArgs = ar) ->
             (0 split : callArgs ++ (firstExtra :: moreExtra) = xs) ->
             CallArity ar xs

total
classifyArity : (ar : Nat) -> (xs : List a) -> CallArity ar xs
classifyArity Z     []        = ExactApp Refl
classifyArity Z     (x :: xs) = OverApp [] x xs Refl Refl
classifyArity (S _) []        = UnderApp (LTESucc LTEZero)
classifyArity (S k) (x :: xs) = case classifyArity k xs of
  UnderApp p          => UnderApp (LTESucc p)
  ExactApp p          => ExactApp (cong S p)
  OverApp cs e es p q => OverApp (x :: cs) e es (cong S p) (cong (x ::) q)

public export
0 PrimOut : (0 w : CheckedWorld) -> {0 vs : Scope} -> LocalEnv vs -> {0 arity : Nat} -> PrimFn arity ->
            List (Term vs) -> Ty -> FnBuilder -> CallDest -> Type
PrimOut _ _ _ _ _ _ DestExpr = (UOpId, FnBuilder)
PrimOut w env pfn args expTy b0 DestTail = Subset RegionEnd (\e => PrimTailEnd w env pfn args expTy b0 e)

public export
0 FuncOut : (0 w : CheckedWorld) -> {0 vs : Scope} -> LocalEnv vs -> {0 gd : GlobalDef} ->
            Declaration w gd -> List (Term vs) -> LowerTarget -> FnBuilder -> CallDest -> Type
FuncOut _ _ _ _ _ _ DestExpr = (UOpId, FnBuilder)
FuncOut w env decl args tgt b0 DestTail = Subset RegionEnd (\e => FuncTailEnd w env decl args tgt b0 e)

yieldFuncOut : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
               {0 gd : GlobalDef} -> {0 decl : Declaration w gd} -> {0 args : List (Term vs)} ->
               {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} ->
               (m : CallDest) -> (UOpId, FnBuilder) -> FuncOut w env decl args tgt b0 m
yieldFuncOut DestExpr out    = out
yieldFuncOut DestTail (u, b) = Element (YieldValue u, b) (FuncTailYield Refl)

choosePrimDest : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                 {0 arity : Nat} -> {0 pfn : PrimFn arity} -> {0 args : List (Term vs)} ->
                 {0 expTy : Ty} -> {0 b0 : FnBuilder} ->
                 (m : CallDest) ->
                 Core (Either FrontErr (UOpId, FnBuilder)) ->
                 Core (Either FrontErr (Subset RegionEnd (\e => PrimTailEnd w env pfn args expTy b0 e))) ->
                 Core (Either FrontErr (PrimOut w env pfn args expTy b0 m))
choosePrimDest DestExpr onExpr _      = onExpr
choosePrimDest DestTail _      onTail = onTail

mkPrimOut : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
            {0 arity : Nat} -> {0 pfn : PrimFn arity} -> {0 args : List (Term vs)} ->
            {0 expTy : Ty} -> {0 b0 : FnBuilder} ->
            (m : CallDest) -> (out : (UOpId, FnBuilder)) ->
            (0 prf : PrimTailEnd w env pfn args expTy b0 (YieldValue (Builtin.fst out), Builtin.snd out)) ->
            PrimOut w env pfn args expTy b0 m
mkPrimOut DestExpr out    _   = out
mkPrimOut DestTail (u, b) prf = Element (YieldValue u, b) prf

chooseFuncDest : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                 {0 gd : GlobalDef} -> {0 decl : Declaration w gd} -> {0 args : List (Term vs)} ->
                 {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} ->
                 (m : CallDest) ->
                 Core (Either FrontErr (UOpId, FnBuilder)) ->
                 Core (Either FrontErr (Subset RegionEnd (\e => FuncTailEnd w env decl args tgt b0 e))) ->
                 Core (Either FrontErr (FuncOut w env decl args tgt b0 m))
chooseFuncDest DestExpr onExpr _      = onExpr
chooseFuncDest DestTail _      onTail = onTail

export
finishCall : {0 world : CheckedWorld} -> {0 vs : Scope} ->
             {0 gd : GlobalDef} -> {0 decl : Declaration world gd} -> {0 allArgs : List (Term vs)} ->
             {0 actuals : List RtArg} -> {0 argTys : List Ty} -> {0 b0 : FnBuilder} ->
             (m : CallDest) -> FC -> (env : LocalEnv vs) -> (gdVal : GlobalDef) -> (noteArgs : List (Term vs)) ->
             (fnInfo : FnInfo) -> (aUids : List UOpId) ->
             (tgt : LowerTarget) -> (b1 : FnBuilder) ->
             (0 argsOk : RtArgListEnd world actuals argTys b0 (aUids, b1)) ->
             LowerM {world} (FuncOut world env decl allArgs tgt b0 m)
finishCall DestExpr callFc env gdVal noteArgs fnInfo aUids tgt b1 _ =
  bindL (pure (emitCall (fcToLoc callFc) fnInfo aUids b1)) $ \(rUid, b2) =>
  bindL (coerceUnionVal callFc rUid fnInfo.retTy (targetTy tgt) b2) $ \out =>
    map (map (\(Element r _) => r)) (noteTransport DestExpr gdVal.location gdVal noteArgs env out)
finishCall DestTail callFc env gdVal noteArgs fnInfo aUids tgt b1 argsOk =
  case tailCompat DestTail b1 fnInfo.retTy (targetTy tgt) of
    DirectTail same inFn =>
      bindL (noteTransport DestTail gdVal.location gdVal noteArgs env (TailTo fnInfo aUids, b1)) $ \(Element out exitEq) =>
        ok (Element out (FuncTailDirect argsOk same inFn exitEq))
    CoerceValue =>
      bindL (pure (checkE (emitCall (fcToLoc callFc) fnInfo aUids b1))) $ \(Element (rUid, b2) callOk) =>
      bindL (coerceUnionValProof callFc rUid fnInfo.retTy (targetTy tgt) b2) $ \(Element (outU, bEnd) coerced) =>
      bindL (noteTransport DestTail gdVal.location gdVal noteArgs env (YieldValue outU, bEnd)) $ \(Element out exitEq) =>
        ok (Element out (FuncTailCallYield argsOk callOk coerced exitEq))

export
lowerHook : {0 world : CheckedWorld} -> LowerCallbacks world -> (fc : FC) -> SourceCall world -> List (Term vars) ->
            LocalEnv vars -> (expTy : Ty) -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerHook cb fc call args lenv expTy b0 = do
  let Just (FnHook hook) = knownCall call | _ => failE (ErrInternal (show call.callee.fullname) Misfit)
  True <- (case hook of
             HookFin (FinWeaken i) => checkRigs False (S i) i i call.callee.type
             _ => pure True)
    | False => failE (refuse RefPrimitive fc ("invalid Fin weakening telescope for " ++ show call.callee.fullname)
                        "use the standard weakening operation with all bounds erased")
  bindL (lowerExternalHook cb fc hook (declarationName call.origin) args lenv expTy b0) $ \(u, b1) =>
    bindL (pure (operandTy (fcToLoc fc) b1 u)) $ \ty =>
      coerceUnionVal fc u ty expTy b1

export
lowerCrashTailProof : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> (lenv : LocalEnv vars) ->
                      (args : List (Term vars)) -> {0 retTy : Ty} -> (b0 : FnBuilder) ->
                      LowerM {world} (Subset RegionEnd (\e => PrimTailEnd world lenv Crash args retTy b0 e))
lowerCrashTailProof cb callFc lenv args b0 = case viewRevHead args of
  RevCons msgTm _ revEq =>
    bindL (cb.lowerExprP callFc lenv msgTm TStr b0) $ \(Element (mUid, b1) msgOk) =>
      ok (Element (CrashMessage (fcToLoc callFc) mUid, b1) (PrimCrashMsg revEq msgOk))
  RevNil revEmpty =>
    ok (Element (CrashAt CrashUserMessage (fcToLoc callFc), b0) (PrimCrashBare revEmpty))

export
withInlineCallSite : {auto ls : Ref LSt (LowerState world)} -> FC -> GlobalDef -> Core a -> Core a
withInlineCallSite fc gdef act = do
  st <- get LSt
  let prev = st.activeFn
  if not (isUserFC st.userMods gdef.location) && isUserFC st.userMods fc
    then do put LSt ({ activeFn := { userCallFc := Just fc } prev } st); v <- act; update LSt { activeFn := prev }; pure v
    else act

applyAndCoerce : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> UOpId -> Ty ->
                 List (Term vars) -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
applyAndCoerce _ fc _ u ty [] expTy b = coerceUnionVal fc u ty expTy b
applyAndCoerce cb fc lenv u ty extra expTy b =
  bindL (applyClosureArgs cb fc lenv u ty extra b) $ \(appU, appTy, b') =>
    coerceUnionVal fc appU appTy expTy b'

export
lowerPrimApp : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> Name ->
               {arity : Nat} -> (pfn : PrimFn arity) -> (args : List (Term vars)) ->
               (lenv : LocalEnv vars) -> (expTy : Ty) -> (b0 : FnBuilder) ->
               LowerM {world} (PrimOut world lenv pfn args expTy b0 m)
lowerPrimApp m cb fc fullN BelieveMe args lenv expTy b0 = do
  st <- get LSt
  if isUserSite st.userMods st.activeFn.inUserCode fc || st.activeFn.inDecEqCore
    then failE (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset" "remove believe_me from the program")
    else believeArgs args
  where
    believeTail : {0 srcTm, dstTm, valTm : Term vars} -> {0 extra : List (Term vars)} ->
                  {0 sTy : Ty} -> {0 vU : UOpId} -> {0 b1 : FnBuilder} ->
                  (0 valOk : ExprEnd world lenv valTm sTy b0 (vU, b1)) ->
                  (appU : UOpId) -> (appTy : Ty) -> (b2 : FnBuilder) ->
                  (ty : Ty) ->
                  Core (Either FrontErr (Subset RegionEnd (\e => PrimTailEnd world lenv BelieveMe (srcTm :: dstTm :: valTm :: extra) ty b0 e)))
    believeTail valOk appU appTy b2 (TSum sid) =
      bindL (lookupSumInfo sid) $ \case
        Just si => case (isNilProof si.ctors, si.origin, decEq si.sumId sid) of
          (Just emptySum, Nominal _, Yes sumMatch) => do
            st' <- get LSt
            ok (Element (CrashAt CrashPremiseFalse (crashLoc st' fc), b2) (PrimBelieveVoid valOk sumMatch emptySum))
          _ =>
            bindL (coerceUnionValProof fc appU appTy (TSum sid) b2) $ \(Element (outU, b3) coerced) =>
              ok (Element (YieldValue outU, b3) (PrimBelieveYield valOk coerced))
        Nothing =>
          bindL (coerceUnionValProof fc appU appTy (TSum sid) b2) $ \(Element (outU, b3) coerced) =>
            ok (Element (YieldValue outU, b3) (PrimBelieveYield valOk coerced))
    believeTail valOk appU appTy b2 ty =
      bindL (coerceUnionValProof fc appU appTy ty b2) $ \(Element (outU, b3) coerced) =>
        ok (Element (YieldValue outU, b3) (PrimBelieveYield valOk coerced))

    believeArgs : (as : List (Term vars)) -> Core (Either FrontErr (PrimOut world lenv BelieveMe as expTy b0 m))
    believeArgs (srcTm :: dstTm :: valTm :: extra) =
      bindL (lowerTypeTerm fc (substStaticEnv lenv srcTm)) $ \sTy =>
      bindL (cb.lowerExprP fc lenv valTm sTy b0) $ \(Element (vU, b1) valOk) =>
      bindL (applyClosureArgs cb fc lenv vU sTy extra b1) $ \(appU, appTy, b2) =>
        choosePrimDest m
          (coerceUnionVal fc appU appTy expTy b2)
          (believeTail {srcTm} {dstTm} {valTm} {extra} {sTy} {vU} {b1} valOk appU appTy b2 expTy)
    believeArgs as = case classifyArity 3 as of
      UnderApp short =>
        bindL (lowerPartialApp cb fc Func fullN 3 as lenv expTy b0) $ \(outU, b1) =>
          ok (mkPrimOut m (outU, b1) (PrimPartial short))
      _ => failE (refuse RefPrimitive fc "prim__believe_me received unexpected arguments" "remove believe_me from the program")
lowerPrimApp DestExpr _ fc _ Crash _ _ _ _ =
  failE (refuse RefUnsupported fc "prim__crash in non-tail position" "place prim__crash in tail position")
lowerPrimApp DestTail cb fc _ Crash args lenv _ b0 =
  lowerCrashTailProof cb fc lenv args b0
lowerPrimApp m cb fc fullN {arity} pfn args lenv expTy b0 =
  case classifyArity arity args of
    UnderApp short =>
      bindL (lowerPartialApp cb fc Func fullN arity args lenv expTy b0) $ \(outU, b1) =>
        ok (mkPrimOut m (outU, b1) (PrimPartial short))
    _ =>
      bindL (lowerExprListProof cb fc lenv (zip args (primArgTys pfn)) b0) $ \(Element (aUids, b1) argsOk) =>
      bindL (pure (checkE (lowerPrimValue fc pfn aUids b1))) $ \(Element (u, b2) primOk) =>
      bindL (pure (checkE (operandTy (fcToLoc fc) b2 u))) $ \(Element ty tyOk) =>
      bindL (coerceUnionValProof fc u ty expTy b2) $ \(Element (outU, b3) coerced) =>
        ok (mkPrimOut m (outU, b3) (PrimSaturated argsOk primOk tyOk coerced))

export total
rustBuildDir : String -> String -> String
rustBuildDir build digest = build </> "rust" </> digest

-- Int and Int64 share a machine representation. Process services declare
-- Int and generated Rust transports declare Int64, including each extent.
ioResult : {auto c : Ref Ctxt Defs} -> PrimType -> List Ty -> ClosedTerm -> Core (Maybe ClosedTerm)
ioResult = ioResultWith @{Core.Core.Monad.CORE} normaliseHead

-- Instantiate the actual prefix: an erased element type can still occur
-- in the result. Only a fresh action with exactly its linear World left qualifies.
export
primitiveAction : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} -> LowerState world ->
                  Name -> List (Term vars) -> LocalEnv vars -> Core (Maybe (SourceCall world))
primitiveAction st n supplied env = do
  Just (Right call) <- resolveCall st !(toFullNames n) | _ => pure Nothing
  let Just (FnHook hook) = knownCall call | _ => pure Nothing
  True <- pure (isDirectPrimIOHook hook) | _ => pure Nothing
  Just past <- typePast True call.callee.type supplied env | _ => pure Nothing
  Just _ <- ioResult IntType [] (restOf past) | _ => pure Nothing
  pure (Just call)

ioSignature : {auto c : Ref Ctxt Defs} -> PrimType -> List Ty -> Ty -> ClosedTerm -> Core Bool
ioSignature = ioAbiOkWith @{Core.Core.Monad.CORE} normaliseHead

-- Never adapt an arbitrary action by its type. Only a direct primitive
-- application under the checked coercion wrapper can end in EXIT.
exitOperand : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> SourceCall world -> LocalEnv vars ->
              List (Term vars) -> Core (Maybe (FC, SourceCall world, Term vars))
exitOperand wrapper env [target, source, App loc (Ref _ Func prim) code] = do
  Just call <- fileCall !(toFullNames prim) | _ => pure Nothing
  let Just (FnHook HookExit) = knownCall call | _ => pure Nothing
  let ForeignDef _ _ = call.callee.definition | _ => pure Nothing
  True <- ioSignature IntType [ti64] TUnit call.callee.type | _ => pure Nothing
  True <- ioSignature IntType [] TUnit (substStaticEnv env source) | _ => pure Nothing
  Just _ <- ioResult IntType [] (substStaticEnv env target) | _ => pure Nothing
  let PMDef _ [_,_,_] body = wrapper.callee.definition | _ => pure Nothing
  walkTree body $ \leaf, tree => case tree of
    STerm _ rhs => do
      let (Ref _ Func p, [Local _ _ 1 _, Local _ _ 0 _, Local _ _ 2 _]) = unwindApp !(leafTerm leaf rhs)
        | _ => pure Nothing
      Just (Left (_ ** BelieveMe)) <- resolveCall !(get LSt) !(toFullNames p) | _ => pure Nothing
      pure (Just (loc, call, code))
    _ => pure Nothing
exitOperand _ _ _ = pure Nothing

-- A prefix view can be shorter than the allocation. Pass precisely the
-- witnessed extent after checking the empty range at that offset.
rustArgs : Loc -> List Ty -> List UOpId -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
rustArgs loc (TBuffer :: TInt W64 Signed :: ts) (buf :: n :: us) b = do
  (checked, b2) <- if establishedPrefix b buf n then Right (n, b)
                     else do
                       let (zero, b1) = emitConst (CBits W64 Signed 0) b
                       (sz, b1a) <- emitExtent loc buf b1
                       emitGuardVal GuardInRange CrashByteRangeOutsideBuffer loc n [zero, sz] b1a
  (tail, b3) <- rustArgs loc ts us b2
  Right (buf :: checked :: tail, b3)
rustArgs loc (TBuffer :: _) _ _ =
  Left (refuseAt RefForeign loc "missing Rust buffer extent" "supply a buffer followed by its Int64 length")
rustArgs loc (_ :: ts) (u :: us) b = do
  (tail, b1) <- rustArgs loc ts us b
  Right (u :: tail, b1)
rustArgs _ [] [] b = Right ([], b)
rustArgs loc _ _ _ =
  Left (refuseAt RefForeign loc "unexpected Rust operand count" "use the declared import arity")

export
lowerForeign : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> SourceCall world -> List (Term vars) -> LocalEnv vars ->
               Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerForeign cb fc call args lenv expTy b = case (call.callee.definition, call.selection) of
  (ExternDef arity, Just (Element (ImportLeaf leaf) licensed)) => do
    True <- pure (arity == S (length leaf.operands)) | False => mismatch
    st <- get LSt
    let loc = crashLoc st fc
    apply Int64Type leaf.operands leaf.result $ \us, builder => do
      (actual, next) <- rustArgs loc leaf.operands us builder
      emitImport loc call.registry {sources=call.catalog} {decl=call.origin} leaf licensed actual next
  (ForeignDef _ conventions, Just (Element (Service sym) licensed)) => do
    let abi = builtinExtSym sym
    True <- pure (elem ("idris-llvm:" ++ abi.name) conventions) | False => mismatch
    apply IntType (map fst abi.params) abi.ret
      (emitService (fcToLoc fc) {sources=call.catalog} {decl=call.origin} sym licensed)
  _ => failE (refuse RefForeign fc ("foreign function " ++ show (declarationName call.origin) ++ " is forbidden")
                "use an approved runtime service or a generated Rust import with --rust-package")
  where
    mismatch : Core (Either FrontErr (UOpId, FnBuilder))
    mismatch = failE (refuse RefForeign fc ("external signature mismatch for " ++ show (declarationName call.origin))
                        "use the generated primitive at its declared type and arity")

    -- Capture operands now. A supplied World evaluates last, even though
    -- the calling convention omits its representation.
    apply : PrimType -> List Ty -> Ty -> (List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
            Core (Either FrontErr (UOpId, FnBuilder))
    apply word types result emit = do
      True <- ioSignature word types result call.callee.type | False => mismatch
      let Saturated typed extra _ _ = supplied types args
        | PartialArgs _ => lowerPartialApp cb fc Func (declarationName call.origin) (length types) args lenv expTy b
      let invoke = lowerWithIOVect cb fc lenv typed extra expTy (emit . toList) b
      case (extra, expTy) of
        ([], TClosure cid) => bindL (requireClosHandle fc cid) $ \h =>
          if h.closBinder == RuntimeBinder TUnit Owned && h.retTy == result then invoke else mismatch
        ([_], _) => if expTy == result then invoke else mismatch
        _ => mismatch

export
directBindHead : ClosedTerm -> Maybe (Name, List ClosedTerm)
directBindHead tm = do
  let (h, xs) = unwindApp tm
  let Bind _ _ (Lam _ r _ _) (Bind _ _ (Lam _ s _ _)
        (App _ (App _ f (Local _ _ 1 _)) (Local _ _ 0 _))) = openErased h xs | _ => Nothing
  False <- pure (isErased r || isErased s) | _ => Nothing
  head <- shrink f (Drop (Drop Refl))
  let (Ref _ Func fn, preArgs) = unwindApp head | _ => Nothing
  pure (fn, preArgs)
  where
    openErased : ClosedTerm -> List ClosedTerm -> ClosedTerm
    openErased (Bind _ _ (Lam _ r _ _) sc) (a :: as) =
      if isErased r then openErased (subst a sc) as else tm
    openErased t [] = t
    openErased _ _ = tm

||| Shared `IOUnwrap` / pre-world `IOExec` peel for IO execution and static analyzers.
export
peelIOUnwrapFn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                 TokenScope vars -> Name -> List (Term vars) -> Core (Maybe (Term vars))
peelIOUnwrapFn scope fullN args = do
  Just kind <- lookupIOUnwrapFn fullN | Nothing => pure Nothing
  let n = length args
      (fits, pos, unit) = case kind of
        IOUnwrap ar p u => (ar == n, p, u)
        IOExec ar p st u => (ar == S n && st == n, p, u)
  if fits && !(condHoldsForFnArgs unit scope args) then pure (getAt pos args) else pure Nothing

lowerExecWithUnit : {0 world : CheckedWorld} -> {0 vs : Scope} -> {0 gd : GlobalDef} ->
                   {0 decl : Declaration world gd} -> {0 allArgs : List (Term vs)} ->
                   (m : CallDest) -> LowerCallbacks world -> FC -> (lenv : LocalEnv vs) ->
                   (unitTm, innerTm, actTm : Term vs) -> (extra : List (Term vs)) ->
                   (expTy : Ty) -> (b0 : FnBuilder) ->
                   LowerM {world} (FuncOut world lenv decl allArgs (TargetReturn expTy) b0 m)
lowerExecWithUnit m cb fc lenv unitTm innerTm actTm extra expTy b0 =
  bindL (lowerExprU cb fc lenv unitTm TUnit b0) $ \(_, b1) =>
    chooseFuncDest m
      (bindL (supplied cb fc lenv (lowerExecIOU cb fc lenv) innerTm actTm extra b1) $ \v => asResult fc expTy v)
      (case extra of
         [] =>
           bindL (lowerTypeTerm fc (substStaticEnv lenv innerTm)) $ \aTy =>
             if aTy == expTy
               then bindL (cb.lowerTailU fc lenv actTm (TargetIOReturn expTy) b1) $ \(Element end bodyOk) =>
                      ok (Element end (FuncTailStep bodyOk Refl))
               else bindL (supplied cb fc lenv (lowerExecIOU cb fc lenv) innerTm actTm [] b1) $ \v =>
                      map (yieldFuncOut DestTail) <$> asResult fc expTy v
         _ => bindL (supplied cb fc lenv (lowerExecIOU cb fc lenv) innerTm actTm extra b1) $ \v =>
                map (yieldFuncOut DestTail) <$> asResult fc expTy v)

lowerUnitAction : {0 world : CheckedWorld} -> {0 vs : Scope} -> (m : CallDest) -> LowerCallbacks world ->
                  FC -> (call : SourceCall world) -> (args : List (Term vs)) ->
                  (lenv : LocalEnv vs) -> (expTy : Ty) -> (b0 : FnBuilder) ->
                  LowerM {world} (Maybe (FuncOut world lenv call.origin args (TargetReturn expTy) b0 m))
lowerUnitAction m cb fc call args env expTy b = do
  Just k <- lookupIOUnwrapFn (declarationName call.origin) | Nothing => ok Nothing
  let (arity, pos, unit) = case k of IOUnwrap a i u => (a, i, u); IOExec a i _ u => (a, i, u)
  True <- condHoldsForFnArgs unit (AtCall env) args | False => ok Nothing
  let (xs, more) = splitAt arity args
  True <- pure (length xs == arity) | False => ok Nothing
  Just act <- pure (getAt pos xs) | Nothing => ok Nothing
  case k of
    IOUnwrap {} =>
      map Just <$> chooseFuncDest m
        (lowerExprU cb fc env (foldl (App fc) act more) expTy b)
        (bindL (cb.lowerTailU fc env (foldl (App fc) act more) (TargetReturn expTy) b) $ \(Element end bodyOk) =>
           ok (Element end (FuncTailStep bodyOk Refl)))
    IOExec _ _ i _ => do
      Just st <- pure (getAt i xs) | Nothing => ok Nothing
      True <- inertValue env st | False => ok Nothing
      Just past <- typePast False call.callee.type xs env | Nothing => ok Nothing
      Just inner <- extractUnitReceiptVal (restOf past) | Nothing => ok Nothing
      map Just <$> lowerExecWithUnit m cb fc env st (weakenClosed env inner) act more expTy b

export
unfoldStaticBind : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   FC -> GlobalDef -> List RtArg -> List (Term vars) -> List (Term vars) -> LocalEnv vars ->
                   Core (Maybe (Term vars))
unfoldStaticBind fc gdef rtTerms callArgs extraArgs lenv = do
  False <- isCertifiedCrossingHead gdef.fullname | True => pure Nothing
  Just unfolded <- tryUnfoldStaticApp gdef rtTerms callArgs lenv | Nothing => pure Nothing
  let ordTm = foldl (App fc) (weakenClosed lenv unfolded) extraArgs
  case (extraArgs, directBindHead unfolded) of
    ([act, k], Just (n, preArgs)) => do
      bindN <- toFullNames n
      isBind <- case classifyKnownFn bindN of
                  Just (FnControl CtrlIOBind) => pure True
                  _ => isJust <$> lookupIOBindFn bindN
      pure (Just (if isBind then foldl (App fc) (Ref fc Func bindN) (map (weakenClosed lenv) preArgs ++ [act, k]) else ordTm))
    _ => pure (Just ordTm)

lowerMonoCall : {0 world : CheckedWorld} -> {0 vars : Scope} -> (m : CallDest) -> LowerCallbacks world -> FC ->
                (call : SourceCall world) -> {0 allArgs : List (Term vars)} ->
                List (Term vars) -> List (Term vars) -> Params -> List RtArg ->
                (lenv : LocalEnv vars) -> (expTy : Ty) -> (b0 : FnBuilder) ->
                LowerM {world} (FuncOut world lenv call.origin allArgs (TargetReturn expTy) b0 m)
lowerMonoCall m cb fc call callArgs extraArgs params rtTerms lenv expTy b0 =
  let fullN = declarationName call.origin
      gdef  = call.callee in
  bindL (cb.cbEnsureFn fc call params lenv callArgs) $ \fnInfo =>
  bindL (lowerRtArgListProof cb fc rtTerms (map fst fnInfo.paramTys) b0) $ \(Element (aUids, raw) argsOk) =>
  let sArgs = mapMaybe (stepKey . snd) params.steps
      emitFallback : (d : CallDest) -> Core (Either FrontErr (FuncOut world lenv call.origin allArgs (TargetReturn expTy) b0 d))
      emitFallback d =
        let emitCallCoerce : (d' : CallDest) -> Core (Either FrontErr (FuncOut world lenv call.origin allArgs (TargetReturn expTy) b0 d'))
            emitCallCoerce d' =
              bindL (pure (checkE (emitCall (fcToLoc fc) fnInfo aUids raw))) $ \(Element (resUid, b2) callOk) => do
                ignore (cb.cbRecordPureCall resUid fullN callArgs sArgs lenv aUids fnInfo.retTy b2)
                bindL (applyClosureArgs cb fc lenv resUid fnInfo.retTy extraArgs b2) $ \(appU, appTy, b3) =>
                  bindL (coerceUnionValProof fc appU appTy expTy b3) $ \(Element (outU, bEnd) coerced) =>
                    chooseFuncDest d'
                      (map (map (\(Element r _) => r)) (noteTransport DestExpr gdef.location gdef callArgs lenv (outU, bEnd)))
                      (bindL (noteTransport DestTail gdef.location gdef callArgs lenv (YieldValue outU, bEnd)) $ \(Element out exitEq) =>
                         ok (Element out (FuncTailCallYield argsOk callOk coerced exitEq)))
        in chooseFuncDest d (emitCallCoerce DestExpr)
             (case extraArgs of
                [] => finishCall DestTail {decl = call.origin} {allArgs} fc lenv gdef callArgs fnInfo aUids (TargetReturn expTy) raw argsOk
                _  => emitCallCoerce DestTail)
  in case extraArgs of
    [] => chooseFuncDest m
      (bindL (cb.cbTryRewrite DestExpr fc fullN callArgs sArgs lenv aUids fnInfo.retTy raw) $ \case
         Just (rwUid, b2) =>
           bindL (coerceUnionVal fc rwUid fnInfo.retTy expTy b2) $ \out =>
             map (map (\(Element r _) => r)) (noteTransport DestExpr gdef.location gdef callArgs lenv out)
         Nothing => emitFallback DestExpr)
      (case tailCompat DestTail raw fnInfo.retTy expTy of
         DirectTail _ _ =>
           bindL (cb.cbTryRewrite DestTail fc fullN callArgs sArgs lenv aUids expTy raw) $ \case
             Just rwOut =>
               bindL (noteTransport DestTail gdef.location gdef callArgs lenv rwOut) $ \(Element (exit, bFin) _) =>
                 case exit of
                   YieldValue u => ok (Element (YieldValue u, bFin) (FuncTailYield Refl))
                   TailTo fi us => ok (Element (TailTo fi us, bFin) (FuncTailTailTo Refl))
                   _            => failE (ErrInternal (builderFnName bFin) Misfit)
             Nothing => emitFallback DestTail
         CoerceValue =>
           bindL (cb.cbTryRewrite DestExpr fc fullN callArgs sArgs lenv aUids fnInfo.retTy raw) $ \case
             Just (rwUid, rwB) =>
               bindL (coerceUnionVal fc rwUid fnInfo.retTy expTy rwB) $ \(outU, bEnd) =>
                 bindL (noteTransport DestTail gdef.location gdef callArgs lenv (YieldValue outU, bEnd)) $ \(Element out exitEq) =>
                   ok (Element out (FuncTailYield exitEq))
             Nothing => emitFallback DestTail)
    _ => emitFallback m

||| Post-partition ordinary PMDef lowering shared by over-app and `lowerExecMode` fallbacks.
export
lowerPartitionedPm : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> SourceCall world ->
                     List (Term vars) -> List (Term vars) ->
                     Params -> List RtArg -> LocalEnv vars -> Ty ->
                     FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerPartitionedPm cb fc call callArgs extraArgs params rtTerms lenv expTy b0 =
  lowerMonoCall DestExpr {allArgs = callArgs ++ extraArgs} cb fc call callArgs extraArgs params rtTerms lenv expTy b0

-- Open the family with neutral locals. Closing first equates unrelated
-- erased placeholders, losing the witness for the destination bound.
data FinLimit = LiveLimit UOpId | ErasedLimit | NoLimit

finLimit : {auto c : Ref Ctxt Defs} -> LocalEnv vs -> Term vs -> Core FinLimit
finLimit env ty = do
  t <- normaliseHead (closeUnderEnv parameter env ty)
  Just ix <- finIndex t | _ => pure NoLimit
  Just i <- pure (outerIndexRef ix) | _ => pure NoLimit
  Just v <- pure (valueAt i env) | _ => pure NoLimit
  pure $ case v of
    VErased => ErasedLimit
    _ => case rtValOf v of
      Just (n, TBig) => LiveLimit n
      _ => NoLimit
  where
    parameter : Nat -> LocalVal -> ClosedTerm
    parameter _ (VStatic tm) = tm
    parameter _ (VStaticCap tm []) = tm
    parameter i _ = Ref EmptyFC Bound (MN (known Kx) (cast i))

-- Single transport decision shared by ordinary (`DestExpr`) and tail (`DestTail`)
-- passage lowering. Preserves eager evaluation of `value` and `extra`, live-bound
-- checks, and unchanged nested `Fin` bounds while refusing changed bounds.
data PassagePlan : (0 s, d : Ty) -> Type where
  PassIdentity    : (0 same : s = d) -> PassagePlan s d
  PassWitnessKeep : (0 same : s = d) -> PassagePlan s d
  PassLiveFin     : (limitUid : UOpId) -> PassagePlan s d
  PassErasedFin   : (0 sameS : s = TBig) -> (0 sameD : d = TBig) -> PassagePlan s d
  PassCheck       : IndexAgreement -> CastEnd s -> CastEnd d -> NatSet -> PassagePlan s d

decidePassage : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                FC -> Passage -> List (Term vars) -> LocalEnv vars ->
                (from : Term vars) -> (src : ClosedTerm) -> (s : Ty) ->
                (to : Term vars) -> (dst : ClosedTerm) -> (d : Ty) ->
                Core (Either FrontErr (PassagePlan s d))
decidePassage fc path actuals env from src s to dst d =
  case decEqTy s d of
    Yes eq => if sameIndex Transporting from to
                then ok (PassIdentity eq)
                else checkWith
    No _ => checkWith
  where
    checkWith : Core (Either FrontErr (PassagePlan s d))
    checkWith = do
      limit <- if finStorage s && finStorage d then finLimit env to else pure NoLimit
      case limit of
        LiveLimit n => ok (PassLiveFin n)
        _ => do
          ev <- transportEvidence (CrossingAt path actuals env from to)
          bindL (casting fc ByWitness ev src s dst d) $ \case
            KeepValue SameType eq => ok (PassIdentity eq)
            KeepValue ByWitness eq => ok (PassWitnessKeep eq)
            CheckValue why left right unchanged => case (limit, why, decEqTy s TBig, decEqTy d TBig, right.bounds) of
              (ErasedLimit, CompatibleIndices, Yes sBig, Yes dBig, UnknownFin) =>
                if isFinRange left.bounds
                  then ok (PassErasedFin sBig dBig)
                  else ok (PassCheck why left right unchanged)
              _ => ok (PassCheck why left right unchanged)

missingPassage : FC -> Name -> Core (Either FrontErr a)
missingPassage fc n = failE (refuse RefType fc ("cannot establish the value transported by " ++ show n)
  "use one runtime payload and a direct projection through erased evidence")

-- Unified ordinary/tail passage lowering: single `crossing`, single `decidePassage`,
-- single `noteTransport`.
lowerPassage : {0 world : CheckedWorld} -> {0 vars : Scope} -> (m : CallDest) -> LowerCallbacks world -> FC ->
               (call : SourceCall world) -> {0 allArgs : List (Term vars)} -> Passage ->
               List (Term vars) -> List (Term vars) -> (lenv : LocalEnv vars) -> (target : Ty) -> (b0 : FnBuilder) ->
               LowerM {world} (FuncOut world lenv call.origin allArgs (TargetReturn target) b0 m)
lowerPassage m cb fc call path args extra env target b = do
  Just (from, value, to) <- pure (crossing path args) | Nothing => missingPassage fc (declarationName call.origin)
  let src = substStaticEnv env from
      dst = substStaticEnv env to
  bindL (lowerTypeTerm fc src) $ \s =>
    bindL (lowerTypeTerm fc dst) $ \d =>
      bindL (decidePassage fc path args env from src s to dst d) $ \plan => do
        let finishVal : Bool -> UOpId -> FnBuilder -> Core (Either FrontErr (FuncOut world env call.origin allArgs (TargetReturn target) b m))
            finishVal doNote u next =
              bindL (applyAndCoerce cb fc env u d extra target next) $ \out =>
                if not doNote then ok (yieldFuncOut m out)
                else chooseFuncDest m
                  (map (map (\(Element r _) => r)) (noteTransport DestExpr fc call.callee args env out))
                  (bindL (noteTransport DestTail fc call.callee args env (YieldValue (fst out), snd out)) $ \(Element res exitEq) =>
                     ok (Element res (FuncTailYield exitEq)))
            direct : Bool -> Core (Either FrontErr (FuncOut world env call.origin allArgs (TargetReturn target) b m))
            direct doNote =
              if isNil extra && s == target
                then chooseFuncDest m
                  (bindL (lowerExprU cb fc env value target b) $ \out =>
                     if doNote then map (map (\(Element r _) => r)) (noteTransport DestExpr fc call.callee args env out) else ok out)
                  (bindL (cb.lowerTailU fc env value (TargetReturn target) b) $ \(Element end bodyOk) =>
                     if doNote
                       then bindL (noteTransport DestTail fc call.callee args env end) $ \(Element res exitEq) =>
                              ok (Element res (FuncTailStep bodyOk exitEq))
                       else ok (Element end (FuncTailStep bodyOk Refl)))
                else bindL (lowerExprU cb fc env value s b) $ \(u, next) => finishVal doNote u next
        case plan of
          PassIdentity _ => direct False
          PassWitnessKeep _ => direct True
          PassLiveFin n =>
            bindL (lowerExprU cb fc env value s b) $ \(v, b1) =>
            bindL (coerceUnionVal fc v s TBig b1) $ \(x, b2) =>
            bindL (requireLiveFin fc d n x b2) $ \(u, next) => finishVal True u next
          PassErasedFin _ _ =>
            bindL (lowerExprU cb fc env value s b) $ \(v, b1) =>
            bindL (emitFinCoerce fc Nothing v TBig TBig b1) $ \case
              Just (u, next) => finishVal True u (remember (Coordinate (fcToLoc fc) Nothing) u next)
              Nothing => layoutMismatch fc s d
          PassCheck why left right unchanged =>
            bindL (lowerExprU cb fc env value s b) $ \(v, b1) =>
            bindL (checkTransport fc ByWitness unchanged why v s d left right b1) $ \(u, next) => finishVal True u next

||| Unified resolved function-application lowerer for both value (`DestExpr`)
||| and tail (`DestTail`) positions.
export
lowerResolvedFuncApp : {0 world : CheckedWorld} -> {0 vars : Scope} -> (m : CallDest) -> LowerCallbacks world ->
                       FC -> FC -> (call : SourceCall world) -> (args : List (Term vars)) ->
                       (lenv : LocalEnv vars) -> (expTy : Ty) -> (b0 : FnBuilder) ->
                       LowerM {world} (FuncOut world lenv call.origin args (TargetReturn expTy) b0 m)
lowerResolvedFuncApp m cb callFc refFc call args lenv expTy b0 = do
  st <- get LSt
  let userLoc = pickCallFc st callFc refFc
      fullN   = declarationName call.origin
      known   = knownCall call
  case known of
    Just FnCoercion =>
      if isUserSite st.userMods st.activeFn.inUserCode rawFc || st.activeFn.inDecEqCore
        then failE (refuse RefEscapeHatch rawFc ("escape hatch " ++ show fullN ++ " is forbidden in the strict subset")
                      "remove unchecked casts and linearity overrides")
        else case (expTy, !(exitOperand call lenv args)) of
          (TClosure _, Just (loc, exitCall, code)) =>
            map (yieldFuncOut m) <$> lowerHook cb loc exitCall [code] lenv expTy b0
          _ => dispatchRegular True rawFc args
    Just FnAssertion =>
      if isUserSite st.userMods st.activeFn.inUserCode rawFc
        then failE (refuse RefEscapeHatch rawFc (show fullN ++ " is forbidden in user code")
                      ("prove termination structurally instead of using " ++ show fullN))
        else dispatchRegular True rawFc args
    Just FnUnsafePerformIO =>
      if isUserSite st.userMods st.activeFn.inUserCode rawFc
        then failE (refuse RefLibrary rawFc "PrimIO.unsafePerformIO is forbidden in the strict subset"
                      "keep IO actions inside IO instead of escaping with unsafePerformIO")
        else case args of
          tyTm :: act :: extra => bindL (supplied cb rawFc lenv (lowerExecIOU cb rawFc lenv) tyTm act extra b0) $ \v => map (yieldFuncOut m) <$> asResult rawFc expTy v
          _ => map (yieldFuncOut m) <$> lowerPartialApp cb rawFc Func fullN 2 args lenv expTy b0
    Just (FnControl CtrlFromPrim) => case args of
      [_, fnTm] => chooseFuncDest m
        (lowerExprU cb rawFc lenv fnTm expTy b0)
        (bindL (cb.lowerTailU rawFc lenv fnTm (TargetReturn expTy) b0) $ \(Element end bodyOk) =>
           ok (Element end (FuncTailStep bodyOk Refl)))
      _ => dispatchRegular True userLoc args
    Just (FnControl CtrlToPrim) => case args of
      tyTm :: act :: worldTm :: extra =>
        if !(inertValue lenv worldTm)
          then lowerExecWithUnit m cb rawFc lenv worldTm tyTm act extra expTy b0
          else dispatchRegular True userLoc (tyTm :: act :: worldTm :: extra)
      _ => dispatchRegular True userLoc args
    Just (FnControl CtrlIOBind) => case (args, expTy) of
      ([_, _, _, _], TClosure cid) =>
        bindL (cb.cbLowerInlineIO userLoc lenv call args cid b0) $ \case
          Just res => ok (yieldFuncOut m res)
          Nothing  => dispatchRegular False userLoc args
      _ => dispatchRegular True userLoc args
    Just (FnHook _) => map (yieldFuncOut m) <$> lowerHook cb userLoc call args lenv expTy b0
    Just (FnDecEq dk) =>
      bindL (tryLowerNatDecEq cb userLoc dk fullN args lenv expTy b0) $ \case
        Just r  => ok (yieldFuncOut m r)
        Nothing => dispatchRegular True userLoc args
    _ => dispatchRegular True userLoc args
  where
    rawFc : FC
    rawFc = if refFc == EmptyFC then callFc else refFc

    0 crossedStep : {0 sel : Term vars} -> {0 b1 : FnBuilder} -> {0 out : RegionEnd} ->
                    {0 curArgs : List (Term vars)} ->
                    CrossedOut DestTail (\e => TailEnd world lenv sel (TargetReturn expTy) b1 e) out ->
                    FuncTailEnd world lenv call.origin curArgs (TargetReturn expTy) b0 out
    crossedStep (MkCrossedOut innerOk kept) = FuncTailStep innerOk kept

    dispatchRegular : Bool -> FC -> (curArgs : List (Term vars)) -> Core (Either FrontErr (FuncOut world lenv call.origin curArgs (TargetReturn expTy) b0 m))
    dispatchRegular tryInlineIO fc curArgs = do
      site <- get LSt
      let fullN = declarationName call.origin
      case call.callee.definition of
        ForeignDef _ _ => map (yieldFuncOut m) <$> lowerForeign cb fc call curArgs lenv expTy b0
        ExternDef _    => map (yieldFuncOut m) <$> lowerForeign cb fc call curArgs lenv expTy b0
        PMDef _ pmArgs _ =>
          let ar = length pmArgs
              lowerSat : List (Term vars) -> List (Term vars) -> Core (Either FrontErr (FuncOut world lenv call.origin curArgs (TargetReturn expTy) b0 m))
              lowerSat actuals extra = do
                carrier <- if ar == 2 || ar == 3
                             then map (\(f, d, _) => (f, d)) . carrierShapeOf ar <$> (unfoldPiSpine Env.empty call.callee.type >>= toFullNames)
                             else pure Nothing
                transfer <- passage fullN call.callee
                Right Nothing <- tryCarrierIdentityCall carrier call.callee call.origin actuals
                  | Left rej => failE (refuseSequenceRep fc rej)
                  | Right (Just law) => case extra of
                      [] => chooseFuncDest m
                        (map (map (\(Element out _) => out)) $
                           lowerCrossing DestExpr {p = \_, _ => ()} actuals law site.activeFn.owner refFc lenv expTy b0
                             (\b1 => map (map (\r => Element r ())) (lowerExprU cb fc lenv (selected law) expTy b1)))
                        (bindL (lowerCrossing DestTail {p = \b1, e => TailEnd world lenv (selected law) (TargetReturn expTy) b1 e} actuals law site.activeFn.owner refFc lenv expTy b0
                                 (\b1 => cb.lowerTailU fc lenv (selected law) (TargetReturn expTy) b1)) $
                           \(Element out crossed) =>
                             ok (Element out (crossedStep crossed)))
                      _ => failE (refuseSequenceRep fc (RejPartialFamily fullN (length curArgs)))
                Nothing <- pure transfer
                  | Just path =>
                      let decl = call.callee.location
                          blame = if isUserFC site.userMods decl then decl else fc
                      in lowerPassage m cb blame call path actuals extra lenv expTy b0
                let ordinary : Core (Either FrontErr (FuncOut world lenv call.origin curArgs (TargetReturn expTy) b0 m))
                    ordinary =
                      bindL (partitionCallArgs {target=toMaybe (isNil extra) call.callee} fc ar call.callee actuals lenv) $ \(ps, rt) =>
                      let callOut : Core (Either FrontErr (FuncOut world lenv call.origin curArgs (TargetReturn expTy) b0 m))
                          callOut = lowerMonoCall m cb fc call actuals extra ps rt lenv expTy b0 in
                      if isNil extra then callOut else case !(unfoldStaticBind fc call.callee rt actuals extra lenv) of
                        Just next => withInlineCallSite fc call.callee $ chooseFuncDest m
                          (lowerExprU cb fc lenv next expTy b0)
                          (bindL (cb.lowerTailU fc lenv next (TargetReturn expTy) b0) $ \(Element end bodyOk) =>
                             ok (Element end (FuncTailStep bodyOk Refl)))
                        Nothing => callOut
                bindL (lowerUnitAction m cb fc call curArgs lenv expTy b0) $ \case
                  Just out => ok out
                  Nothing => case (extra, expTy) of
                    ([], TClosure cid) =>
                      bindL (if tryInlineIO then cb.cbLowerInlineIO fc lenv call actuals cid b0 else ok Nothing) $ \case
                        Just res => ok (yieldFuncOut m res)
                        Nothing => case !(formedClosure expTy lenv (foldl (App fc) (Ref fc Func fullN) actuals)) of
                          Just value => map (yieldFuncOut m) <$> lowerExprU cb fc LNil value expTy b0
                          Nothing => ordinary
                    _ => ordinary
          in case classifyArity ar curArgs of
               UnderApp _ => map (yieldFuncOut m) <$> lowerPartialApp cb fc Func fullN ar curArgs lenv expTy b0
               ExactApp _ => lowerSat curArgs []
               OverApp actuals firstExtra moreExtra _ _ => lowerSat actuals (firstExtra :: moreExtra)
        _ => failE (refuse RefUnsupported fc ("cannot invoke definition " ++ show fullN)
                      "ensure callee is a defined function or constructor")

public export
lowerFuncApp : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> FC -> Name -> List (Term vars) -> LocalEnv vars -> Ty ->
               FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerFuncApp cb callFc refFc fnName args lenv expTy b0 = do
  st <- get LSt; fullN <- toFullNames fnName
  let fc = pickCallFc st callFc refFc
  Just binding <- resolveCall st fullN
    | Nothing => failE (refuse RefUnsupported fc ("undefined symbol " ++ show fullN) "ensure symbol is defined and imported")
  case binding of
    Left (_ ** op) => lowerPrimApp DestExpr cb fc fullN op args lenv expTy b0
    Right call     => lowerResolvedFuncApp DestExpr cb callFc refFc call args lenv expTy b0
