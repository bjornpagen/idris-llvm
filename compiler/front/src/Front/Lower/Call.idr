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
import Front.Lower.Hooks.Buffer
import Front.Lower.Hooks.Strings
import Front.Lower.Hooks.Util
import Front.Lower.Refine
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Lower.Unify
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import Front.Representation.Sequence
import Idris.Snapshot
import Libraries.Data.IntMap
import Libraries.Data.NatSet
import Libraries.Data.StringMap
import Libraries.Utils.Path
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
peelClosTerms fc ty = (Erased fc Placeholder, case unwindApp ty of
  (Ref _ (TyCon _) tn, [inner]) => if classifyTyConName tn == Just STIO then inner else Erased fc Placeholder
  _ => Erased fc Placeholder)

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
data RangeNeed = InLayout | CheckFin Integer | Inspect | UnknownRange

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
    Just n <- closedNatBound index | Nothing => pure UnknownRange
    pure (if maybe True (n <) (tyFinBound ty) then CheckFin n else InLayout)

-- A total proof is not a range certificate. A move across an erased
-- premise always owes the destination its invariants.
data Basis = ByWitness | SameType

byWitness : Basis -> Bool
byWitness ByWitness = True
byWitness SameType = False

-- A closed contradiction refutes even a proof accepted as total. Conversely
-- compatible indices need not have the same physical representation.
data IndexAgreement = CompatibleIndices | ConflictingIndices
data CastPlan : (0 src, dst : Ty) -> Type where
  KeepValue : (0 same : src = dst) -> CastPlan src dst
  CheckValue : IndexAgreement -> CastEnd src -> CastEnd dst -> CastPlan src dst

-- A passage compares its two indices in one scope. Closing them for
-- layout first would erase the identity of every captured parameter.
data IndexScope : Basis -> Type where
  StoredFields : IndexScope basis
  CrossingAt : LocalEnv vs -> Term vs -> Term vs -> IndexScope ByWitness

commonFamily : {auto c : Ref Ctxt Defs} -> IndexScope basis -> Core (Maybe ClosedTerm)
commonFamily (CrossingAt env (App _ f _) (App _ g _)) =
  -- Evaluation of an unknown applied function can erase its argument.
  -- Role analysis must still see the binder at that application.
  if sameIndex Transporting f g then Just <$> toFullNames (substStaticEnv env f) else pure Nothing
commonFamily _ = pure Nothing

casting : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
          FC -> (basis : Basis) -> IndexScope basis -> ClosedTerm -> (s : Ty) -> ClosedTerm -> (d : Ty) -> Core (Either FrontErr (CastPlan s d))
casting fc basis scope srcTm srcTy dstTm dstTy = do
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
  Nothing <- pure direct | Just eq => ok (KeepValue eq)
  Right s <- demands fc src srcTy | Left err => failE err
  Right d <- demands fc dst dstTy | Left err => failE err
  case (same, compatible, s.bounds, d.bounds) of
    (Yes eq, False, Inspect, InLayout) =>
      ok (if byWitness basis && srcTy == TBig && integerToNat d.payload s.payload
            then KeepValue eq else CheckValue ConflictingIndices s d)
    (Yes eq, True, InLayout, InLayout) => ok (KeepValue eq)
    (Yes eq, True, Inspect, Inspect) => do
      sameRoles <- transportInvariant !(commonFamily scope) s.payload d.payload
      ok (if sameRoles then KeepValue eq else CheckValue CompatibleIndices s d)
    _ => ok (CheckValue (if compatible then CompatibleIndices else ConflictingIndices) s d)

layoutMismatch : FC -> Ty -> Ty -> Core (Either FrontErr a)
layoutMismatch fc actTy expTy = failE (refuse RefType fc
  ("type mismatch: value has type " ++ show actTy ++ ", expected " ++ show expTy)
  "ensure expressions have consistent concrete types across calls and branches")

liveArm : (b : Bool) -> Either (b = True) (b = False)
liveArm False = Right Refl
liveArm True  = Left Refl

matchTransportDst : CtorInfo -> CtorInfo -> Bool
matchTransportDst sCtor dc =
  dc.ctorName == sCtor.ctorName && not dc.isImpossible && length dc.fieldTys == length sCtor.fieldTys

mutual
  coerceFields : (loc : Loc) -> FC -> Basis -> (srcP : UOpId) -> (sCtor : CtorInfo) -> (i : Nat) ->
                 (pairs : List ((ClosedTerm, Ty), (ClosedTerm, Ty))) -> (b0 : FnBuilder) ->
                 LowerM (res : (List UOpId, FnBuilder) **
                   TransportFields loc b0 (Builtin.snd res) sCtor srcP i (map (Builtin.snd . Builtin.snd) pairs) (Builtin.fst res))
  coerceFields _ _ _ _ _ _ [] b = ok (([], b) ** TFieldsNil)
  coerceFields loc fc basis srcP sCtor i (((sTm, sTy), (dTm, dTy)) :: rest) b0 =
    case checkE (emitField loc sCtor i srcP b0) of
      Left err => failE err
      Right (Element (fU, b1) fldEq) =>
        bindL (coerceTransport fc basis fU sTm sTy dTm dTy b1) $ \(fU', b2) =>
          case (checkTyEq b2 fU' dTy, checkSameFn b2 b1) of
            (Just tyEq, Just fnEq) =>
              bindL (coerceFields loc fc basis srcP sCtor (S i) rest b2) $ \((fs, b3) ** restPrf) =>
                ok ((fU' :: fs, b3) ** TFieldsCons fldEq tyEq fnEq restPrf)
            _ => failE (refuse RefType fc "transported field failed type or function identity check"
                          "report this internal sum transport mismatch")

  -- Construct a single constructor's transport body and its sealed `SumTransportArm` certificate in one pass.
  buildCtorArm : (loc : Loc) -> FC -> Basis -> (srcSid, dstSid : Nat) -> (srcP : UOpId) ->
                 ClosedTerm -> (sCtor : CtorInfo) -> ClosedTerm -> (dstInfo : SumInfo) -> (b0 : FnBuilder) ->
                 LowerM (bFin : FnBuilder ** rgnId : RegionId **
                   SumTransportArm loc srcSid dstSid dstInfo.ctors srcP sCtor b0 bFin (cast sCtor.ctorId, rgnId))
  buildCtorArm loc fc basis srcSid dstSid srcP srcTyTm sCtor dstTyTm dstInfo b0 =
    let closeDead : Either (sCtor.isImpossible = True) (noLiveTransportDst sCtor dstInfo.ctors = True) ->
                    LowerM (bFin : FnBuilder ** rgnId : RegionId **
                      SumTransportArm loc srcSid dstSid dstInfo.ctors srcP sCtor b0 bFin (cast sCtor.ctorId, rgnId))
        closeDead deadOk = case checkE (finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm b0)) of
          Left err => failE (ErrInternal (builderFnName b0) (Misbuilt (show err)))
          Right (Element (rgnId, b2) closed) =>
            case decEq sCtor.ctorSum srcSid of
              Yes inSrc => ok (b2 ** rgnId ** TransportDead inSrc Refl deadOk closed)
              No _ => failE (refuse RefType fc "source constructor sum mismatch during transport"
                               "report this internal sum transport mismatch")
    in case liveArm sCtor.isImpossible of
      Left imp => closeDead (Left imp)
      Right liveSrc => case findElem (matchTransportDst sCtor) dstInfo.ctors of
        Nothing => case checkTrue (noLiveTransportDst sCtor dstInfo.ctors) of
          Just noDst => closeDead (Right noDst)
          Nothing    => failE (ErrInternal (show sCtor.ctorName) Misfit)
        Just (MkDPair dCtor (inDst, _)) => do
          Right src <- transportFields fc srcTyTm sCtor | Left err => failE err
          Right dst <- transportFields fc dstTyTm dCtor | Left err => failE err
          let pairs = zip src dst
          bindL (coerceFields loc fc basis srcP sCtor 0 pairs (enterArm b0)) $ \(MkDPair (fUids, b1) flds) =>
            case checkE (emitCon loc dCtor fUids b1) of
              Left err => failE err
              Right (Element (u, b2) built) =>
                case checkE (finishSubRegion (YieldValue u, b2)) of
                  Left err => failE (ErrInternal (builderFnName b2) (Misbuilt (show err)))
                  Right (Element (rgnId, b3) closed) => do
                    let bad = failE (refuse RefType fc "destination constructor mismatched during sum transport"
                                      "report this internal sum transport mismatch")
                    Yes inSrc <- pure (decEq sCtor.ctorSum srcSid) | No _ => bad
                    Yes dstSum <- pure (decEq dCtor.ctorSum dstSid) | No _ => bad
                    Right liveDst <- pure (liveArm dCtor.isImpossible) | Left _ => bad
                    Just sameName <- pure (checkTrue (dCtor.ctorName == sCtor.ctorName)) | Nothing => bad
                    Yes sameArity <- pure (decEq (length dCtor.fieldTys) (length sCtor.fieldTys)) | No _ => bad
                    Yes fTysEq <- pure (decEqTyList (map (Builtin.snd . Builtin.snd) pairs) dCtor.fieldTys) | No _ => bad
                    ok (b3 ** rgnId ** TransportCon inSrc liveSrc inDst dstSum liveDst sameName sameArity Refl (rewrite sym fTysEq in flds) built closed)

  buildSumArms : (loc : Loc) -> FC -> Basis -> (srcSid, dstSid : Nat) -> (srcP : UOpId) ->
                 ClosedTerm -> (cs : List CtorInfo) -> ClosedTerm -> (dstInfo : SumInfo) -> (b0 : FnBuilder) ->
                 LowerM (res : (List (Integer, RegionId), FnBuilder) **
                   ArmSpine (SumTransportArm loc srcSid dstSid dstInfo.ctors srcP) cs b0 (Builtin.snd res) (Builtin.fst res))
  buildSumArms _ _ _ _ _ _ _ [] _ _ b = ok (([], b) ** ArmsNil)
  buildSumArms loc fc basis srcSid dstSid srcP srcTyTm (sc :: rest) dstTyTm dstInfo b0 =
    bindL (buildCtorArm loc fc basis srcSid dstSid srcP srcTyTm sc dstTyTm dstInfo b0) $ \(b1 ** armR ** hdPrf) =>
    bindL (buildSumArms loc fc basis srcSid dstSid srcP srcTyTm rest dstTyTm dstInfo b1) $ \((more, b2) ** tlPrf) =>
      ok (((cast sc.ctorId, armR) :: more, b2) ** ArmsCons hdPrf tlPrf)

  ensureSumTransportFn : FC -> Basis -> CastEnd src -> SumInfo -> CastEnd dst -> SumInfo -> LowerM {world} FnInfo
  ensureSumTransportFn fc basis (AtBounds srcTyTm _) srcInfo (AtBounds dstTyTm _) dstInfo = do
    Right src <- shapeId fc (TSum srcInfo.sumId) srcTyTm | Left err => failE err
    Right dst <- shapeId fc (TSum dstInfo.sumId) dstTyTm | Left err => failE err
    st <- get LSt
    let loc = fcToLoc fc
        building = "__idr_transport_sum[" ++ show srcInfo.sumId ++ "," ++ show dstInfo.sumId
              ++ "," ++ show (byWitness basis) ++ "@" ++ show loc ++ "]"
        key = building ++ show (src, dst)
    -- An unseen recursive obligation does not prove the premise false.
    False <- pure (isJust (StringMap.lookup building st.fnMap) && isNothing (StringMap.lookup key st.fnMap))
      | True => failE (refuse RefType fc "recursive transport changes its index obligations"
                         "transport the elements before building the recursive value")
    case StringMap.lookup key st.fnMap of
      Just (SpecResolved info) => ok info
      Just (SpecPending info)  => ok info
      Just (SpecRejected err)  => failE err
      Nothing => do
        info <- newFn "idr___transport_sum" [(TSum srcInfo.sumId, Owned)] (TSum dstInfo.sumId)
        initTransport info building key (initFnBuilder info) Refl
    where
      initTransport : (fnI : FnInfo) -> String -> String -> (init : (List UOpId, FnBuilder)) ->
                      (0 initEq : initFnBuilder fnI = init) -> Core (Either FrontErr FnInfo)
      initTransport fnI building key ([srcP], b0) initEq = do
        let loc = fcToLoc fc
        update LSt { fnMap $= StringMap.insert building (SpecPending fnI)
                            . StringMap.insert key (SpecPending fnI) }
        let reject : FrontErr -> Core (Either FrontErr FnInfo)
            reject err = do
              update LSt { fnMap $= StringMap.delete building . StringMap.insert key (SpecRejected err) }
              failE err
        case srcInfo.ctors of
          [ct] => case findElem (matchTransportDst ct) dstInfo.ctors of
            Nothing => reject (ErrInternal (show ct.ctorName) Misfit)
            Just (MkDPair dCtor (inDst, _)) => do
              Right sFs <- transportFields fc srcTyTm ct | Left err => reject err
              Right dFs <- transportFields fc dstTyTm dCtor | Left err => reject err
              let pairs = zip sFs dFs
              bindL (coerceFields loc fc basis srcP ct 0 pairs b0) $ \(MkDPair (fUids, b1) flds) =>
                case checkE (emitCon loc dCtor fUids b1) of
                  Left err => reject err
                  Right (Element (u, b2) built) =>
                    case finishRootProofE (YieldValue u, b2) of
                      Left err => reject err
                      Right (Element body sealed) =>
                        let bad = reject (ErrInternal fnI.mangledName Misfit) in
                        case decEq ct.ctorSum srcInfo.sumId of
                          No _ => bad
                          Yes inSrc => case decEq dCtor.ctorSum dstInfo.sumId of
                            No _ => bad
                            Yes dstSum => case decEqParams (bodyInfo body).paramTys [(TSum srcInfo.sumId, Owned)] of
                              No _ => bad
                              Yes paramOk => case decEqTy (bodyInfo body).retTy (TSum dstInfo.sumId) of
                                No _ => bad
                                Yes retOk => case decEqTyList (map (Builtin.snd . Builtin.snd) pairs) dCtor.fieldTys of
                                  No _ => bad
                                  Yes fTysEq => case decEqFnInfo (bodyInfo body) fnI of
                                    No _ => bad
                                    Yes infoEq => do
                                      let 0 acc = Builtin.snd (sealSumSole srcInfo.sumId dstInfo.sumId inSrc inDst dstSum paramOk retOk (rewrite infoEq in initEq) (rewrite sym fTysEq in flds) built sealed)
                                      st' <- get LSt
                                      st'.installSupport body acc
                                      update LSt { fnMap $= StringMap.delete building . StringMap.insert key (SpecResolved fnI) }
                                      ok fnI
          cs => case checkE (emitTag loc srcP b0) of
            Left err => reject err
            Right (Element (tagU, b1) tagged) =>
              bindL (buildSumArms loc fc basis srcInfo.sumId dstInfo.sumId srcP srcTyTm cs dstTyTm dstInfo b1) $ \(MkDPair (arms, b2) armsOk) =>
                case checkE (finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm b2)) of
                  Left err => reject (ErrInternal (builderFnName b2) (Misbuilt (show err)))
                  Right (Element (defR, b3) defOk) =>
                    case finishRootProofE (BranchOn tagU arms defR, b3) of
                      Left err => reject err
                      Right (Element body sealed) =>
                        case (decEqFnInfo (bodyInfo body) fnI,
                              decEqParams (bodyInfo body).paramTys [(TSum srcInfo.sumId, Owned)],
                              decEqTy (bodyInfo body).retTy (TSum dstInfo.sumId)) of
                          (Yes infoEq, Yes paramOk, Yes retOk) => do
                            let 0 acc = Builtin.snd (sealSumTransport srcInfo.sumId dstInfo.sumId paramOk retOk (rewrite infoEq in initEq) tagged armsOk defOk sealed)
                            st' <- get LSt
                            st'.installSupport body acc
                            update LSt { fnMap $= StringMap.delete building . StringMap.insert key (SpecResolved fnI) }
                            ok fnI
                          _ => reject (ErrInternal fnI.mangledName Misfit)
      initTransport fnI _ _ _ _ = failE (ErrInternal fnI.mangledName Misfit)

  ||| The one walk that brings a value to the layout of another type (`Fin 6 -> Fin 1`,
  ||| `(Nat -> Fin 6) -> (Nat -> Fin 1)`, `Maybe (Fin 6) -> Maybe (Fin 1)`). Every number
  ||| on the way meets the bound of its new layout or ends the run. Two sums are one type
  ||| only if they were laid out for it: types known to differ are refused.
  coerceTransport : FC -> Basis -> UOpId -> ClosedTerm -> Ty -> ClosedTerm -> Ty ->
                    FnBuilder -> LowerM (UOpId, FnBuilder)
  coerceTransport fc basis uid srcGiven srcTy dstGiven dstTy b0 = do
    srcTyTm <- stated srcGiven srcTy; dstTyTm <- stated dstGiven dstTy
    bindL (casting fc basis StoredFields srcTyTm srcTy dstTyTm dstTy) $ \case
      KeepValue _ => ok (uid, b0)
      CheckValue why src dst => case (basis, why) of
        (SameType, CompatibleIndices) => crossFamily fc uid srcTy dstTy src dst b0
        _ => checkTransport fc basis why uid srcTy dstTy src dst b0
    where
      stated : ClosedTerm -> Ty -> Core ClosedTerm
      stated tm (TSum sid) = if byWitness basis then pure tm else
        (\st => case lookupSumInfoReg sid st.sumReg of
          Just si => case si.origin of
            Nominal args => foldl (App fc) (Ref fc (TyCon (length args)) si.tyName) args
            _ => tm
          _ => tm) <$> get LSt
      stated tm _ = pure tm

  checkTransport : FC -> Basis -> IndexAgreement -> UOpId -> (src, dst : Ty) -> CastEnd src -> CastEnd dst ->
                   FnBuilder -> LowerM (UOpId, FnBuilder)
  checkTransport fc basis why uid srcTy dstTy src dst b0 = do
    when (traceLower !(get LSt)) $ coreLift (ignore $ fPutStrLn stderr
      ("[transport] " ++ show src.payload ++ " (" ++ show srcTy ++ ") -> " ++ show dst.payload ++ " (" ++ show dstTy ++ ") at " ++ show fc))
    let loc = fcToLoc fc
        mDstBnd = case dst.bounds of CheckFin n => Just n; _ => Nothing
        missing = case dst.bounds of UnknownRange => byWitness basis; _ => False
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
               (isJust (isFinDomain src.payload) && isJust (isFinDomain dst.payload))
    if not inspectable then failOrCrash
      else if missing
        then failE (refuse RefType fc "cannot establish the destination Fin bound for this transport"
                      "keep the bound live and transport the element before storing it")
      else bindL (emitFinCoerce fc mDstBnd uid srcTy dstTy b0) $ \case
        Just (res ** _) => ok res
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
                (Nominal _, Nominal _) => bindL (ensureSumTransportFn fc basis src srcInfo dst dstInfo) $ \info => pure (emitCall loc info [uid] b0)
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
      | Nothing => checkTransport fc SameType CompatibleIndices uid s d src dst b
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

public export
coerceUnionVal : FC -> UOpId -> Ty -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
coerceUnionVal fc uid s d b =
  if s == d then ok (uid, b)
    else coerceTransport fc SameType uid (Erased fc Placeholder) s (Erased fc Placeholder) d b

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
  else let closedTy = substStaticEnv lenv ty in
       bindL (bindStaticArg cb fc lenv rig closedTy val b0) $ \case
         Just result => ok result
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
  -- `bindLocalArg` keeps an erased value static.
  if !(if isErased rig || isLinear rig || NatSet.elem 0 (liveFreeIndicesSet 0 sc) then pure False else inertValue lenv val)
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
            let s = MkPolyApplySite info sid fc arg 0 False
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
    Just DCMkIORes => case args of
      [_, value, world] => lowerWithIOVect cb fc lenv [(value, expTy)] [world] expTy
                             (\xs, done => Right (head xs, done)) b0
      _ => partialCtor
    Just DCMkIO    => case args of [_, fnTm] => lowerExprU cb fc lenv fnTm expTy b0; _ => partialCtor
    _ => case !(lookupReceiptCon fullN) of
      Just rspec =>
        if length args == rspec.dconArity
          then if !(condHoldsForDConArgs rspec.tokenCond (AtCall lenv) args)
                 then case (getAt rspec.valIdx args, getAt rspec.tokIdx args) of
                        (Just valTm, Just tokTm) =>
                          if rspec.valIdx < rspec.tokIdx
                            then lowerWithIOVect cb fc lenv [(valTm, expTy)] [tokTm] expTy
                                   (\xs, done => Right (head xs, done)) b0
                            else bindL (lowerExprU cb fc lenv tokTm TUnit b0) $ \(_, b1) =>
                                   lowerExprU cb fc lenv valTm expTy b1
                        _ => partialCtor
                 else lowerSumCtor Nothing
          else partialCtor
      Nothing => case !(unwrapIOCon fullN args) of
        Just (fnTm, cond) => if !(condHoldsForDConArgs cond (AtCall lenv) args) then lowerExprU cb fc lenv fnTm expTy b0 else lowerSumCtor Nothing
        Nothing => case !(lookupSequenceCtor fullN) of
          Left rej => failE (refuseSequenceRep fc rej)
          Right projection => lowerSumCtor projection
  where
    emitDirectSumCtor : SumInfo -> Maybe (CtorProjection fullN) -> Core (Either FrontErr (UOpId, FnBuilder))
    emitDirectSumCtor sinfo projection = do
      let unavailable = refuse RefUnsupported fc ("constructor " ++ show fullN ++ " unavailable in sum#" ++ show sinfo.sumId)
                          "check constructor declaration and type arguments"
      Just (ci, _, mask) <- pure (placeCtor sinfo fullN projection) | Nothing => failE unavailable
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

-- Removing the token from the representation still schedules the
-- expression that produces it, including when the payload is unused.
total
0 receiptOrder : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                 {auto ls : Ref LSt (LowerState world)} ->
                 (cb : LowerCallbacks world) -> (fc : FC) -> (name : Name) ->
                 (0 isReceipt : classifyDataCon name = Just DCMkIORes) -> (tag : Int) -> (arity : Nat) ->
                 (a, value, world : Term vs) -> (env : LocalEnv vs) -> (ty : Ty) -> (b : FnBuilder) ->
                 lowerNamedCon cb fc name (Just DCMkIORes) isReceipt tag arity [a, value, world] env ty b =
                 lowerWithIOVect cb fc env [(value,ty)] [world] ty (\xs, done => Right (head xs, done)) b
receiptOrder _ _ _ _ _ _ _ _ _ _ _ _ = Refl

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

-- Only the primitive can end a refutation. Its strict operand has
-- already been evaluated at its own type. No unit result is required.
castResult : (m : CallDest) -> FC -> Ty -> (UOpId, Ty, FnBuilder) -> LowerM (CallOut m)
castResult DestTail fc t@(TSum sid) value@(_, _, paid) =
  bindL (lookupSumInfo sid) $ \case
    Just si => case (si.ctors, si.origin) of
      ([], Nominal _) => ok (CrashAt CrashPremiseFalse (fcToLoc fc), paid)
      _ => map (liftCallOut DestTail) <$> asResult fc t value
    _ => map (liftCallOut DestTail) <$> asResult fc t value
castResult m fc t value = map (liftCallOut m) <$> asResult fc t value

export
lowerAtDest : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> LocalEnv ws -> Term ws -> Ty ->
              FnBuilder -> LowerM {world} (CallOut m)
lowerAtDest DestExpr cb fc env tm ty b = lowerExprU cb fc env tm ty b
lowerAtDest DestTail cb fc env tm ty b = lowerTailU cb fc env tm (TargetReturn ty) b

lowerExecAtDest : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> LocalEnv vars ->
                  Term vars -> Term vars -> List (Term vars) -> Ty -> FnBuilder -> LowerM {world} (CallOut m)
lowerExecAtDest m cb fc lenv tyTm actTm extra expTy b =
  let runSup = bindL (supplied cb fc lenv (lowerExecIOU cb fc lenv) tyTm actTm extra b) $ \v => asResult fc expTy v
      runTail : Core (Either FrontErr RegionEnd)
      runTail = case extra of
        [] => bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \aTy =>
                if aTy == expTy then lowerTailU cb fc lenv actTm (TargetIOReturn expTy) b
                else map (liftCallOut DestTail) <$> runSup
        _  => map (liftCallOut DestTail) <$> runSup
  in case m of
       DestExpr => runSup
       DestTail => runTail

data TailCompat : (m : CallDest) -> (0 fnRet, expTy : Ty) -> Type where
  DirectTail  : (0 same : fnRet = expTy) -> TailCompat DestTail fnRet expTy
  CoerceValue : TailCompat m fnRet expTy

total
tailCompat : (m : CallDest) -> FnBuilder -> (fnRet, expTy : Ty) -> TailCompat m fnRet expTy
tailCompat DestExpr _ _ _ = CoerceValue
tailCompat DestTail b fnRet expTy = case decEqTy fnRet expTy of
  Yes same => if returnsFromFn b then DirectTail same else CoerceValue
  No _     => CoerceValue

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

export
finishCallDest : (m : CallDest) -> FC -> FnInfo -> List UOpId -> Ty -> FnBuilder -> LowerM (CallOut m)
finishCallDest m callFc fnInfo aUids expRet b1 = case tailCompat m b1 fnInfo.retTy expRet of
  DirectTail _ => ok (TailTo fnInfo aUids, b1)
  CoerceValue  =>
    bindL (pure (emitCall (fcToLoc callFc) fnInfo aUids b1)) $ \(rUid, b2) =>
    map (liftCallOut m) <$> coerceUnionVal callFc rUid fnInfo.retTy expRet b2

export
lowerHookAtDest : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> SourceCall world -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (CallOut m)
lowerHookAtDest m cb fc call args lenv expTy b0 = do
  let Just (FnHook hook) = knownCall call | _ => failE (ErrInternal (show call.callee.fullname) Misfit)
  True <- (case hook of
             HookFin (FinWeaken i) => checkRigs False (S i) i i call.callee.type
             _ => pure True)
    | False => failE (refuse RefPrimitive fc ("invalid Fin weakening telescope for " ++ show call.callee.fullname)
                        "use the standard weakening operation with all bounds erased")
  bindL (lowerExternalHook cb fc hook (declarationName call.origin) args lenv expTy b0) $ \(u, b1) =>
    bindL (pure (operandTy (fcToLoc fc) b1 u)) $ \ty =>
      map (liftCallOut m) <$> coerceUnionVal fc u ty expTy b1

export
lowerCrashTail : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
                 LowerM {world} RegionEnd
lowerCrashTail cb callFc lenv args b0 = case reverse args of
  (msgTm :: _) => bindL (lowerExprU cb callFc lenv msgTm TStr b0) $ \(mUid, b1) =>
                    ok (CrashMessage (fcToLoc callFc) mUid, b1)
  []           => ok (CrashAt CrashUserMessage (fcToLoc callFc), b0)

export
withInlineCallSite : {auto ls : Ref LSt (LowerState world)} -> FC -> GlobalDef -> Core a -> Core a
withInlineCallSite fc gdef act = do
  st <- get LSt
  let prev = st.activeFn
  if not (isUserFC st.userMods gdef.location) && isUserFC st.userMods fc
    then do put LSt ({ activeFn := { userCallFc := Just fc } prev } st); v <- act; update LSt { activeFn := prev }; pure v
    else act

applyAndCoerce : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> LocalEnv vars -> UOpId -> Ty ->
                 List (Term vars) -> Ty -> FnBuilder -> LowerM {world} (CallOut m)
applyAndCoerce m _ fc _ u ty [] expTy b = map (liftCallOut m) <$> coerceUnionVal fc u ty expTy b
applyAndCoerce m cb fc lenv u ty extra expTy b =
  bindL (applyClosureArgs cb fc lenv u ty extra b) $ \(appU, appTy, b') =>
    map (liftCallOut m) <$> coerceUnionVal fc appU appTy expTy b'

export
lowerPrimAppMode : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> Name -> {arity : Nat} -> PrimFn arity ->
                   List (Term vars) -> LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (CallOut m)
lowerPrimAppMode m cb fc fullN {arity} pfn args lenv expTy b0 = case pfn of
  BelieveMe => do
    st <- get LSt
    if isUserSite st.userMods st.activeFn.inUserCode fc || st.activeFn.inDecEqCore
      then failE (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset" "remove believe_me from the program")
      else case args of
        sourceTm :: _ :: value :: extra =>
          bindL (supplied cb fc lenv (lowerExprU cb fc lenv) sourceTm value extra b0) $ \v => castResult m fc expTy v
        _ => map (liftCallOut m) <$> lowerPartialApp cb fc Func fullN arity args lenv expTy b0
  Crash => case m of
    DestExpr => failE (refuse RefUnsupported fc "prim__crash in non-tail position" "place prim__crash in tail position")
    DestTail => lowerCrashTail cb fc lenv args b0
  _ => map (liftCallOut m) <$>
    if length args < arity
      then lowerPartialApp cb fc Func fullN arity args lenv expTy b0
      else bindL (lowerExprListH cb fc lenv (zip args (primArgTys pfn)) b0) $ \(aUids, b1) =>
             bindL (pure (lowerPrimValue fc pfn aUids b1)) $ \(u, b2) =>
             bindL (pure (operandTy (fcToLoc fc) b2 u)) $ \ty =>
               coerceUnionVal fc u ty expTy b2

export total
rustBuildDir : String -> String -> String
rustBuildDir build digest = build </> "rust" </> digest

-- Int and Int64 share a machine representation. Process services declare
-- Int and generated Rust transports declare Int64, including each extent.
ioType : {auto c : Ref Ctxt Defs} -> PrimType -> Ty -> ClosedTerm -> Core Bool
ioType word expected raw = do
  case !(normaliseHead raw) of
    PrimVal _ (PrT pt) => pure (if expected == ti64 then pt == word
                                else expected /= TUnit && primTypeToTy pt == expected)
    Ref _ (TyCon _) n => do
      let cls = classifyTyConName !(toFullNames n)
      pure ((expected == TBuffer && cls == Just STBuffer) || (expected == TUnit && cls == Just STUnit))
    _ => pure False

ioResult : {auto c : Ref Ctxt Defs} -> PrimType -> List Ty -> ClosedTerm -> Core (Maybe ClosedTerm)
ioResult word tys raw = do
  Bind _ _ (Pi _ rig Explicit dom) cod <- normaliseHead raw | _ => pure Nothing
  let Just rest = shrink cod (Drop Refl) | _ => pure Nothing
  case tys of
    t :: ts => if rig == top && !(ioType word t dom)
                 then ioResult word ts rest else pure Nothing
    [] => do
      True <- pure (isLinear rig) | False => pure Nothing
      PrimVal _ (PrT WorldType) <- normaliseHead dom | _ => pure Nothing
      let (Ref _ (TyCon _) io, [inner]) = unwindApp !(normaliseHead rest) | _ => pure Nothing
      pure (if classifyTyConName !(toFullNames io) == Just STIORes then Just inner else Nothing)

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
ioSignature word tys ret raw = do
  Just inner <- ioResult word tys raw | Nothing => pure False
  ioType word ret inner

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

lowerUnitAction : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> Name -> GlobalDef -> List (Term vs) ->
                  LocalEnv vs -> Ty -> FnBuilder -> LowerM {world} (Maybe (CallOut m))
lowerUnitAction m cb fc fn gd args env ty b = do
  Just k <- lookupIOUnwrapFn fn | Nothing => ok Nothing
  let (arity,pos,unit) = case k of IOUnwrap a i u => (a,i,u); IOExec a i _ u => (a,i,u)
  True <- condHoldsForFnArgs unit (AtCall env) args | False => ok Nothing
  let (xs,more) = splitAt arity args
  True <- pure (length xs == arity) | False => ok Nothing
  Just act <- pure (getAt pos xs) | Nothing => ok Nothing
  case k of
    IOUnwrap {} => map Just <$> lowerAtDest m cb fc env (foldl (App fc) act more) ty b
    IOExec _ _ i _ => do
      Just st <- pure (getAt i xs) | Nothing => ok Nothing
      True <- inertValue env st | False => ok Nothing
      Just past <- typePast False gd.type xs env | Nothing => ok Nothing
      Just inner <- extractUnitReceiptVal (restOf past) | Nothing => ok Nothing
      bindL (lowerExprU cb fc env st TUnit b) $ \(_,paid) =>
        map Just <$> lowerExecAtDest m cb fc env (weakenClosed env inner) act more ty paid

export
unfoldStaticBind : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   FC -> GlobalDef -> List RtArg -> List (Term vars) -> List (Term vars) -> LocalEnv vars ->
                   Core (Maybe (Term vars))
unfoldStaticBind fc gdef rtTerms callArgs extraArgs lenv = do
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

lowerMonoCall : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> SourceCall world ->
                List (Term vars) -> List (Term vars) -> Params -> List RtArg ->
                LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (CallOut m)
lowerMonoCall m cb fc call callArgs extraArgs params rtTerms lenv expTy b0 =
  let fullN = declarationName call.origin
      gdef  = call.callee in
  bindL (cb.cbEnsureFn fc call params lenv callArgs) $ \fnInfo =>
  bindL (lowerRtArgList cb fc rtTerms (map fst fnInfo.paramTys) b0) $ \(aUids, raw) =>
  let sArgs = mapMaybe (stepKey . snd) params.steps
      emitFallback : Core (Either FrontErr (CallOut m))
      emitFallback = do
        b1 <- noteTransport gdef callArgs lenv raw
        Right (resUid, b2) <- pure (emitCall (fcToLoc fc) fnInfo aUids b1) | Left err => failE err
        ignore (cb.cbRecordPureCall resUid fullN callArgs sArgs lenv aUids fnInfo.retTy b2)
        applyAndCoerce m cb fc lenv resUid fnInfo.retTy extraArgs expTy b2
  in case extraArgs of
    [] => case tailCompat m raw fnInfo.retTy expTy of
      DirectTail Refl =>
        bindL (cb.cbTryRewriteTail fc fullN callArgs sArgs lenv aUids fnInfo.retTy raw) $ \case
          Just end => ok end
          Nothing  => do b1 <- noteTransport gdef callArgs lenv raw; ok (TailTo fnInfo aUids, b1)
      CoerceValue =>
        bindL (cb.cbTryRewriteExpr fc fullN callArgs sArgs lenv aUids fnInfo.retTy raw) $ \case
          Just (rwUid, b2) => map (liftCallOut m) <$> coerceUnionVal fc rwUid fnInfo.retTy expTy b2
          Nothing          => emitFallback
    _ => emitFallback

||| Post-partition ordinary PMDef lowering shared by over-app and `lowerExecMode` fallbacks.
export
lowerPartitionedPm : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> SourceCall world ->
                     List (Term vars) -> List (Term vars) ->
                     Params -> List RtArg -> LocalEnv vars -> Ty ->
                     FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerPartitionedPm cb fc call callArgs extraArgs params rtTerms lenv expTy b0 =
  lowerMonoCall DestExpr cb fc call callArgs extraArgs params rtTerms lenv expTy b0

-- Open the family with neutral locals. Closing first equates unrelated
-- erased placeholders, losing the witness for the destination bound.
data FinLimit = LiveLimit UOpId | ErasedLimit | NoLimit

finLimit : {auto c : Ref Ctxt Defs} -> LocalEnv vs -> Term vs -> Core FinLimit
finLimit env ty = do
  t <- normaliseOpts indexOpts !(get Ctxt) (neutral env) ty
  Just (Local _ _ i p) <- finIndex t | _ => pure NoLimit
  pure $ case lookupLocal i env p of
    VErased => ErasedLimit
    v => case rtValOf v of
      Just (n, TBig) => LiveLimit n
      _ => NoLimit
  where
    neutral : LocalEnv xs -> Env Term xs
    neutral LNil = []
    neutral (LWitness _ rest) = neutral rest
    neutral (LCons _ rest) = PVar EmptyFC top Explicit (Erased EmptyFC Placeholder) :: neutral rest
    neutral (LIndex _ rest) = PVar EmptyFC top Explicit (Erased EmptyFC Placeholder) :: neutral rest
    neutral (LTerm _ _ rest) = PVar EmptyFC top Explicit (Erased EmptyFC Placeholder) :: neutral rest

missingPassage : FC -> Name -> Core (Either FrontErr a)
missingPassage fc n = failE (refuse RefType fc ("cannot establish the value transported by " ++ show n)
  "use one runtime payload and a direct projection through erased evidence")

-- A passage can return an existing SSA value or transfer directly to
-- another function. Mark the value where it leaves the passage, never
-- an instruction guessed before lowering its operand.
markPassage : (m : CallDest) -> Loc -> CallOut m -> CallOut m
markPassage DestExpr loc (u, b) = (u, remember (Transport loc) u b)
markPassage DestTail loc (exit, b) =
  if returnsFromFn b then (exit, rememberResult (ReturnedTransport loc) b)
  else case exit of
    YieldValue u => (exit, remember (Transport loc) u b)
    _ => (exit, b)

-- The declaration supplies the direction, including for a reversed rewrite.
-- Evaluate the value once in its original representation, before applying
-- any remaining arguments to the transported result.
lowerPassage : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> Name -> Passage ->
               List (Term vars) -> List (Term vars) -> LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (CallOut m)
lowerPassage m cb fc fn path args extra env target b = do
  Just (from, value, to) <- pure (crossing path args) | Nothing => missingPassage fc fn
  let src = substStaticEnv env from
      dst = substStaticEnv env to
  bindL (lowerTypeTerm fc src) $ \s =>
    bindL (lowerTypeTerm fc dst) $ \d => do
      let finish : UOpId -> FnBuilder -> Core (Either FrontErr (CallOut m))
          finish u next = applyAndCoerce m cb fc env u d extra target next
          direct : Core (Either FrontErr (CallOut m))
          direct = if isNil extra && s == target then lowerAtDest m cb fc env value target b
                   else bindL (lowerExprU cb fc env value s b) $ \(u, next) => finish u next
      False <- pure (s == d && sameIndex Transporting from to) | True => direct
      limit <- if finStorage s && finStorage d then finLimit env to else pure NoLimit
      case limit of
        LiveLimit n => bindL (lowerExprU cb fc env value s b) $ \(v, b1) =>
                       bindL (coerceUnionVal fc v s TBig b1) $ \(x, b2) =>
                       bindL (requireLiveFin fc d n x b2) $ \((u, next) ** _) => finish u next
        _ => bindL (casting fc ByWitness (CrossingAt env from to) src s dst d) $ \case
          KeepValue _ => direct
          CheckValue why left right =>
            bindL (lowerExprU cb fc env value s b) $ \(v, b1) => do
              let checked = bindL (checkTransport fc ByWitness why v s d left right b1) $ \(u, next) => finish u next
              -- A direct open Fin keeps its whole, nonnegative coordinate.
              -- Only a concrete consumer can establish the upper bound.
              case (limit, why, s, d, right.bounds) of
                (ErasedLimit, CompatibleIndices, TBig, TBig, UnknownRange) => do
                  Just _ <- normaliseHead src >>= finIndex | Nothing => checked
                  bindL (emitFinCoerce fc Nothing v TBig TBig b1) $ \case
                    Just ((u, next) ** _) => finish u (remember (Coordinate (fcToLoc fc) Nothing) u next)
                    Nothing => layoutMismatch fc s d
                _ => checked

||| Single resolved function-application lowerer shared by expression (`DestExpr`)
||| and tail (`DestTail`) lowering.
export
lowerResolvedFuncApp : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> FC -> SourceCall world ->
                       List (Term vars) -> LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (CallOut m)
lowerResolvedFuncApp m cb callFc refFc call args lenv expTy b0 = do
  st <- get LSt
  let userLoc = pickCallFc st callFc refFc
      fullN   = declarationName call.origin
      known   = knownCall call
  case known of
    -- A trusted wrapper is an ordinary definition. Its result can be a
    -- function, and the last actual can belong to that returned function.
    Just FnCoercion =>
      if isUserSite st.userMods st.activeFn.inUserCode rawFc || st.activeFn.inDecEqCore
        then failE (refuse RefEscapeHatch rawFc ("escape hatch " ++ show fullN ++ " is forbidden in the strict subset")
                      "remove unchecked casts and linearity overrides")
        else case (expTy, !(exitOperand call lenv args)) of
          (TClosure _, Just (loc, exitCall, code)) =>
            map (liftCallOut m) <$> lowerExternalHook cb loc HookExit (declarationName exitCall.origin) [code] lenv expTy b0
          _ => dispatchRegular m True rawFc expTy
    Just FnAssertion =>
      if isUserSite st.userMods st.activeFn.inUserCode rawFc
        then failE (refuse RefEscapeHatch rawFc (show fullN ++ " is forbidden in user code")
                      ("prove termination structurally instead of using " ++ show fullN))
        else dispatchRegular m True rawFc expTy
    Just FnUnsafePerformIO =>
      if isUserSite st.userMods st.activeFn.inUserCode rawFc
        then failE (refuse RefLibrary rawFc "PrimIO.unsafePerformIO is forbidden in the strict subset"
                      "keep IO actions inside IO instead of escaping with unsafePerformIO")
        else map (liftCallOut m) <$> case args of
          tyTm :: act :: extra => bindL (supplied cb rawFc lenv (lowerExecIOU cb rawFc lenv) tyTm act extra b0) $ \v => asResult rawFc expTy v
          _ => lowerPartialApp cb rawFc Func fullN 2 args lenv expTy b0
    Just (FnControl CtrlFromPrim) => case args of
      [_, fnTm] => lowerAtDest m cb rawFc lenv fnTm expTy b0
      _ => dispatchRegular m True userLoc expTy
    Just (FnControl CtrlToPrim) => case args of
      tyTm :: act :: worldTm :: extra =>
        let useFc = case m of DestExpr => rawFc; _ => userLoc in
        bindL (lowerExprU cb useFc lenv worldTm TUnit b0) $ \(_, b1) =>
          lowerExecAtDest m cb useFc lenv tyTm act extra expTy b1
      _ => dispatchRegular m True userLoc expTy
    Just (FnControl CtrlIOBind) => case (args, expTy) of
      ([_, _, _, _], TClosure cid) =>
        bindL (cb.cbLowerInlineIO userLoc lenv call args cid b0) $ \case
          Just res => ok (liftCallOut m res)
          Nothing  => dispatchRegular m False userLoc expTy
      _ => dispatchRegular m True userLoc expTy
    Just (FnHook _) => lowerHookAtDest m cb userLoc call args lenv expTy b0
    Just (FnDecEq dk) =>
      bindL (tryLowerNatDecEq cb userLoc dk fullN args lenv expTy b0) $ \case
        Just r  => ok (liftCallOut m r)
        Nothing => dispatchRegular m True userLoc expTy
    _ => dispatchRegular m True userLoc expTy
  where
    rawFc : FC
    rawFc = if refFc == EmptyFC then callFc else refFc

    dispatchRegular : (dm : CallDest) -> Bool -> FC -> Ty -> Core (Either FrontErr (CallOut dm))
    dispatchRegular dm tryInlineIO fc targetTy = do
      site <- get LSt
      let fullN = declarationName call.origin
      case call.callee.definition of
        ForeignDef _ _ => map (liftCallOut dm) <$> lowerForeign cb fc call args lenv targetTy b0
        ExternDef _    => map (liftCallOut dm) <$> lowerForeign cb fc call args lenv targetTy b0
        PMDef _ pmArgs _ =>
          let ar = length pmArgs
              lowerOp : Term vars -> FnBuilder -> Core (Either FrontErr (CallOut dm))
              lowerOp x start = lowerAtDest dm cb fc lenv x targetTy start
              lowerSat : List (Term vars) -> List (Term vars) -> Core (Either FrontErr (CallOut dm))
              lowerSat actuals extra = do
                Right Nothing <- tryCarrierIdentityCall call.callee call.origin actuals
                  | Left rej => failE (refuseSequenceRep fc rej)
                  | Right (Just law) => case extra of
                      [] => lowerCrossing dm actuals law site.activeFn.owner refFc lenv targetTy b0 lowerOp
                      _ => failE (refuseSequenceRep fc (RejPartialFamily fullN (length args)))
                Nothing <- passage fullN call.callee
                  | Just path =>
                      let decl = call.callee.location
                          blame = if isUserFC site.userMods decl then decl else fc
                      in bindL (lowerPassage dm cb blame fullN path actuals extra lenv targetTy b0) $ \result => do
                        Just (Transport loc) <- transportSite blame call.callee actuals lenv | _ => ok result
                        ok (markPassage dm loc result)
                let ordinary : Core (Either FrontErr (CallOut dm))
                    ordinary =
                      bindL (partitionCallArgs {target=toMaybe (isNil extra) call.callee} fc ar call.callee actuals lenv) $ \(ps, rt) =>
                      let callOut : Core (Either FrontErr (CallOut dm))
                          callOut = lowerMonoCall dm cb fc call actuals extra ps rt lenv targetTy b0 in
                      if isNil extra then callOut else case !(unfoldStaticBind fc call.callee rt actuals extra lenv) of
                        Just next => withInlineCallSite fc call.callee (lowerAtDest dm cb fc lenv next targetTy b0)
                        Nothing => callOut
                bindL (lowerUnitAction dm cb fc fullN call.callee args lenv targetTy b0) $ \case
                  Just out => ok out
                  Nothing => case (extra, targetTy) of
                    ([], TClosure cid) =>
                      bindL (if tryInlineIO then cb.cbLowerInlineIO fc lenv call actuals cid b0 else ok Nothing) $ \case
                        Just res => ok (liftCallOut dm res)
                        Nothing => case !(formedClosure targetTy lenv (foldl (App fc) (Ref fc Func fullN) actuals)) of
                          Just value => lowerAtDest dm cb fc LNil value targetTy b0
                          Nothing => ordinary
                    _ => ordinary
          in case classifyArity ar args of
               UnderApp _ => map (liftCallOut dm) <$> lowerPartialApp cb fc Func fullN ar args lenv targetTy b0
               ExactApp _ => lowerSat args []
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
    Left (_ ** op) => lowerPrimAppMode DestExpr cb fc fullN op args lenv expTy b0
    Right call     => lowerResolvedFuncApp DestExpr cb callFc refFc call args lenv expTy b0
