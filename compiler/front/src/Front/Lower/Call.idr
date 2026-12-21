-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Call, constructor, primitive, union-coercion, and closure-application lowering.
module Front.Lower.Call

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Directory
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Options
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TT.Var
import Data.List
import Data.Maybe
import Data.String
import Data.Vect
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
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Lower.Unify
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import Front.Representation.Sequence
import Libraries.Data.IntMap
import Libraries.Data.NatSet
import Libraries.Data.StringMap
import Libraries.Utils.Path
import Data.SortedMap
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

-- Peel domain and codomain terms of a closure or IO type for structural transport.
peelClosTerms : {auto c : Ref Ctxt Defs} -> FC -> ClosedTerm -> Core (ClosedTerm, ClosedTerm)
peelClosTerms fc rawTy = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ _ _ dom) cod => pure (dom, subst (Erased fc Placeholder) cod)
    _ => case unwindApp ty of
      (Ref _ (TyCon _) tn, [inner]) =>
        if classifyTyConName !(toFullNames tn) == Just STIO
          then pure (Erased fc Placeholder, inner)
          else pure (Erased fc Placeholder, Erased fc Placeholder)
      _ => pure (Erased fc Placeholder, Erased fc Placeholder)

-- Recover instantiated runtime field type terms for one constructor of a sum type.
ctorFieldTerms : {auto c : Ref Ctxt Defs} -> FC -> ClosedTerm -> Name -> Core (List ClosedTerm)
ctorFieldTerms fc sumTyTm ctorName = do
  let tArgs = snd (unwindApp !(normaliseHead sumTyTm))
  defs <- get Ctxt
  Just cdef <- lookupCtxtExact ctorName defs.gamma | Nothing => pure []
  cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
  let bMap = fromMaybe IntMap.empty (binderParamMap (foldl (flip NatSet.insert) NatSet.empty [0 .. length tArgs]) tArgs cTy)
  peel bMap 0 cTy
  where
    peel : IntMap ClosedTerm -> Nat -> ClosedTerm -> Core (List ClosedTerm)
    peel bMap pos rawTy = case !(normaliseTypeTerm rawTy) of
      Bind _ _ (Pi _ rig _ dom) cod =>
        let sub = fromMaybe (Erased fc Placeholder) (IntMap.lookup (cast pos) bMap) in
        if isErased rig then peel bMap (S pos) (subst sub cod)
        else (dom ::) <$> peel bMap (S pos) (subst sub cod)
      _ => pure []

mutual
  coerceFields : FC -> Bool -> UOpId -> CtorInfo -> Nat -> List (ClosedTerm, Ty, ClosedTerm, Ty) ->
                 FnBuilder -> LowerM (List UOpId, FnBuilder)
  coerceFields _ _ _ _ _ [] b = ok ([], b)
  coerceFields fc untrusted srcP sCtor i ((sTm, sTy, dTm, dTy) :: rest) b0 =
    bindL (pure (emitField (fcToLoc fc) sCtor i srcP b0)) $ \(fU, b1) =>
    bindL (coerceTransport fc untrusted fU sTm sTy dTm dTy b1) $ \(fU', b2) =>
    bindL (coerceFields fc untrusted srcP sCtor (S i) rest b2) $ \(fs, b3) =>
      ok (fU' :: fs, b3)

  buildCtorTransport : FC -> Bool -> UOpId -> ClosedTerm -> CtorInfo -> ClosedTerm -> SumInfo ->
                       FnBuilder -> LowerM RegionEnd
  buildCtorTransport fc untrusted srcP srcTyTm sCtor dstTyTm dstInfo b0 =
    let loc = fcToLoc fc in
    if sCtor.isImpossible
      then ok (CrashAt CrashPremiseFalse loc, b0)
      else case find (\dc => dc.ctorName == sCtor.ctorName && not dc.isImpossible) dstInfo.ctors of
        Nothing => ok (CrashAt CrashPremiseFalse loc, b0)
        Just dCtor =>
          if length sCtor.fieldTys /= length dCtor.fieldTys
            then ok (CrashAt CrashPremiseFalse loc, b0)
            else do
              sTms0 <- ctorFieldTerms fc srcTyTm sCtor.ctorName
              dTms0 <- ctorFieldTerms fc dstTyTm dCtor.ctorName
              let pad : List ClosedTerm -> Nat -> List ClosedTerm
                  pad xs n = take n (xs ++ replicate n (Erased fc Placeholder))
                  nFields = length sCtor.fieldTys
                  specs = zipWith (\a, b => (fst a, snd a, fst b, snd b))
                            (zip (pad sTms0 nFields) sCtor.fieldTys)
                            (zip (pad dTms0 nFields) dCtor.fieldTys)
              bindL (coerceFields fc untrusted srcP sCtor 0 specs b0) $ \(fUids, b1) =>
                bindL (pure (emitCon loc dCtor fUids b1)) $ \(res, b2) =>
                  ok (YieldValue res, b2)

  buildSumArms : FC -> Bool -> UOpId -> ClosedTerm -> List CtorInfo -> ClosedTerm -> SumInfo ->
                 FnBuilder -> LowerM (List (Integer, RegionId), FnBuilder)
  buildSumArms _ _ _ _ [] _ _ b = ok ([], b)
  buildSumArms fc untrusted srcP srcTyTm (sc :: rest) dstTyTm dstInfo b0 =
    let ba = enterArm b0 in
    bindL (buildCtorTransport fc untrusted srcP srcTyTm sc dstTyTm dstInfo ba) $ \end =>
    bindL (finishSubRegionM end) $ \(armR, b1) =>
    bindL (buildSumArms fc untrusted srcP srcTyTm rest dstTyTm dstInfo b1) $ \(more, b2) =>
      ok ((cast sc.ctorId, armR) :: more, b2)

  ensureSumTransportFn : FC -> Bool -> ClosedTerm -> SumInfo -> ClosedTerm -> SumInfo -> LowerM FnInfo
  ensureSumTransportFn fc untrusted srcTyTm srcInfo dstTyTm dstInfo = do
    let loc = fcToLoc fc
        key = "__idr_transport_sum[" ++ show srcInfo.sumId ++ "," ++ show dstInfo.sumId
              ++ "," ++ show untrusted ++ "@" ++ show loc ++ "]"
    st <- get LSt
    case StringMap.lookup key st.fnMap of
      Just (SpecResolved info) => ok info
      Just (SpecPending info)  => ok info
      Just (SpecRejected err)  => failE err
      Nothing => do
        let fnIdx   = st.nextFn
            mangled = "idr___transport_sum__f" ++ show fnIdx
            params  = [(TSum srcInfo.sumId, Owned)]
            retTy   = TSum dstInfo.sumId
            info    = MkFnInfo fnIdx mangled params retTy
            (pIds, b0) = initFnBuilder mangled params retTy
        put LSt ({ nextFn := S fnIdx, fnMap $= StringMap.insert key (SpecPending info) } st)
        case pIds of
          [srcP] =>
            let bodyAct : Core (Either FrontErr RegionEnd)
                bodyAct = case srcInfo.ctors of
                  [sCtor] => buildCtorTransport fc untrusted srcP srcTyTm sCtor dstTyTm dstInfo b0
                  _ =>
                    bindL (pure (emitTag loc srcP b0)) $ \(tagU, b1) =>
                    bindL (buildSumArms fc untrusted srcP srcTyTm srcInfo.ctors dstTyTm dstInfo b1) $ \(arms, b2) =>
                    let bd = enterArm b2 in
                    bindL (finishSubRegionM (CrashAt CrashPremiseFalse loc, bd)) $ \(defR, b3) =>
                      ok (BranchOn tagU arms defR, b3)
            in bindL bodyAct $ \end =>
               bindL (finishRootM end) $ \fg => do
                 update LSt { fnMap $= StringMap.insert key (SpecResolved info)
                            , fnGraphs $= IntMap.insert (cast fnIdx) fg }
                 ok info
          _ => failE (ErrIO ("internal sum transport parameter mismatch in " ++ mangled))

  ||| Structural representation transport for `rewrite__impl` and `replace` when
  ||| source and destination types differ in physical layout (e.g. `Fin 6 -> Fin 1`,
  ||| `(Nat -> Fin 6) -> (Nat -> Fin 1)`, `Box 6 -> Box 1`, `Maybe (Fin 6) -> Maybe (Fin 1)`).
  coerceTransport : FC -> Bool -> UOpId -> ClosedTerm -> Ty -> ClosedTerm -> Ty ->
                    FnBuilder -> LowerM (UOpId, FnBuilder)
  coerceTransport fc untrusted uid srcTyTm srcTy dstTyTm dstTy b0 = do
    let loc = fcToLoc fc
    mDstBnd <- extractFinBound dstTyTm
    if srcTy == dstTy && not (untrusted && mDstBnd == Just 0)
      then if untrusted
             then emitUntrustedFinCheck fc uid dstTyTm dstTy b0
             else ok (uid, b0)
      else bindL (emitFinCoerce fc True mDstBnd uid srcTy dstTy b0) $ \case
        Just res => ok res
        Nothing => case (srcTy, dstTy) of
          (TClosure srcCid, TClosure dstCid) =>
            bindL (requireClosHandle fc srcCid) $ \srcH =>
            bindL (requireClosHandle fc dstCid) $ \dstH => do
              (srcDomTm, srcCodTm) <- peelClosTerms fc srcTyTm
              (dstDomTm, dstCodTm) <- peelClosTerms fc dstTyTm
              bindL (pure (enterLambda loc dstH [(uid, TClosure srcCid)] b0)) $ \(pIds, b1) =>
                case (dstH.closBinder, srcH.closBinder, pIds) of
                  (RuntimeBinder dArgTy _, RuntimeBinder sArgTy _, [argU, capU]) =>
                    bindL (coerceTransport fc untrusted argU dstDomTm dArgTy srcDomTm sArgTy b1) $ \(argU', b2) =>
                    bindL (emitApplyHandleM fc srcH capU [argU'] b2) $ \(rawRes, b3) =>
                    bindL (coerceTransport fc untrusted rawRes srcCodTm srcH.retTy dstCodTm dstH.retTy b3) $ \(res', b4) =>
                      pure (finishBody loc (YieldValue res', b4))
                  (ErasedBinder, ErasedBinder, [capU]) =>
                    bindL (emitApplyHandleM fc srcH capU [] b1) $ \(rawRes, b2) =>
                    bindL (coerceTransport fc untrusted rawRes srcCodTm srcH.retTy dstCodTm dstH.retTy b2) $ \(res', b3) =>
                      pure (finishBody loc (YieldValue res', b3))
                  _ => failE (refuse RefType fc "closure transport binder mismatch"
                                "ensure transported functions have compatible arity")
          (TSum srcSid, TSum dstSid) =>
            bindL (lookupSumInfo srcSid) $ \mSrc =>
            bindL (lookupSumInfo dstSid) $ \mDst =>
            case (mSrc, mDst) of
              (Just srcInfo, Just dstInfo) =>
                if not srcInfo.isUnion && not dstInfo.isUnion
                  then bindL (ensureSumTransportFn fc untrusted srcTyTm srcInfo dstTyTm dstInfo) $ \info => pure (emitCall loc info [uid] b0)
                  else failOrCrash ("cannot transport union " ++ show srcTy ++ " to " ++ show dstTy) "refine the type before rewriting"
              _ => failE (refuse RefType fc ("missing sum layout during transport from " ++ show srcTy ++ " to " ++ show dstTy) "report this issue")
          (TMemo srcInner, TMemo dstInner) => do
            let innerOf : ClosedTerm -> Core ClosedTerm
                innerOf t = case !(normaliseHead t) of TDelayed _ _ i => pure i; other => pure other
            sInTm <- innerOf srcTyTm
            dInTm <- innerOf dstTyTm
            bindL (pure (enterMemo loc dstInner [(uid, TMemo srcInner)] b0)) $ \case
              ([capU], b1) => do
                st <- get LSt
                Right (forced, _, b2) <- pure (emitMemoForce (crashLoc st fc) capU b1) | Left err => failE err
                bindL (coerceTransport fc untrusted forced sInTm srcInner dInTm dstInner b2) $ \(res', b3) =>
                  pure (finishBody loc (YieldValue res', b3))
              _ => failE (ErrIO "internal memo transport capture mismatch")
          _ => failOrCrash ("cannot transport " ++ show srcTy ++ " to " ++ show dstTy) "ensure rewritten types have compatible representations"
    where
      failOrCrash : String -> String -> Core (Either FrontErr (UOpId, FnBuilder))
      failOrCrash msg hint =
        if untrusted then bindL (ensureFinCrashFn fc dstTy) $ \info => pure (emitCall (fcToLoc fc) info [] b0)
        else failE (refuse RefType fc msg hint)

-- Specialization can omit leading erased binders. Skipping a stored binder
-- would pair the next argument with the wrong field type.
ctorFields : CtorInfo -> List (Term vars) -> Maybe (List (Term vars, Ty))
ctorFields ci args = go (minus (length ci.erasedPos) (length args)) ci.erasedPos args ci.fieldTys
  where
    go : Nat -> List Bool -> List (Term vars) -> List Ty -> Maybe (List (Term vars, Ty))
    go (S k) (True :: es) as ts = go k es as ts
    go Z (True :: es) (_ :: as) ts = go Z es as ts
    go Z (False :: es) (a :: as) (t :: ts) = map ((a, t) ::) (go Z es as ts)
    go Z [] [] [] = Just []
    go _ _ _ _ = Nothing

||| Inject into or project out of a closed type-function union sum when a
||| statically refined branch meets a generalized type-function boundary.
||| Refuses non-unit, non-union type mismatches instead of silently forwarding
||| an ill-typed SSA value.
public export
coerceUnionVal : FC -> UOpId -> Ty -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
coerceUnionVal fc uid actTy expTy b0 =
  if actTy == expTy then ok (uid, b0)
  else if expTy == TUnit then ok (emitConst CUnit b0)
  else bindL (findUnionMember expTy actTy) $ \case
    Just (_, ci) => pure (emitCon (fcToLoc fc) ci (if actTy == TUnit then [] else [uid]) b0)
    Nothing => bindL (findUnionMember actTy expTy) $ \case
      Just (as, ci) => pure (projectIndexed (fcToLoc fc) as ci 0 uid b0)
      Nothing => bindL (emitFinCoerce fc True Nothing uid actTy expTy b0) $ \case
        Just res => ok res
        Nothing  => failE (refuse RefType fc
          ("type mismatch: value has type " ++ show actTy ++ ", expected " ++ show expTy)
          "ensure expressions have consistent concrete types across calls and branches")
  where
    findUnionMember : Ty -> Ty -> Core (Either FrontErr (Maybe (SumInfo, CtorInfo)))
    findUnionMember (TSum sid) memTy = bindL (lookupSumInfo sid) $ \case
      Just si => ok (if si.isUnion then map (si,) (unionMember memTy si) else Nothing)
      Nothing => ok Nothing
    findUnionMember _ _ = ok Nothing

-- An open-bound Fin producer (such as `toFin : Nat -> {0 n : Nat} -> Fin n`
-- using a partial proof) lowers to `TBig`. Preserve that `TBig` binding at a
-- `let` site so `finToNat` reads the un-truncated natural while any fixed-bound
-- consumer checks `< N` on narrowing.
isUntrustedOpenFinCall : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         Term vars -> Core Bool
isUntrustedOpenFinCall tm = case fst (unwindApp tm) of
  Ref _ Func fn => do
    fullN <- toFullNames fn
    if isJust (rewriteKind fullN) || isJust (classifyKnownFn fullN)
      then pure False
      else do
        defs <- get Ctxt
        Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure False
        case gdef.definition of
          PMDef {} => do
            isOpenFin <- isOpenFinRet gdef.type
            if not isOpenFin then pure False
              else not <$> isProofTermTrusted (Ref EmptyFC Func fullN)
          _ => pure False
  _ => pure False
  where
    isOpenFinRet : ClosedTerm -> Core Bool
    isOpenFinRet rawTy = do
      ty <- normaliseHead rawTy
      case ty of
        Bind _ _ (Pi {}) sc => isOpenFinRet (subst (Erased EmptyFC Placeholder) sc)
        _ => case unwindApp ty of
          (Ref _ (TyCon _) tn, [nTm]) =>
            if classifyTyConName !(toFullNames tn) == Just STFin
              then isNothing <$> closedNatBound nTm
              else pure False
          _ => pure False

||| Classify and lower a `Let`/`PLet`/beta-reduced `Lam` argument into a `LocalVal`.
public export
bindLocalArg : LowerCallbacks -> FC -> LocalEnv vars -> RigCount -> Term vars -> Term vars ->
               FnBuilder -> LowerM (LocalVal, FnBuilder)
bindLocalArg cb fc lenv rig val ty b0 =
  if isErased rig then ok (VStatic (substStaticEnv lenv val), b0)
  else let closedTy = substStaticEnv lenv ty in
       bindL (bindStaticArg cb fc lenv rig closedTy val b0) $ \case
         Just result => ok result
         Nothing => bindL (lowerTypeTerm fc closedTy) $ \vTy => do
                    useBig <- if vTy /= TBig && isJust !(extractFinBound closedTy)
                                then isUntrustedOpenFinCall val
                                else pure False
                    let bindTy = if useBig then TBig else vTy
                    bindL (cb.cbLowerExpr fc lenv val bindTy b0) $ \(vUid, b1) =>
                      ok (VRuntime vUid bindTy, b1)

||| Classify and lower a `Let`/`PLet` argument into a `LocalVal`, skipping runtime
||| evaluation of unused inert pattern/as-pattern reconstructions.
public export
bindLetArg : LowerCallbacks -> FC -> LocalEnv vars -> RigCount -> Term vars -> Term vars ->
             Term (x :: vars) -> FnBuilder -> LowerM (LocalVal, FnBuilder)
bindLetArg cb fc lenv rig val ty sc b0 =
  if isErased rig
    then ok (VStatic (substStaticEnv lenv val), b0)
    else if not (isLinear rig) && not (NatSet.elem 0 (liveFreeIndicesSet 0 sc))
      then do
        isInert <- inertValue lenv val
        if isInert
          then ok (VStatic (substStaticEnv lenv val), b0)
          else bindLocalArg cb fc lenv rig val ty b0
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
      actual <- (if isErased rig then normaliseTypeTerm else closedActual dom) (substStaticEnv lenv a)
      ok (Left actual, subst actual cod)
    else bindL (lowerParameter fc rig dom) $ \arg =>
           ok (Right arg, subst (Erased fc Placeholder) cod)

invalidApplication : FC -> Ty -> Core (Either FrontErr a)
invalidApplication fc t = failE (refuse RefType fc ("unexpected application of " ++ show t)
                             "supply exactly the parameters of the function or closure")

public export
applyClosureArgs : LowerCallbacks -> FC -> LocalEnv vars -> UOpId -> Ty ->
                   List (Term vars) -> FnBuilder -> LowerM (UOpId, Ty, FnBuilder)
applyClosureArgs _ _ _ curUid curTy [] b = ok (curUid, curTy, b)
applyClosureArgs cb fc lenv curUid curTy@(TSum sid) (a :: rest) b0 = do
  st <- get LSt
  case IntMap.lookup (cast sid) st.polyTys of
    Nothing     => invalidApplication fc curTy
    Just polyTy =>
      bindL (polyArgument fc polyTy a lenv) $ \(arg, remRetTy) =>
      bindL (lowerTypeTerm fc remRetTy) $ \retTy => do
        st1 <- get LSt
        let key : ApplyKey
            key = (sid, either (Left . termKey) (\(t,m) => Right (t, ownershipCode m)) arg, retTy)
        site <- case SortedMap.lookup key st1.polySites of
          Just s  => pure s
          Nothing => do
            let fnIdx = st1.nextFn
                nm    = "__idris_poly_apply_" ++ show sid ++ "__f" ++ show fnIdx
                params = (TSum sid, Owned) :: either (const []) singleton arg
                s     = MkPolyApplySite (MkFnInfo fnIdx nm params retTy) sid fc (map fst arg) 0
            put LSt ({ nextFn := S fnIdx, polySites $= SortedMap.insert key s } st1)
            pure s
        let apply : List UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, Ty, FnBuilder))
            apply xs b = bindL (pure (emitCall (fcToLoc fc) site.function (curUid :: xs) b)) $ \(u, next) =>
                           applyClosureArgs cb fc lenv u retTy rest next
        case arg of
          Left _ => apply [] b0
          Right (dom, _) => bindL (cb.cbLowerExpr fc lenv a dom b0) $ \(u, next) => apply [u] next
applyClosureArgs cb fc lenv uid ty@(TClosure cid) (a :: rest) b =
  bindL (requireClosHandle fc cid) $ \h =>
    let apply : List UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, Ty, FnBuilder))
        apply xs start = bindL (emitApplyHandleM fc h uid xs start) $ \(next, done) =>
                           applyClosureArgs cb fc lenv next h.retTy rest done
    in case h.closBinder of
      ErasedBinder => apply [] b
      RuntimeBinder dom _ => bindL (cb.cbLowerExpr fc lenv a dom b) $ \(u, next) => apply [u] next
applyClosureArgs _ fc _ _ ty (_ :: _) _ = invalidApplication fc ty

-- Classify once before a possible union injection. The same declaration
-- and argument vector determine the inner representation.
lowerNamedCon : LowerCallbacks -> FC -> (name : Name) -> (kind : Maybe KnownDataCon) ->
                (0 origin : classifyDataCon name = kind) -> Int -> Nat ->
                List (Term vars) -> LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerNamedCon cb fc fullN kind origin tag arity args lenv expTy b0 = do
  let emitConstCoerce : ConstVal -> Ty -> Core (Either FrontErr (UOpId, FnBuilder))
      emitConstCoerce cv ty = let (u, b1) = emitConst cv b0 in coerceUnionVal fc u ty expTy b1
      succOf : Term vars -> Core (Either FrontErr (UOpId, FnBuilder))
      succOf nTm = bindL (cb.cbLowerExpr fc lenv nTm TBig b0) $ \(nU, b1) =>
        let (one, b2) = emitConst (CBig 1) b1 in
        bindL (pure (emitBuiltin (fcToLoc fc) SymBigAdd [nU, one] b2)) $ \(res, b3) =>
          coerceUnionVal fc res TBig expTy b3
      partialCtor : Core (Either FrontErr (UOpId, FnBuilder))
      partialCtor = lowerPartialApp cb fc (DataCon tag arity) fullN arity args lenv expTy b0
      finZeroConst : Ty -> (ConstVal, Ty)
      finZeroConst TUnit           = (CUnit, TUnit)
      finZeroConst (TFin b)        = (CFin b 0, TFin b)
      finZeroConst (TInt w Unsigned) = (CBits w Unsigned 0, TInt w Unsigned)
      finZeroConst _               = (CBig 0, TBig)
      lowerFZ : List (Term vars) -> Core (Either FrontErr (UOpId, FnBuilder))
      lowerFZ fzArgs = case expTy of
        TSum _ => do
          finTy <- case fzArgs of
            [kTm] => maybe TBig (\k => finTyForBound (k + 1)) <$> closedNatBound (substStaticEnv lenv kTm)
            _     => pure TBig
          uncurry emitConstCoerce (finZeroConst finTy)
        _ => uncurry emitConstCoerce (finZeroConst expTy)
      lowerFS : Term vars -> Term vars -> Core (Either FrontErr (UOpId, FnBuilder))
      lowerFS kTm nTm = let loc = fcToLoc fc
                            incFin : Ty -> Width -> Maybe Bits64 -> Core (Either FrontErr (UOpId, FnBuilder))
                            incFin predTy w mFin =
                              bindL (cb.cbLowerExpr fc lenv nTm predTy b0) $ \(xU, b1) =>
                              pure $ do
                                (raw, pw, b2) <- emitFinUnwrap loc xU predTy b1
                                (wid, b3)     <- emitResizeUInt loc raw pw w b2
                                let (one, b4) = emitConst (CBits w Unsigned 1) b3
                                (sumU, b5)    <- emitPrimAlu loc AluAdd (TInt w Unsigned) [wid, one] b4
                                maybe (Right (sumU, b5)) (\b => emitCast loc CastBitcast (TFin b) sumU b5) mFin
        in case expTy of
        TUnit => bindL (cb.cbLowerExpr fc lenv nTm TUnit b0) $ \(_, b1) => ok (emitConst CUnit b1)
        TBig  => succOf nTm
        TFin b => do
          predTy <- finTyForBound . fromMaybe (cast b - 1) <$> closedNatBound (substStaticEnv lenv kTm)
          if predTy == TUnit
            then bindL (cb.cbLowerExpr fc lenv nTm TUnit b0) $ \(_, b1) => ok (emitConst (CFin b 1) b1)
            else incFin predTy (finBoundWidth b) (Just b)
        TInt w Unsigned => maybe (succOf nTm) (\bnd => incFin (finTyForBound (bnd - 1)) w Nothing) (finBoundOfTy (TInt w Unsigned))
        TSum _ => do
          finTy <- maybe TBig (\k => finTyForBound (k + 1)) <$> closedNatBound (substStaticEnv lenv kTm)
          bindL (lowerNamedCon cb fc fullN kind origin tag arity args lenv finTy b0) $ \(u, b1) =>
            coerceUnionVal fc u finTy expTy b1
        _ => succOf nTm
  case kind of
    Just DCMkUnit  => emitConstCoerce CUnit TUnit
    Just DCFalse   => emitConstCoerce (CBool False) TBool
    Just DCTrue    => emitConstCoerce (CBool True) TBool
    Just DCZ       => emitConstCoerce (CBig 0) TBig
    Just DCFZ      => lowerFZ args
    Just DCS       => case args of [nTm] => succOf nTm; _ => partialCtor
    Just DCFS      => case args of [kTm, nTm] => lowerFS kTm nTm; _ => partialCtor
    Just DCMkIORes => case args of
      [_, value, world] => lowerWithIOVect cb fc lenv [(value, expTy)] [world] expTy
                             (\xs, done => Right (head xs, done)) b0
      _ => partialCtor
    Just DCMkIO    => case args of [_, fnTm] => cb.cbLowerExpr fc lenv fnTm expTy b0; _ => partialCtor
    _ => case !(lookupReceiptCon fullN) of
      Just rspec =>
        if length args == rspec.dconArity
          then if !(condHoldsForDConArgs rspec.tokenCond lenv args)
                 then case (getAt rspec.valIdx args, getAt rspec.tokIdx args) of
                        (Just valTm, Just tokTm) =>
                          if rspec.valIdx < rspec.tokIdx
                            then lowerWithIOVect cb fc lenv [(valTm, expTy)] [tokTm] expTy
                                   (\xs, done => Right (head xs, done)) b0
                            else bindL (cb.cbLowerExpr fc lenv tokTm TUnit b0) $ \(_, b1) =>
                                   cb.cbLowerExpr fc lenv valTm expTy b1
                        _ => partialCtor
                 else lowerSumCtor
          else partialCtor
      Nothing => case !(unwrapIOCon fullN args) of
        Just (fnTm, cond) => if !(condHoldsForDConArgs cond lenv args) then cb.cbLowerExpr fc lenv fnTm expTy b0 else lowerSumCtor
        Nothing => case !(lookupSequenceCtor fullN) of
          Left rej => failE (refuseSequenceRep fc rej)
          Right (Just (rep, role)) =>
            if length args < arity then partialCtor
            else case sequenceCarrierArgs rep role args of
              Just cArgs =>
                let (cName, _, _) = sequenceCtorSpec rep role
                    cTag : Int = case role of CtorNil => 0; CtorCons => 1
                    fallback = lowerNamedCon cb fc cName (classifyDataCon cName) Refl cTag (length cArgs) cArgs lenv expTy b0
                in case expTy of
                  TSum sid =>
                    bindL (lookupSumInfo sid) $ \case
                      Just sinfo => if sinfo.isUnion then fallback else emitDirectSumCtor sid sinfo cName cArgs
                      Nothing => failE (refuse RefUnsupported fc ("missing sum info for sum#" ++ show sid) "report this issue")
                  _ => fallback
              Nothing => failE (refuse RefType fc ("constructor argument mismatch for certified sequence constructor " ++ show fullN)
                                  "check the constructor arguments and erased parameters")
          Right Nothing => lowerSumCtor
  where
    emitDirectSumCtor : Nat -> SumInfo -> Name -> List (Term vars) -> Core (Either FrontErr (UOpId, FnBuilder))
    emitDirectSumCtor sid sinfo physC physArgs =
      case find (\ci => ci.ctorName == physC && not ci.isImpossible) sinfo.ctors of
        Just ci => do
          Just fields <- pure (ctorFields ci physArgs)
            | Nothing => failE (refuse RefUnsupported fc ("constructor argument mismatch for " ++ show fullN)
                           "check the constructor arguments and erased parameters")
          bindL (lowerExprListH cb fc lenv fields b0) $ \(fUids, b1) => do
            Right (cUid, b2) <- pure (emitCon (fcToLoc fc) ci fUids b1) | Left err => failE err
            ignore (cb.cbRecordPureCon cUid fullN args lenv fUids expTy b2)
            ok (cUid, b2)
        Nothing => failE (refuse RefUnsupported fc ("constructor " ++ show physC ++ " unavailable in sum#" ++ show sid)
                            "check constructor declaration and type arguments")

    lowerSumCtor : Core (Either FrontErr (UOpId, FnBuilder))
    lowerSumCtor = if length args < arity then lowerPartialApp cb fc (DataCon tag arity) fullN arity args lenv expTy b0
                   else case expTy of
                     TSum sid =>
                       bindL (lookupSumInfo sid) $ \case
                         Nothing => failE (refuse RefUnsupported fc ("missing sum info for sum#" ++ show sid) "report this issue")
                         Just sinfo =>
                           if sinfo.isUnion
                             then do
                               defs <- get Ctxt
                               Just cdef <- lookupCtxtExact fullN defs.gamma
                                 | Nothing => failE (refuse RefUnsupported fc ("unknown constructor " ++ show fullN) "check constructor declaration")
                               bindL (partitionCallArgs fc arity cdef.type args lenv) $ \(_, _, result) =>
                                 bindL (lowerTypeTerm fc result) $ \innerTy =>
                                   case (innerTy, unionMember innerTy sinfo) of
                                     (TSum _, Just uci) =>
                                       bindL (lowerNamedCon cb fc fullN kind origin tag arity args lenv innerTy b0) $ \(innerU, b1) =>
                                         pure (emitCon (fcToLoc fc) uci [innerU] b1)
                                     _ => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " returns " ++ show innerTy ++ " outside union sum#" ++ show sid)
                                                  "ensure the constructor has a concrete result type")
                             else emitDirectSumCtor sid sinfo fullN args
                     TUnit => do
                       defs <- get Ctxt
                       case !(lookupCtxtExact fullN defs.gamma) of
                         Just cdef =>
                           bindL (partitionCallArgs fc arity cdef.type args lenv) $ \(_, rtTerms, _) =>
                           bindL (lowerRtArgList cb fc rtTerms b0) $ \(_, b1) =>
                             ok (emitConst CUnit b1)
                         Nothing => failE (refuse RefUnsupported fc ("unknown constructor " ++ show fullN)
                                              "import its declaration so every live argument can be evaluated")
                     _     => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " has non-sum expected type " ++ show expTy)
                                       "ensure constructor applications have concrete algebraic data types")

-- Removing the token from the representation still schedules the
-- expression that produces it, including when the payload is unused.
total
0 receiptOrder : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                 {auto ls : Ref LSt LowerState} ->
                 (cb : LowerCallbacks) -> (fc : FC) -> (name : Name) ->
                 (0 isReceipt : classifyDataCon name = Just DCMkIORes) -> (tag : Int) -> (arity : Nat) ->
                 (a, value, world : Term vs) -> (env : LocalEnv vs) -> (ty : Ty) -> (b : FnBuilder) ->
                 lowerNamedCon cb fc name (Just DCMkIORes) isReceipt tag arity [a, value, world] env ty b =
                 lowerWithIOVect cb fc env [(value,ty)] [world] ty (\xs, done => Right (head xs, done)) b
receiptOrder _ _ _ _ _ _ _ _ _ _ _ _ = Refl

public export
lowerDataCon : LowerCallbacks -> FC -> Name -> Int -> Nat -> List (Term vars) -> LocalEnv vars ->
               Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerDataCon cb fc dconName tag arity args lenv expTy b0 = do
  fullN <- toFullNames dconName
  lowerNamedCon cb fc fullN (classifyDataCon fullN) Refl tag arity args lenv expTy b0


-- Evaluate the declared operand even when the result is discarded.
-- Additional actuals apply only to the computed result, in source order.
suppliedResult : LowerCallbacks -> FC -> LocalEnv vars ->
                 (Term vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)) ->
                 Term vars -> Term vars -> List (Term vars) -> Ty -> FnBuilder ->
                 LowerM (UOpId, FnBuilder)
suppliedResult cb fc lenv evaluate tyTm value extra expTy b0 =
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \source =>
  bindL (evaluate value source b0) $ \(u, paid) =>
  bindL (applyClosureArgs cb fc lenv u source extra paid) $ \(v, ty, done) =>
    coerceUnionVal fc v ty expTy done

lowerPrimApp : LowerCallbacks -> FC -> Name -> {arity : Nat} -> PrimFn arity -> List (Term vars) ->
               LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerPrimApp cb fc fullN {arity} pfn args lenv expTy b0 = case pfn of
  BelieveMe => do
    st <- get LSt
    if isUserSite st.userMods st.activeFn.inUserCode fc || st.activeFn.inDecEqCore
      then failE (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset" "remove believe_me from the program")
      else case args of
        sourceTm :: _ :: value :: extra =>
          suppliedResult cb fc lenv (cb.cbLowerExpr fc lenv) sourceTm value extra expTy b0
        _ => lowerPartialApp cb fc Func fullN arity args lenv expTy b0
  Crash => failE (refuse RefUnsupported fc "prim__crash in non-tail position" "place prim__crash in tail position")
  _ => if length args < arity
         then lowerPartialApp cb fc Func fullN arity args lenv expTy b0
         else bindL (lowerExprListH cb fc lenv (zip args (primArgTys pfn)) b0) $ \(aUids, b1) =>
                bindL (pure (lowerPrimValue fc pfn aUids b1)) $ \(u, b2) =>
                bindL (pure (operandTy (fcToLoc fc) b2 u)) $ \ty =>
                  coerceUnionVal fc u ty expTy b2

-- The checker remembers which TTC actually supplied a module. A package
-- earlier on the search path can declare the same name and telescope.
export total
rustBuildDir : String -> String -> String
rustBuildDir build digest = build </> "rust" </> digest

rustOrigin : {auto c : Ref Ctxt Defs} -> GlobalDef -> RustLeaf -> Core Bool
rustOrigin def leaf = do
  let NS ns (UN (Basic prim)) = def.fullname | _ => pure False
  let MkFC (PhysicalIdrSrc source) _ _ = def.location | _ => pure False
  True <- pure (nsAsModuleIdent ns == source) | False => pure False
  Right (MkCheckedFile (OnDisk _) (InPackage pkg) _) <- nsToPath def.location source
    | _ => pure False
  dirs <- getDirs
  pure (pkg.dir == (rustBuildDir dirs.build_dir leaf.contractDigest </> "ttc") &&
        leaf.primitive == pkg.name ++ ".Internal.Native." ++ prim.text)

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

-- Only bypass construction of a fresh primitive closure when exactly
-- its linear World remains. No already executed result qualifies.
export
primitiveAction : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  Name -> Nat -> Core Bool
primitiveAction name count = do
  let NS ns (UN (Basic _)) = name | _ => pure False
  defs <- get Ctxt
  Just def <- lookupCtxtExact name defs.gamma | _ => pure False
  let MkFC (PhysicalIdrSrc source) _ _ = def.location | _ => pure False
  st <- get LSt
  True <- pure (nsAsModuleIdent ns == source && not (isUserFC st.userMods def.location)
                && !(toFullNames def.fullname) == name) | _ => pure False
  remaining count def.type
  where
    remaining : Nat -> ClosedTerm -> Core Bool
    remaining Z ty = isJust <$> ioResult IntType [] ty
    remaining (S k) ty = do
      Bind _ _ (Pi {}) cod <- normaliseHead ty | _ => pure False
      Just rest <- pure (shrink cod (Drop Refl)) | _ => pure False
      remaining k rest

ioSignature : {auto c : Ref Ctxt Defs} -> PrimType -> List Ty -> Ty -> ClosedTerm -> Core Bool
ioSignature word tys ret raw = do
  Just inner <- ioResult word tys raw | Nothing => pure False
  ioType word ret inner

-- Never adapt an arbitrary action by its type. Only a direct primitive
-- application under the checked coercion wrapper can end in EXIT.
exitOperand : {auto c : Ref Ctxt Defs} -> Name -> LocalEnv vars -> List (Term vars) ->
              Core (Maybe (FC, Name, Term vars))
exitOperand fn env [target, source, App loc (Ref _ Func prim) code] = do
  name <- toFullNames prim
  Just (FnHook HookExit) <- pure (classifyKnownFn name) | _ => pure Nothing
  defs <- get Ctxt
  Just def <- lookupCtxtExact name defs.gamma | Nothing => pure Nothing
  let ForeignDef _ _ = def.definition | _ => pure Nothing
  True <- ioSignature IntType [ti64] TUnit def.type | _ => pure Nothing
  True <- ioSignature IntType [] TUnit (substStaticEnv env source) | _ => pure Nothing
  Just _ <- ioResult IntType [] (substStaticEnv env target) | _ => pure Nothing
  Just wrapper <- lookupCtxtExact fn defs.gamma | Nothing => pure Nothing
  let PMDef _ [_,_,_] body = wrapper.definition | _ => pure Nothing
  walkTree body $ \leaf, tree => case tree of
    STerm _ rhs => do
      let (Ref _ Func p, [Local _ _ 1 _, Local _ _ 0 _, Local _ _ 2 _]) = unwindApp !(leafTerm leaf rhs)
        | _ => pure Nothing
      Just (Builtin BelieveMe) <- lookupDefExact !(toFullNames p) defs.gamma | _ => pure Nothing
      pure (Just (loc, name, code))
    _ => pure Nothing
exitOperand _ _ _ = pure Nothing

-- A prefix view can be shorter than the allocation. Pass precisely the
-- witnessed extent after checking the empty range at that offset.
rustArgs : Loc -> List Ty -> List UOpId -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
rustArgs loc (TBuffer :: TInt W64 Signed :: ts) (buf :: n :: us) b = do
  (checked, b2) <- if establishedPrefix b buf n then Right (n, b)
                     else let (zero, b1) = emitConst (CBits W64 Signed 0) b in
                            bufCheckRange loc buf n zero b1
  (tail, b3) <- rustArgs loc ts us b2
  Right (buf :: checked :: tail, b3)
rustArgs loc (TBuffer :: _) _ _ =
  Left (ErrDiag (MkDiag RefForeign "missing Rust buffer extent" loc "supply a buffer followed by its Int64 length"))
rustArgs loc (_ :: ts) (u :: us) b = do
  (tail, b1) <- rustArgs loc ts us b
  Right (u :: tail, b1)
rustArgs _ [] [] b = Right ([], b)
rustArgs loc _ _ _ =
  Left (ErrDiag (MkDiag RefForeign "unexpected Rust operand count" loc "use the declared import arity"))

export
lowerRust : LowerCallbacks -> FC -> GlobalDef -> List (Term vars) -> LocalEnv vars ->
            Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerRust cb fc decl args lenv expTy b = do
  st <- get LSt
  let name = show decl.fullname
  Just leaf <- pure (resolvePrimitive st.rustImports name)
    | Nothing => failE (refuse RefForeign fc ("extern function " ++ name ++ " is forbidden")
                          "use a generated Rust import with --rust-package")
  True <- rustOrigin decl leaf
    | False => failE (refuse RefForeign fc ("Rust binding origin mismatch for " ++ name)
                        "import the generated module from the selected Rust package")
  let types = leaf.operands
      result = leaf.result
      n = length types
      mismatch = failE (refuse RefForeign fc ("Rust signature mismatch for " ++ name)
                           "use the generated primitive at its declared type and arity")
  let ExternDef arity = decl.definition | _ => mismatch
  True <- pure (arity == S n) | False => mismatch
  True <- ioSignature Int64Type types result decl.type | False => mismatch
  let Saturated typed extra _ _ = supplied types args
    | PartialArgs _ => lowerPartialApp cb fc Func decl.fullname n args lenv expTy b
  let loc = crashLoc st fc
      emit = \us, builder => do
        (actual, next) <- rustArgs loc types us builder
        emitImport loc st.rustImports leaf actual next
  -- A PrimIO value captures its arguments now and invokes the leaf
  -- inside the action. A supplied World is evaluated last, even though
  -- the calling convention omits its representation.
  case (extra, expTy) of
    ([], TClosure cid) => bindL (requireClosHandle fc cid) $ \h =>
      if h.closBinder == RuntimeBinder TUnit Owned && h.retTy == result
        then lowerWithIOVect cb fc lenv typed extra expTy (emit . toList) b
        else mismatch
    ([_], _) => if expTy == result then lowerWithIOVect cb fc lenv typed extra expTy (emit . toList) b else mismatch
    _ => mismatch

-- Only declared runtime services can cross this boundary. Any other
-- same-named Idris function remains an ordinary definition.
export
lowerForeign : LowerCallbacks -> FC -> Name -> List String -> ClosedTerm -> List (Term vars) ->
               LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerForeign cb fc name conventions decl args lenv expTy b = do
  let Just sym = service name | _ => forbidden
  let abi = builtinExtSym sym
  let tys = map fst abi.params
  if elem ("idris-llvm:" ++ abi.name) conventions && !(ioSignature IntType tys abi.ret decl)
    then lowerExternalHook cb fc (HookDirectRt sym) name args lenv expTy b
    else forbidden
  where
    service : Name -> Maybe BuiltinSym
    service n = case splitLeaf n of
      Just ([p, c], leaf) =>
        if c.text == "Concurrent" && p.text == "Process"
          then case leaf.text of
            "prim__grant" => Just SymIoGrant
            "prim__jobs"  => Just SymIoJobs
            _ => Nothing
          else Nothing
      Just ([m, p, c], leaf) =>
        if c.text == "Hash" && p.text == "KT128" && m.text == "Internal"
          then case leaf.text of
            "prim__kt128Init"     => Just SymKt128Init
            "prim__kt128Update"   => Just SymKt128Update
            "prim__kt128Finalize" => Just SymKt128Finalize
            "prim__kt128Oneshot"  => Just SymKt128Oneshot
            _ => Nothing
          else Nothing
      _ => Nothing

    forbidden : Core (Either FrontErr (UOpId, FnBuilder))
    forbidden = failE (refuse RefForeign fc ("foreign function " ++ show name ++ " is forbidden")
                          "replace %foreign calls with pure Idris or supported runtime primitives")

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

public export
data PeeledCall : Scope -> Type where
  PeelNone : PeeledCall vars
  PeelTerm : Term vars -> PeeledCall vars
  PeelExec : List (Term vars) -> Term vars -> Term vars -> List (Term vars) -> PeeledCall vars

||| Shared call-site boundary peel for certified sequence carrier identities,
||| single-argument IO unwraps, and unit-state `IOExec` unwraps.
public export
peelCallAction : FC -> Name -> List (Term vars) -> LocalEnv vars -> LowerM (PeeledCall vars)
peelCallAction fc fullN args lenv =
  let peelAt : Nat -> Nat -> Core (Either FrontErr (PeeledCall vars))
      peelAt ar idx =
        if length args < ar then ok PeelNone
        else let (uArgs, extraU) = splitAt ar args in
             ok (maybe PeelNone (\t => PeelTerm (foldl (\acc, a => App fc acc a) t extraU)) (getAt idx uArgs))
  in case !(tryCarrierIdentityCall fullN) of
    Left rej => failE (refuseSequenceRep fc rej)
    Right (Just (idAr, scIdx)) => peelAt idAr scIdx
    Right Nothing => case !(lookupIOUnwrapFn fullN) of
      Just (IOUnwrap uAr idx mUnitP) =>
        if length args >= uAr && !(condHoldsForFnArgs mUnitP lenv args) then peelAt uAr idx else ok PeelNone
      Just (IOExec uAr actIdx stIdx mUnitP) =>
        if length args >= uAr && !(condHoldsForFnArgs mUnitP lenv args)
          then let (uArgs, extraU) = splitAt uAr args in
               ok (case (getAt actIdx uArgs, getAt stIdx uArgs) of
                     (Just actTm, Just stTm) => PeelExec uArgs actTm stTm extraU
                     _ => PeelNone)
          else ok PeelNone
      Nothing => ok PeelNone

export
unfoldStaticBind : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   FC -> GlobalDef -> List RtArg -> List (Term vars) -> List (Term vars) -> LocalEnv vars ->
                   Core (Maybe (Term vars, Maybe (Name, List (Term vars))))
unfoldStaticBind fc gdef rtTerms callArgs extraArgs lenv = do
  Just unfolded <- tryUnfoldStaticApp gdef rtTerms callArgs lenv | Nothing => pure Nothing
  let ordTm = foldl (\acc, a => App fc acc a) (weakenClosed lenv unfolded) extraArgs
  case (extraArgs, directBindHead unfolded) of
    ([act, k], Just (n, preArgs)) => do
      bindN <- toFullNames n
      pure (Just (ordTm, Just (bindN, map (weakenClosed lenv) preArgs ++ [act, k])))
    _ => pure (Just (ordTm, Nothing))

public export
lowerFuncApp : LowerCallbacks -> FC -> FC -> Name -> List (Term vars) -> LocalEnv vars -> Ty ->
               FnBuilder -> LowerM (UOpId, FnBuilder)
lowerFuncApp cb callFc refFc fnName args lenv expTy b0 = do
  fullN <- toFullNames fnName
  st <- get LSt
  let userLoc = pickCallFc st callFc refFc
      fc      = if refFc == EmptyFC then callFc else refFc
  case classifyKnownFn fullN of
    -- A trusted wrapper is an ordinary definition. Its result can be a
    -- function, and the last actual can belong to that returned function.
    Just FnCoercion =>
      if isUserSite st.userMods st.activeFn.inUserCode fc || st.activeFn.inDecEqCore
        then failE (refuse RefEscapeHatch fc ("escape hatch " ++ show fullN ++ " is forbidden in the strict subset")
                      "remove unchecked casts and linearity overrides")
        else case (expTy, !(exitOperand fullN lenv args)) of
          (TClosure _, Just (loc, name, code)) => lowerExternalHook cb loc HookExit name [code] lenv expTy b0
          _ => dispatchRegular fullN fc
    Just FnAssertion =>
      if isUserSite st.userMods st.activeFn.inUserCode fc
        then failE (refuse RefEscapeHatch fc (show fullN ++ " is forbidden in user code")
                      ("prove termination structurally instead of using " ++ show fullN))
        else dispatchRegular fullN fc
    Just FnUnsafePerformIO =>
      if isUserSite st.userMods st.activeFn.inUserCode fc
        then failE (refuse RefLibrary fc "PrimIO.unsafePerformIO is forbidden in the strict subset"
                      "keep IO actions inside IO instead of escaping with unsafePerformIO")
        else case args of
          tyTm :: act :: extra =>
            suppliedResult cb fc lenv (cb.cbLowerExecIO fc lenv) tyTm act extra expTy b0
          _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
    Just (FnControl CtrlFromPrim) =>
      case args of
        [_, fnTm] => cb.cbLowerExpr fc lenv fnTm expTy b0
        _ => dispatchRegular fullN userLoc
    Just (FnControl CtrlToPrim) =>
      case args of
        tyTm :: act :: worldTm :: extra =>
          bindL (cb.cbLowerExpr fc lenv worldTm TUnit b0) $ \(_, b1) =>
            suppliedResult cb fc lenv (cb.cbLowerExecIO fc lenv) tyTm act extra expTy b1
        _ => dispatchRegular fullN userLoc
    Just (FnControl CtrlIOBind) =>
      case (args, expTy) of
        ([_, _, _, _], TClosure cid) =>
          bindL (cb.cbLowerInlineIO userLoc lenv fullN args cid b0) $ \case
            Just res => ok res
            Nothing  => dispatchRegular fullN userLoc
        _ => dispatchRegular fullN userLoc
    Just (FnHook hook) => lowerExternalHook cb userLoc hook fullN args lenv expTy b0
    Just (FnDecEq dk)  => bindL (tryLowerNatDecEq cb userLoc dk fullN args lenv expTy b0) $ \case
                            Just r  => ok r
                            Nothing => dispatchRegular fullN userLoc
    _ => dispatchRegular fullN userLoc
  where
    dispatchRegular : Name -> FC -> Core (Either FrontErr (UOpId, FnBuilder))
    dispatchRegular fullN fc = do
      defs <- get Ctxt
      Just gdef <- lookupCtxtExact fullN defs.gamma
        | Nothing => failE (refuse RefUnsupported fc ("undefined symbol " ++ show fullN) "ensure symbol is defined and imported")
      case gdef.definition of
        Builtin pfn    => lowerPrimApp cb fc fullN pfn args lenv expTy b0
        ForeignDef _ cs => lowerForeign cb fc fullN cs gdef.type args lenv expTy b0
        ExternDef _    => lowerRust cb fc gdef args lenv expTy b0
        PMDef _ pmArgs _ =>
          bindL (peelCallAction fc fullN args lenv) $ \case
            PeelTerm unwrapped => cb.cbLowerExpr fc lenv unwrapped expTy b0
            PeelExec uArgs actTm stTm extraU => do
              stInert <- inertValue lenv stTm
              if stInert
                then case !(retTypeOfCall gdef.type uArgs lenv >>= maybe (pure Nothing) extractUnitReceiptVal) of
                       Just innerClosed =>
                         bindL (cb.cbLowerExpr fc lenv stTm TUnit b0) $ \(_, b1) =>
                           suppliedResult cb fc lenv (cb.cbLowerExecIO fc lenv) (weakenClosed lenv innerClosed) actTm extraU expTy b1
                       Nothing => dispatchPm gdef pmArgs
                else dispatchPm gdef pmArgs
            PeelNone => dispatchPm gdef pmArgs
        _ => failE (refuse RefUnsupported fc ("cannot invoke definition " ++ show fullN)
                      "ensure callee is a defined function or constructor")
      where
        dispatchPm : GlobalDef -> Scope -> Core (Either FrontErr (UOpId, FnBuilder))
        dispatchPm gdef pmArgs =
          let ar = length pmArgs in
          if length args < ar
            then lowerPartialApp cb fc Func fullN ar args lenv expTy b0
            else
              let (callArgs, extraArgs) = splitAt ar args
                  rwTargetTy : RewriteKind -> ClosedTerm -> ClosedTerm
                  rwTargetTy RwImpl    fallback = case callArgs of (_ :: xTm :: _ :: pTm :: _ :: _ :: _) => App fc (substStaticEnv lenv pTm) (substStaticEnv lenv xTm); _ => fallback
                  rwTargetTy RwReplace fallback = case callArgs of (_ :: _ :: yTm :: pTm :: _ :: _ :: _) => App fc (substStaticEnv lenv pTm) (substStaticEnv lenv yTm); _ => fallback
                  applyAndCoerce : UOpId -> Ty -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))
                  applyAndCoerce u ty b =
                    if isNil extraArgs then coerceUnionVal fc u ty expTy b
                    else bindL (applyClosureArgs cb fc lenv u ty extraArgs b) $ \(appU, appTy, b') => coerceUnionVal fc appU appTy expTy b'
                  callMono : Maybe RewriteKind -> List StaticArg -> List RtArg -> ClosedTerm -> Core (Either FrontErr (UOpId, FnBuilder))
                  callMono mUntrustedRw sArgs rtTerms retT =
                    bindL (cb.cbEnsureFn fc fullN sArgs lenv callArgs) $ \fnInfo =>
                    bindL (lowerRtArgList cb fc rtTerms b0) $ \(aUids, raw) => do
                      b1 <- case mUntrustedRw of
                              Just _ => do
                                st <- get LSt
                                pure (if fnInfo.retTy /= TBig && isUserFC st.userMods fc
                                        then rememberResult (Transport (fcToLoc fc)) raw else raw)
                              Nothing => noteTransport gdef callArgs lenv raw
                      let emitRegular : Core (Either FrontErr (UOpId, FnBuilder))
                          emitRegular = do
                            Right (resUid, b2) <- pure (emitCall (fcToLoc fc) fnInfo aUids b1) | Left err => failE err
                            when (isNothing mUntrustedRw) $
                              ignore (cb.cbRecordPureCall resUid fullN callArgs sArgs lenv aUids fnInfo.retTy b2)
                            let checked = case mUntrustedRw of
                                            Just rwK => emitUntrustedFinCheck fc resUid (rwTargetTy rwK retT) fnInfo.retTy b2
                                            Nothing  => ok (resUid, b2)
                            bindL checked $ \(chkUid, b3) => applyAndCoerce chkUid fnInfo.retTy b3
                      if isNil extraArgs && isNothing mUntrustedRw
                        then bindL (cb.cbTryRewriteExpr fc fullN callArgs sArgs lenv aUids fnInfo.retTy b1) $ \case
                               Just (rwUid, b2) => coerceUnionVal fc rwUid fnInfo.retTy expTy b2
                               Nothing          => emitRegular
                        else emitRegular
                  regular : Core (Either FrontErr (UOpId, FnBuilder))
                  regular = do
                    mUntrustedRw <- checkUntrustedPremise fullN gdef callArgs lenv
                    case (rewriteKind fullN, callArgs) of
                      (Just rwK, [_, xTm, yTm, pTm, _, valTm]) => do
                        let pCl = substStaticEnv lenv pTm; xCl = substStaticEnv lenv xTm; yCl = substStaticEnv lenv yTm
                            (srcTyTm, dstTyTm) = case rwK of RwImpl => (App fc pCl yCl, App fc pCl xCl); RwReplace => (App fc pCl xCl, App fc pCl yCl)
                        bindL (lowerTypeTerm fc srcTyTm) $ \srcTy =>
                          bindL (lowerTypeTerm fc dstTyTm) $ \dstTy => do
                            mDstFin <- extractFinBound dstTyTm
                            let untrusted = isJust mUntrustedRw
                            if srcTy == dstTy && not (untrusted && mDstFin == Just 0)
                              then bindL (partitionCallArgs {target=if isNil extraArgs then Just gdef else Nothing} fc ar gdef.type callArgs lenv) $ \(sArgs, rtTerms, retT) =>
                                     callMono mUntrustedRw sArgs rtTerms retT
                              else bindL (cb.cbLowerExpr fc lenv valTm srcTy b0) $ \(valUid, b1) =>
                                     bindL (coerceTransport fc untrusted valUid srcTyTm srcTy dstTyTm dstTy b1) $ \(trUid, b2) =>
                                       applyAndCoerce trUid dstTy b2
                      _ =>
                        bindL (partitionCallArgs {target=if isNil extraArgs then Just gdef else Nothing} fc ar gdef.type callArgs lenv) $ \(sArgs, rtTerms, retT) =>
                          if not (isNil extraArgs)
                            then case !(unfoldStaticBind fc gdef rtTerms callArgs extraArgs lenv) of
                                   Just (ordTm, mBind) =>
                                     let ordinary = cb.cbLowerExpr fc lenv ordTm expTy b0 in
                                     case (mBind, expTy) of
                                       (Just (bindN, allArgs), TClosure cid) =>
                                         bindL (cb.cbLowerInlineIO fc lenv bindN allArgs cid b0) $ \case
                                           Just res => ok res; Nothing => ordinary
                                       _ => ordinary
                                   Nothing => callMono mUntrustedRw sArgs rtTerms retT
                            else callMono mUntrustedRw sArgs rtTerms retT
              in case (isNil extraArgs && isNothing (rewriteKind fullN), expTy) of
                   (True, TClosure cid) =>
                     bindL (cb.cbLowerInlineIO fc lenv fullN callArgs cid b0) $ \case
                       Just res => ok res
                       Nothing  => regular
                   _ => regular
