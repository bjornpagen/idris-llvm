-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| CaseTree lowering: compile-time static dispatch, erased matches, Nat/IORes/IO
||| special cases, and runtime `OpSwitch` lowering.
module Front.Lower.Case

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Normalise
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.Value
import Data.List
import Data.Maybe
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Call
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.Hooks.Strings
import Front.Lower.Refine
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import System.File
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

cmpEqZero : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
cmpEqZero loc cmp32 b0 =
  let (z32, b1) = emitConst (CBits W32 Signed 0) b0 in emitPrimAlu loc AluEq TBool [cmp32, z32] b1

-- Align source arguments with the actual declaration before binding a
-- pattern. A shorter alternative may omit only leading erased positions.
constructorFields : {auto c : Ref Ctxt Defs} -> Name -> Int -> Nat -> Nat ->
                    List a -> Core (Maybe (List (Bool, a)))
constructorFields name tag ar binders args = do
  defs <- get Ctxt
  Just def <- lookupCtxtExact name defs.gamma | _ => pure Nothing
  DCon actual size _ <- pure def.definition | _ => pure Nothing
  True <- pure (tag == actual && ar == size && ar == length args && binders <= ar)
    | False => pure Nothing
  Just fields <- pure (align def.type args) | _ => pure Nothing
  let (skipped, taken) = splitAt (minus ar binders) fields
  pure (if all Builtin.fst skipped then Just taken else Nothing)
  where
    align : Term vs -> List a -> Maybe (List (Bool, a))
    align _ [] = Just []
    align (Bind _ _ (Pi _ rig _ _) sc) (x :: xs) = ((isErased rig, x) ::) <$> align sc xs
    align _ _ = Nothing

-- Closed live fields retain their source, including the unevaluated
-- bodies of functions. Only erased fields are indices at projection.
storedField : {auto c : Ref Ctxt Defs} -> FC -> LocalEnv vs -> (Bool, Term vs) -> Core LocalVal
storedField _ env (True, arg) = pure (VStatic (substStaticEnv env arg))
storedField _ LNil (False, arg) = pure (VStaticCap arg [])
storedField fc env (False, arg) = do
  prepared <- prepareStatic env arg
  let (tm, caps) = abstractRuntimeLocals fc env prepared
  pure (VStaticCap tm caps)

total
0 closedProjection : {auto c : Ref Ctxt Defs} -> (fc : FC) -> (arg : ClosedTerm) ->
                     storedField fc LNil (False, arg) = pure (VStaticCap arg [])
closedProjection _ _ = Refl

bindCaseVars : FC -> String -> (cargs : Scope) -> List LocalVal -> LocalEnv vars ->
               LowerM (LocalEnv (Scope.addInner vars cargs))
bindCaseVars fc what cargs vals lenv =
  case prependLocalsExact cargs vals lenv of
    Just env => ok env
    Nothing  => failE (refuse RefType fc
                  ("case alternative " ++ what ++ " binds " ++ show (length cargs)
                   ++ " arguments but received " ++ show (length vals))
                  "check constructor pattern arity")


inFunction : {auto ls : Ref LSt LowerState} -> FnScope -> Core a -> Core a
inFunction current act = do
  prev <- activeFn <$> get LSt
  update LSt { activeFn := current }
  v <- act
  update LSt { activeFn := prev }
  pure v

pushExtraArgs : {0 vs : Scope} -> FC -> LocalEnv vs -> Term vs -> List LocalVal ->
                ({0 ws : Scope} -> LocalEnv ws -> Term ws -> r) -> r
pushExtraArgs _ env body [] k = k env body
pushExtraArgs fc env body (v :: rest) k =
  let nm = MN (known Kx) 0 in
  pushExtraArgs {vs = nm :: vs} fc (LCons {x = nm} v env)
    (App fc (weaken body) (Local fc Nothing 0 First)) rest k

mutual
  -- Erasure gives us no tag or literal to dispatch on. Only a unique
  -- surviving branch can determine a result, regardless of source order.
  lowerErasedCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                    Maybe Nat -> String -> Core (Term vars) -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM RegionEnd
  lowerErasedCase cb fc leaf lenv mIdx origin scrutTyAct alts tgt b0 =
    case candidates !(reachable alts) of
      [] => lowerTree cb fc leaf lenv Impossible tgt b0
      [ConCase cn _ cargs sc] => do
        st <- scrutTyAct
        fullC <- toFullNames cn
        bindL (refineEnvForCtor fc lenv st fullC [] b0) $ \case
          Nothing => lowerTree cb fc leaf lenv Impossible tgt b0
          Just (refEnv, _, _, _, b1) =>
            lowerTree cb fc leaf (prependErased cargs refEnv) sc tgt b1
      [DelayCase _ _ sc] => lowerTree cb fc leaf (LCons VErased (LCons VErased lenv)) sc tgt b0
      [ConstCase _ sc] => lowerTree cb fc leaf lenv sc tgt b0
      [DefaultCase sc] => lowerTree cb fc leaf lenv sc tgt b0
      _ => do
        st <- get LSt
        when st.traceLower $ do
          scrut <- scrutTyAct
          coreLift (ignore $ fPutStrLn stderr ("[trace] ambiguous erased case " ++ origin ++ maybe "" (\i => " index=" ++ show i) mIdx
                   ++ " type=" ++ show (substStaticEnv lenv scrut) ++ " at " ++ show fc))
        failE (refuse RefUnsupported fc "case on an erased value has multiple live alternatives"
                       "keep the scrutinee at runtime or make the result independent of it")
    where
      -- An overlapping catch-all can survive case compilation even when
      -- the preceding arm covers the entire declared constructor family.
      reachable : List (CaseAlt' t vars) -> Core (List (CaseAlt' t vars))
      reachable both@[arm@(ConCase cn _ _ _), DefaultCase _] = do
        ty <- normaliseHead (substStaticEnv lenv !scrutTyAct)
        let (Ref _ (TyCon _) tn, args) = unwindApp ty | _ => pure both
        defs <- get Ctxt
        Just (TCon ar _ _ fl _ (Just [only]) _) <- lookupDefExact tn defs.gamma
          | _ => pure both
        fullC <- toFullNames cn
        sole <- toFullNames only
        pure (if not fl.external && ar == length args && fullC == sole then [arm] else both)
      reachable xs = pure xs

      isLiveTree : {0 vs : Scope} -> CaseTree' t vs -> Bool
      isLiveTree Unmatched  = False
      isLiveTree Impossible = False
      isLiveTree _          = True
      isLiveAlt : CaseAlt' t vars -> Bool
      isLiveAlt (ConCase _ _ _ sc) = isLiveTree sc
      isLiveAlt (DelayCase _ _ sc) = isLiveTree sc
      isLiveAlt (ConstCase _ sc)   = isLiveTree sc
      isLiveAlt (DefaultCase sc)   = isLiveTree sc

      -- Keep the failure kind when the family already determines the arm.
      candidates : List (CaseAlt' t vars) -> List (CaseAlt' t vars)
      candidates [arm] = [arm]
      candidates xs = filter isLiveAlt xs

  lowerStaticCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                    NF [] -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM RegionEnd
  lowerStaticCase cb fc leaf lenv val alts tgt b0 = go val alts
    where
      go : NF [] -> List (CaseAlt' t vars) -> Core (Either FrontErr RegionEnd)
      go _ [] = ok (CrashAt CrashNoClauseMatched (fcToLoc fc), b0)
      go v (alt :: rest) =
        case !(matchStaticAlt fc v alt) of
          Nothing   => go v rest
          Just vals => case alt of
            DefaultCase sc    => lowerTree cb fc leaf lenv sc tgt b0
            ConstCase _ sc    => lowerTree cb fc leaf lenv sc tgt b0
            ConCase cn _ cs sc =>
              bindL (bindCaseVars fc (show cn) cs vals lenv) $ \env' =>
                lowerTree cb fc leaf env' sc tgt b0
            DelayCase _ _ sc  =>
              let env' = case vals of [qTy, qArg] => LCons qTy (LCons qArg lenv); _ => LCons VErased (LCons VErased lenv)
              in lowerTree cb fc leaf env' sc tgt b0

  buildDefaultArm : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                    Maybe (CaseTree' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM (RegionId, FnBuilder)
  buildDefaultArm cb fc leaf lenv mDef tgt b0 =
    let b1 = enterArm b0 in
    case mDef of
      Just defTree => bindL (lowerTree cb fc leaf lenv defTree tgt b1) (\end => finishSubRegionM end)
      Nothing      => bindL (emitUnmatchedCrash fc b1) (\end => finishSubRegionM end)

  lowerNatCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                 Maybe Nat -> UOpId -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> Maybe (CaseTree' t vars) ->
                 LowerTarget -> FnBuilder -> LowerM RegionEnd
  lowerNatCase cb fc leaf lenv mScrutIdx scrutUid mShell scrutTyTerm alts mDef tgt b0 = do
    mShName <- case mShell of
      Nothing => pure Nothing
      Just sh => case fst (unwindApp sh) of
        Ref _ (DataCon _ _) dn => Just <$> toFullNames dn
        _                      => pure Nothing
    let innerPredShell : Maybe ClosedTerm
        innerPredShell = case mShell of
          Nothing => Nothing
          Just sh => case reverse (snd (unwindApp sh)) of
            (a :: _) => case fst (unwindApp a) of Ref _ (DataCon _ _) _ => Just a; _ => Nothing
            []       => Nothing
    let (zBig, b1)  = emitConst (CBig 0) b0
    Right (ord32, b2) <- pure (emitBuiltin (fcToLoc fc) SymBigCmp [scrutUid, zBig] b1) | Left err => failE err
    Right (isZ, b3) <- pure (cmpEqZero (fcToLoc fc) ord32 b2) | Left err => failE err
    let b4 = enterArm b3
        zDead = maybe False (\n => case classifyDataCon n of Just DCS => True; Just DCFS => True; _ => False) mShName
        sDead = maybe False (\n => case classifyDataCon n of Just DCZ => True; Just DCFZ => True; _ => False) mShName
        deadArm : FnBuilder -> Core (Either FrontErr RegionEnd)
        deadArm bx = ok (CrashAt CrashPremiseFalse (fcToLoc fc), bx)
    bindL (if zDead then deadArm b4 else runBranch innerPredShell True alts b4) $ \zeroEnd =>
      bindL (finishSubRegionM zeroEnd) $ \(zRgn, b6) =>
        let b7 = enterArm b6 in
        bindL (if sDead then deadArm b7 else runBranch innerPredShell False alts b7) $ \succEnd =>
          bindL (finishSubRegionM succEnd) $ \(sRgn, b9) =>
            ok (BranchOn isZ [(1, zRgn)] sRgn, b9)
    where
      runBranch : Maybe ClosedTerm -> Bool -> List (CaseAlt' t vars) -> FnBuilder ->
                  Core (Either FrontErr RegionEnd)
      runBranch _ _ [] b = maybe (emitUnmatchedCrash fc b) (\def => lowerTree cb fc leaf lenv def tgt b) mDef
      runBranch mInnerSh isZero (ConCase cn ctag cargs sc :: rs) b = do
        fullC <- toFullNames cn
        let dc = classifyDataCon fullC
            enterCtor : Bool -> Maybe ClosedTerm -> List LocalVal -> FnBuilder -> Core (Either FrontErr RegionEnd)
            enterCtor False mRef vals bx = do
              let env0 = case (mScrutIdx, mRef) of
                           (Just sIdx, Just sh) => setLocalVal sIdx (VRefined scrutUid TBig sh) lenv
                           _ => lenv
              env1 <- if isJust mRef then refineFromEqWitnesses fc env0 else pure env0
              bindL (bindCaseVars fc (show fullC) cargs vals env1) $ \env' =>
                lowerTree cb fc leaf env' sc tgt bx
            enterCtor True mRef vals bx = bindL (refineEnvForCtor fc lenv scrutTyTerm fullC vals bx) $ \case
              Nothing                  => ok (CrashAt CrashPremiseFalse (fcToLoc fc), bx)
              Just (refEnv, vals', _, _, b') => do
                let env0 = case (mScrutIdx, mRef) of
                             (Just sIdx, Just sh) => setLocalVal sIdx (VRefined scrutUid TBig sh) refEnv
                             _ => refEnv
                env1 <- if isJust mRef then refineFromEqWitnesses fc env0 else pure env0
                bindL (bindCaseVars fc (show fullC) cargs vals' env1) $ \env' =>
                  lowerTree cb fc leaf env' sc tgt b'
        if isZero && (dc == Just DCZ || dc == Just DCFZ || ctag == 0)
          then let zShell = if dc == Just DCZ then Just (Ref fc (DataCon 0 0) fullC) else Nothing
               in enterCtor (dc == Just DCFZ) zShell (replicate (length cargs) VErased) b
          else if not isZero && (dc == Just DCS || dc == Just DCFS || ctag == 1)
            then bindL (pure (emitBuiltin (fcToLoc fc) SymBigPred [scrutUid] b)) $ \(predU, ba) =>
                   let predV = maybe (VRuntime predU TBig) (VRefined predU TBig) mInnerSh in
                   enterCtor (dc == Just DCFS) Nothing (replicate (minus (length cargs) 1) VErased ++ [predV]) ba
            else runBranch mInnerSh isZero rs b
      runBranch mInnerSh isZero (_ :: rs) b = runBranch mInnerSh isZero rs b

  lowerFinCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                 Maybe Nat -> UOpId -> Ty -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> Maybe (CaseTree' t vars) ->
                 LowerTarget -> FnBuilder -> LowerM RegionEnd
  lowerFinCase cb fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts mDef tgt b0 = do
    let loc = fcToLoc fc
    mShName <- case mShell of
      Nothing => pure Nothing
      Just sh => case fst (unwindApp sh) of
        Ref _ (DataCon _ _) dn => Just <$> toFullNames dn
        _                      => pure Nothing
    let innerPredShell : Maybe ClosedTerm
        innerPredShell = case mShell of
          Nothing => Nothing
          Just sh => case reverse (snd (unwindApp sh)) of
            (a :: _) => case fst (unwindApp a) of Ref _ (DataCon _ _) _ => Just a; _ => Nothing
            []       => Nothing
    Right (uVal, w, b1) <- pure (emitFinUnwrap loc scrutUid scrutTy b0) | Left err => failE err
    let scrutBound = fromMaybe 2 (finBoundOfTy scrutTy)
        predTy     = finTyForBound (scrutBound - 1)
        (zU, b2)   = emitConst (CBits w Unsigned 0) b1
    Right (isZ, b3) <- pure (emitPrimAlu loc AluEq TBool [uVal, zU] b2) | Left err => failE err
    let b4    = enterArm b3
        zDead = maybe False (\n => classifyDataCon n == Just DCFS) mShName
        sDead = maybe False (\n => classifyDataCon n == Just DCFZ) mShName
        deadArm : FnBuilder -> Core (Either FrontErr RegionEnd)
        deadArm bx = ok (CrashAt CrashPremiseFalse loc, bx)
    bindL (if zDead then deadArm b4 else runFinBranch uVal w predTy innerPredShell True alts b4) $ \zeroEnd =>
      bindL (finishSubRegionM zeroEnd) $ \(zRgn, b6) =>
        let b7 = enterArm b6 in
        bindL (if sDead then deadArm b7 else runFinBranch uVal w predTy innerPredShell False alts b7) $ \succEnd =>
          bindL (finishSubRegionM succEnd) $ \(sRgn, b9) =>
            ok (BranchOn isZ [(1, zRgn)] sRgn, b9)
    where
      runFinBranch : UOpId -> Width -> Ty -> Maybe ClosedTerm -> Bool -> List (CaseAlt' t vars) -> FnBuilder ->
                     Core (Either FrontErr RegionEnd)
      runFinBranch _ _ _ _ _ [] b = maybe (emitUnmatchedCrash fc b) (\def => lowerTree cb fc leaf lenv def tgt b) mDef
      runFinBranch uVal w predTy mInnerSh isZero (ConCase cn ctag cargs sc :: rs) b = do
        fullC <- toFullNames cn
        let dc = classifyDataCon fullC
            enterFinCtor : List LocalVal -> FnBuilder -> Core (Either FrontErr RegionEnd)
            enterFinCtor vals bx = bindL (refineEnvForCtor fc lenv scrutTyTerm fullC vals bx) $ \case
              Nothing => ok (CrashAt CrashPremiseFalse (fcToLoc fc), bx)
              Just (refEnv, vals', _, _, b') =>
                bindL (bindCaseVars fc (show fullC) cargs vals' refEnv) $ \env' =>
                  lowerTree cb fc leaf env' sc tgt b'
        if isZero && (dc == Just DCFZ || ctag == 0)
          then enterFinCtor (replicate (length cargs) VErased) b
          else if not isZero && (dc == Just DCFS || ctag == 1)
            then bindL (pure $ case predTy of
                   TUnit => Right (emitConst CUnit b)
                   _ => do
                     let loc = fcToLoc fc
                         (oneU, ba) = emitConst (CBits w Unsigned 1) b
                     (subU, bb) <- emitPrimAlu loc AluSub (TInt w Unsigned) [uVal, oneU] ba
                     emitFinWrap loc subU w predTy bb) $ \(predU, ba) =>
                   let predV = maybe (VRuntime predU predTy) (VRefined predU predTy) mInnerSh in
                   enterFinCtor (replicate (minus (length cargs) 1) VErased ++ [predV]) ba
            else runFinBranch uVal w predTy mInnerSh isZero rs b
      runFinBranch uVal w predTy mInnerSh isZero (_ :: rs) b = runFinBranch uVal w predTy mInnerSh isZero rs b

  lowerNonScrutConstCases : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                            UOpId -> Ty -> List (Constant, CaseTree' t vars) ->
                            Maybe (CaseTree' t vars) -> LowerTarget -> FnBuilder ->
                            LowerM RegionEnd
  lowerNonScrutConstCases cb fc leaf lenv _ _ [] mDef tgt b0 =
    maybe (emitUnmatchedCrash fc b0) (\def => lowerTree cb fc leaf lenv def tgt b0) mDef
  lowerNonScrutConstCases cb fc leaf lenv scrutUid scrutTy ((c, armTree) :: rest) mDef tgt b0 =
    case (scrutTy, c) of
      (TF64, Db _) => failE (refuse RefPrimitive fc "pattern matching on Double literals is not supported"
                               "compare Doubles with == or < instead of pattern matching")
      _ =>
        bindL (lowerConstant fc c b0) $ \(cUid, b1) =>
          let loc = fcToLoc fc
              compareWith = case scrutTy of
                TF64 => emitPrimAlu loc AluFEq TBool [scrutUid, cUid] b1
                TStr => emitBuiltin loc SymStrCmp [scrutUid, cUid] b1 >>= uncurry (cmpEqZero loc)
                TBig => emitBuiltin loc SymBigCmp [scrutUid, cUid] b1 >>= uncurry (cmpEqZero loc)
                _    => emitPrimAlu loc AluEq TBool [scrutUid, cUid] b1
          in bindL (pure compareWith) $ \(eqBool, b2) =>
          let b3 = enterArm b2
          in bindL (lowerTree cb fc leaf lenv armTree tgt b3) $ \matchEnd =>
             bindL (finishSubRegionM matchEnd) $ \(matchR, b5) =>
               let b6 = enterArm b5 in
               bindL (lowerNonScrutConstCases cb fc leaf lenv scrutUid scrutTy rest mDef tgt b6) $ \elseEnd =>
               bindL (finishSubRegionM elseEnd) $ \(elseR, b8) =>
                 ok (BranchOn eqBool [(1, matchR)] elseR, b8)

  lowerRuntimeCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                     Maybe Nat -> UOpId -> Ty -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                     LowerM RegionEnd
  lowerRuntimeCase cb fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts tgt b0 =
    case alts of
      [DefaultCase sc]   => lowerTree cb fc leaf lenv sc tgt b0
      [DelayCase _ _ sc] => do
        st <- get LSt
        Right (fUid, elemTy, b1) <- pure (emitMemoForce (crashLoc st fc) scrutUid b0) | Left err => failE err
        lowerTree cb fc leaf (LCons VErased (LCons (VRuntime fUid elemTy) lenv)) sc tgt b1
      (ConCase cn _ cargs sc :: _) => do
        fullC <- toFullNames cn
        let firstTyArg : Bool -> Core LocalVal
            firstTyArg False = pure VErased
            firstTyArg True  = do
              nt <- normaliseHead (substStaticEnv lenv scrutTyTerm)
              pure $ case snd (unwindApp nt) of (aTm :: _) => VStatic aTm; [] => VErased
        case classifyDataCon fullC of
          Just DCMkIORes => do
            aVal <- firstTyArg (length cargs == 3)
            let vals = case cargs of
                         [_, _, _] => [aVal, VRuntime scrutUid scrutTy, VErased]
                         [_, _]    => [VRuntime scrutUid scrutTy, VErased]
                         [_]       => [VRuntime scrutUid scrutTy]
                         _         => replicate (length cargs) VErased
            bindL (bindCaseVars fc (show fullC) cargs vals lenv) $ \env' =>
              lowerTree cb fc leaf env' sc tgt b0
          Just DCMkIO => do
            aVal <- firstTyArg (length cargs == 2)
            let vals = case cargs of
                         [_, _] => [aVal, VRuntime scrutUid scrutTy]
                         _      => replicate (minus (length cargs) 1) VErased ++ [VRuntime scrutUid scrutTy]
            bindL (bindCaseVars fc (show fullC) cargs vals lenv) $ \env' =>
              lowerTree cb fc leaf env' sc tgt b0
          _ => do
            mRec <- lookupReceiptCon fullC
            case mRec of
              Just rspec => do
                nt <- normaliseHead (substStaticEnv lenv scrutTyTerm)
                let (headTy, tyArgs) = unwindApp nt
                isMatchingTy <- case headTy of
                  Ref _ (TyCon _) tn => pure (!(toFullNames tn) == rspec.tyConName && length tyArgs == rspec.numParams)
                  _ => pure False
                if isMatchingTy && !(condHoldsForTyArgs rspec.tokenCond tyArgs)
                  then do
                    let fullVals = map (\pos =>
                          if pos == rspec.valIdx then VRuntime scrutUid scrutTy
                          else if pos == rspec.tokIdx then VErased
                          else case lookup pos rspec.paramBinds >>= flip getAt tyArgs of
                                 Just t  => VStatic t
                                 Nothing => VErased) [0 .. minus rspec.dconArity 1]
                        vals = drop (minus rspec.dconArity (length cargs)) fullVals
                    bindL (bindCaseVars fc (show fullC) cargs vals lenv) $ \env' =>
                      lowerTree cb fc leaf env' sc tgt b0
                  else dispatchByTy
              Nothing => case scrutTy of
                TClosure _ => case !(lookupIONewtypeCon fullC) of
                  Just spec => do
                    nt <- normaliseHead (substStaticEnv lenv scrutTyTerm)
                    let (headTy, tyArgs) = unwindApp nt
                        safeTyArgs = if length tyArgs == spec.numParams then tyArgs else []
                    okNewtype <- case spec.tokenCond of
                      TokAlwaysUnit => pure True
                      TokParamUnit _ _ => case headTy of
                        Ref _ (TyCon _) tn =>
                          if !(toFullNames tn) == spec.tyConName && length tyArgs == spec.numParams
                            then condHoldsForTyArgs spec.tokenCond tyArgs
                            else pure False
                        _ => pure False
                    if okNewtype
                      then do
                        let fullVals = map (\pos =>
                              if pos == spec.fieldIdx then VRuntime scrutUid scrutTy
                              else case lookup pos spec.paramBinds >>= flip getAt safeTyArgs of
                                     Just t  => VStatic t
                                     Nothing => VErased) [0 .. spec.numParams]
                            vals = drop (minus (S spec.numParams) (length cargs)) fullVals
                        bindL (bindCaseVars fc (show fullC) cargs vals lenv) $ \env' =>
                          lowerTree cb fc leaf env' sc tgt b0
                      else dispatchByTy
                  Nothing => dispatchByTy
                _ => dispatchByTy
      _ => dispatchByTy
    where
      mDef : Maybe (CaseTree' t vars)
      mDef = findDefault alts

      boolKey : Maybe KnownDataCon -> Maybe Integer
      boolKey (Just DCFalse) = Just 0
      boolKey (Just DCTrue) = Just 1
      boolKey _ = Nothing

      lowerBoolArms : Maybe Integer -> List Integer -> List (CaseAlt' t vars) -> FnBuilder ->
                      Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerBoolArms _ _ [] b = ok ([], b)
      lowerBoolArms knownKey seen (ConCase cn tag cargs sc :: rs) b = do
        fullC <- toFullNames cn
        let Just key = boolKey (classifyDataCon fullC)
          | Nothing => failE (refuse RefUnsupported fc ("unexpected Bool constructor " ++ show fullC)
                                "match on False and True")
        if elem key seen then lowerBoolArms knownKey seen rs b
          else do
               let ba = enterArm b
                   val = VRefined scrutUid TBool (Ref fc (DataCon tag 0) fullC)
                   refEnv0 = maybe lenv (\i => setLocalVal i val lenv) mScrutIdx
               refEnv <- refineFromEqWitnesses fc refEnv0
               let innerEnv = prependErased cargs refEnv
                   branch = if maybe False (/= key) knownKey then Impossible else sc
               bindL (lowerTree cb fc leaf innerEnv branch tgt ba) $ \term =>
                 bindL (finishSubRegionM term) $ \(armR, bc) =>
                   bindL (lowerBoolArms knownKey (key :: seen) rs bc) $ \(rest, bd) =>
                     ok ((key, armR) :: rest, bd)
      lowerBoolArms knownKey seen (_ :: rs) b = lowerBoolArms knownKey seen rs b

      shellCtorName : Core (Maybe Name)
      shellCtorName = case mShell of
        Nothing => pure Nothing
        Just sh => case fst (unwindApp sh) of
          Ref _ (DataCon _ _) dn => Just <$> toFullNames dn
          _                      => pure Nothing

      -- Single-source constructor arm lowering: ties constructor ID, impossibility,
      -- erased positions, field projections, alternative arity, scrutinee refinement,
      -- and witness inhabitation to the selected `CtorInfo` inside its lexical boundary.
      lowerCtorArm : CtorInfo -> Maybe Name -> (cargs : Scope) ->
                     CaseTree' t (Scope.addInner vars cargs) -> FnBuilder -> Core (Either FrontErr RegionEnd)
      lowerCtorArm ci mShName cargs sc ba =
        if ci.isImpossible
          then ok (CrashAt CrashNoClauseMatched (fcToLoc fc), ba)
        else if maybe False (/= ci.ctorName) mShName
          then ok (CrashAt CrashPremiseFalse (fcToLoc fc), ba)
        else bindL (pure (bindConFields fc ci scrutUid ba)) $ \(fVals, bb) =>
            bindL (refineEnvForCtor fc lenv scrutTyTerm ci.ctorName fVals bb) $ \case
              Nothing => ok (CrashAt CrashPremiseFalse (fcToLoc fc), bb)
              Just (refEnv, fVals', links, mCTy, bb') => do
                let ctorTerm = foldl (\a, _ => App fc a (Erased fc Placeholder))
                                 (Ref fc (DataCon (cast ci.ctorId) (length ci.erasedPos)) ci.ctorName) ci.erasedPos
                    refEnv1  = maybe refEnv (\sIdx => setLocalVal sIdx (VRefined scrutUid scrutTy ctorTerm) refEnv) mScrutIdx
                let arity = length fVals'
                    skipped = minus arity (length cargs)
                if !(hasEmptyErasedWitness refEnv1)
                  then ok (CrashAt CrashPremiseFalse (fcToLoc fc), bb')
                  else do
                    refEnv2 <- refineFromEqWitnesses fc refEnv1
                    bindL (bindCaseVars fc (show ci.ctorName) cargs (drop skipped fVals') refEnv2) $ \innerEnv => do
                      let linked = foldl (\env, (pos, target) =>
                            if pos < skipped then env
                            else case target of
                              Left outer => linkIndex (minus pos skipped) (minus arity (S pos) + outer) env
                              Right tm   => linkTerm (minus pos skipped) (minus arity (S pos)) tm env)
                            innerEnv links
                          eqWits = maybe [] (ctorEqWitnesses skipped) mCTy
                          withWits = addEqWitnesses eqWits linked
                      finalEnv <- if isNil eqWits then pure withWits else refineFromEqWitnesses fc withWits
                      lowerTree cb fc leaf finalEnv sc tgt bb'

      -- A singleton sum fixes the tag. The pattern still has to name that constructor.
      lowerSoleCtor : CtorInfo -> List (CaseAlt' t vars) -> Core (Either FrontErr RegionEnd)
      lowerSoleCtor _ [] = maybe (emitUnmatchedCrash fc b0) (\sc => lowerTree cb fc leaf lenv sc tgt b0) mDef
      lowerSoleCtor ci (ConCase cn _ cargs sc :: rs) = do
        fullC <- toFullNames cn
        if fullC /= ci.ctorName
          then lowerSoleCtor ci rs
          else do
            mSh <- shellCtorName
            lowerCtorArm ci mSh cargs sc b0
      lowerSoleCtor ci (_ :: rs) = lowerSoleCtor ci rs

      lowerSumArms : SumInfo -> Maybe Name -> List Integer -> List (CaseAlt' t vars) -> FnBuilder ->
                     Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerSumArms _ _ _ [] b = ok ([], b)
      lowerSumArms sinfo mShName seen (ConCase cn _ cargs sc :: rs) b = do
        fullC <- toFullNames cn
        case find (\ci => ci.ctorName == fullC) sinfo.ctors of
          Nothing => lowerSumArms sinfo mShName seen rs b
          Just ci =>
            let key : Integer = cast ci.ctorId in
            if elem key seen
              then lowerSumArms sinfo mShName seen rs b
              else let ba = enterArm b in
                   bindL (lowerCtorArm ci mShName cargs sc ba) $ \term =>
                   bindL (finishSubRegionM term) $ \(armR, bd) =>
                   bindL (lowerSumArms sinfo mShName (key :: seen) rs bd) $ \(rest, be) => ok ((key, armR) :: rest, be)
      lowerSumArms sinfo mShName seen (_ :: rs) b = lowerSumArms sinfo mShName seen rs b

      lowerIntArms : List Integer -> List (CaseAlt' t vars) -> FnBuilder ->
                     Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerIntArms _ [] b = ok ([], b)
      lowerIntArms seen (ConstCase c sc :: rs) b =
        case constToSwitchKey c of
          Nothing  => lowerIntArms seen rs b
          Just key => if elem key seen then lowerIntArms seen rs b
                      else let ba = enterArm b in
                           bindL (lowerTree cb fc leaf lenv sc tgt ba) $ \term =>
                           bindL (finishSubRegionM term) $ \(armR, bc) =>
                           bindL (lowerIntArms (key :: seen) rs bc) $ \(rest, bd) => ok ((key, armR) :: rest, bd)
      lowerIntArms seen (_ :: rs) b = lowerIntArms seen rs b

      -- TUnit also represents erased values and Fin 0 / Fin 1. Only a real
      -- MkUnit or Fin 1 FZ pattern establishes that the default is unreachable.
      lowerUnitCase : Core (Either FrontErr RegionEnd)
      lowerUnitCase = do
        st <- normaliseHead (substStaticEnv lenv scrutTyTerm)
        False <- pure (case st of TType {} => True; _ => False)
          | True => failE (refuse RefUnsupported fc "runtime type case requires a type representation"
                             "pass an explicit tag or specialize at a known type")
        mFinB <- extractFinBound st
        case mFinB of
          Just 0 => case mDef of
            Just defTree => lowerTree cb fc leaf lenv defTree tgt b0
            Nothing      => ok (CrashAt CrashPremiseFalse (fcToLoc fc), b0)
          Just 1 => runFin1 alts
          _ =>
            let erased = lowerErasedCase cb fc leaf lenv mScrutIdx "TUnit" (pure scrutTyTerm) alts tgt b0 in
            case filter (\case DefaultCase _ => False; _ => True) alts of
              [] => maybe (emitUnmatchedCrash fc b0) (\sc => lowerTree cb fc leaf lenv sc tgt b0) mDef
              [ConCase cn _ [] sc] => do
                fullC <- toFullNames cn
                if classifyDataCon fullC == Just DCMkUnit
                  then lowerTree cb fc leaf lenv sc tgt b0
                  else erased
              _ => erased
        where
          runFin1 : List (CaseAlt' t vars) -> Core (Either FrontErr RegionEnd)
          runFin1 [] = maybe (emitUnmatchedCrash fc b0) (\sc => lowerTree cb fc leaf lenv sc tgt b0) mDef
          runFin1 (ConCase cn ctag cargs sc :: rs) = do
            fullC <- toFullNames cn
            if classifyDataCon fullC == Just DCFZ || ctag == 0
              then bindL (refineEnvForCtor fc lenv scrutTyTerm fullC (replicate (length cargs) VErased) b0) $ \case
                     Nothing => ok (CrashAt CrashPremiseFalse (fcToLoc fc), b0)
                     Just (refEnv, vals', _, _, b1) =>
                       bindL (bindCaseVars fc (show fullC) cargs vals' refEnv) $ \env' =>
                         lowerTree cb fc leaf env' sc tgt b1
              else runFin1 rs
          runFin1 (_ :: rs) = runFin1 rs

      dispatchUnionMember : SumInfo -> Ty -> Core (Either FrontErr RegionEnd)
      dispatchUnionMember sinfo innerTy =
        case unionMember innerTy sinfo of
          Just uci => case innerTy of
            TUnit => lowerUnitCase
            _ => bindL (pure (projectIndexed (fcToLoc fc) sinfo uci 0 scrutUid b0)) $ \(u, b1) =>
                   lowerRuntimeCase cb fc leaf lenv Nothing u innerTy Nothing scrutTyTerm alts tgt b1
          Nothing  => failE (refuse RefUnsupported fc ("cannot select " ++ show innerTy ++ " in union sum#" ++ show sinfo.sumId)
                               "refine the type index before matching the value")

      finishExhaustiveSwitch : UOpId -> Nat -> Maybe Integer -> List (Integer, RegionId) -> FnBuilder ->
                               Core (Either FrontErr RegionEnd)
      finishExhaustiveSwitch scrut fullCount knownKey arms b =
        -- Both builders emit distinct keys drawn from the closed type.
        -- Once every key is covered, one arm can serve as the default.
        case (length arms == fullCount, arms) of
          (True, (_, defR) :: arm :: rest) =>
            ok (BranchOn scrut (arm :: rest) defR, b)
          _ =>
            -- Keep the tag check when the known constructor excludes the default.
            let def = case knownKey of
                        Just k => if any ((== k) . fst) arms then Just Impossible else mDef
                        Nothing => mDef in
            bindL (buildDefaultArm cb fc leaf lenv def tgt b) $ \(defR, b') =>
              ok (BranchOn scrut arms defR, b')

      dispatchUnionFin : SumInfo -> Core (Either FrontErr RegionEnd)
      dispatchUnionFin sinfo = do
        mb <- extractFinBound (substStaticEnv lenv scrutTyTerm)
        case mb of
          Just bnd => dispatchUnionMember sinfo (finTyForBound bnd)
          Nothing =>
            let mMem = find (\ci => case ci.fieldTys of
                                      [TFin _]          => True
                                      [TInt _ Unsigned] => True
                                      [TBig]            => True
                                      _                 => False) sinfo.ctors
            in case mMem of
                 Just ci => case ci.fieldTys of
                   [ty] => dispatchUnionMember sinfo ty
                   _    => dispatchUnionMember sinfo TBig
                 Nothing => dispatchUnionMember sinfo TBig

      dispatchByTy : Core (Either FrontErr RegionEnd)
      dispatchByTy = case scrutTy of
        TUnit => lowerUnitCase
        TBool => do
          mSh <- shellCtorName
          let knownKey = boolKey (mSh >>= classifyDataCon)
          bindL (lowerBoolArms knownKey [] alts b0) $ \(arms, b1) =>
            finishExhaustiveSwitch scrutUid 2 knownKey arms b1
        TBig =>
          if hasConAlt alts
            then lowerNatCase cb fc leaf lenv mScrutIdx scrutUid mShell scrutTyTerm alts mDef tgt b0
          else let cArms = mapMaybe (\case ConstCase c sc => Just (c, sc); _ => Nothing) alts
               in lowerNonScrutConstCases cb fc leaf lenv scrutUid scrutTy cArms mDef tgt b0
        TSum sid =>
          bindL (lookupSumInfo sid) $ \case
            Nothing    => failE (refuse RefUnsupported fc ("unknown sum#" ++ show sid ++ " in case") "report this issue")
            Just sinfo =>
              if sinfo.isUnion
                then case find (\case ConCase {} => True; _ => False) alts of
                  Just (ConCase cn _ _ _) => do
                    fullC <- toFullNames cn
                    case classifyDataCon fullC of
                      Just DCMkUnit => dispatchUnionMember sinfo TUnit
                      Just DCTrue  => dispatchUnionMember sinfo TBool
                      Just DCFalse => dispatchUnionMember sinfo TBool
                      Just DCZ     => dispatchUnionMember sinfo TBig
                      Just DCS     => dispatchUnionMember sinfo TBig
                      Just DCFZ    => dispatchUnionFin sinfo
                      Just DCFS    => dispatchUnionFin sinfo
                      _ => bindL (lowerTypeTerm fc (substStaticEnv lenv scrutTyTerm)) $ \case
                             ty@(TSum _) => dispatchUnionMember sinfo ty
                             ty => failE (refuse RefUnsupported fc ("cannot match " ++ show fullC ++ " on " ++ show ty)
                                            "refine the type index before matching the value")
                  _ => maybe (ok (CrashAt CrashNoClauseMatched (fcToLoc fc), b0))
                             (\sc => lowerTree cb fc leaf lenv sc tgt b0) mDef
                else case sinfo.ctors of
                  [ci] => lowerSoleCtor ci alts
                  _ => do
                    mSh <- shellCtorName
                    Right (tagUid, b1) <- pure (emitTag (fcToLoc fc) scrutUid b0) | Left err => failE err
                    let knownKey : Maybe Integer
                        knownKey = do
                          nm <- mSh
                          ci <- find (\c => c.ctorName == nm) sinfo.ctors
                          pure (cast ci.ctorId)
                    bindL (lowerSumArms sinfo mSh [] alts b1) $ \(arms, b2) =>
                      finishExhaustiveSwitch tagUid (length sinfo.ctors) knownKey arms b2
        _ =>
          if hasConAlt alts && isJust (finBoundOfTy scrutTy)
            then lowerFinCase cb fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts mDef tgt b0
          else if isScrutTyBool scrutTy
            then bindL (lowerIntArms [] alts b0) $ \(arms, b1) =>
                 bindL (buildDefaultArm cb fc leaf lenv mDef tgt b1) $ \(defR, b2) =>
                   ok (BranchOn scrutUid arms defR, b2)
            else let cArms = mapMaybe (\case ConstCase c sc => Just (c, sc); _ => Nothing) alts
                 in lowerNonScrutConstCases cb fc leaf lenv scrutUid scrutTy cArms mDef tgt b0

  public export
  lowerTree : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
              CaseTree' t vars -> LowerTarget -> FnBuilder ->
              LowerM RegionEnd
  lowerTree cb fc leaf lenv (STerm _ rhs) tgt b0 = do
    tm <- leafTerm leaf rhs
    cb.cbLowerTail fc lenv (replace {p = Term} (appendNilRightNeutral vars) tm) tgt b0
  lowerTree _ fc _ _ Unmatched _ b0 = emitUnmatchedCrash fc b0
  lowerTree _ fc _ _ Impossible _ b0 = do
    st <- get LSt
    ok (CrashAt CrashPremiseFalse (crashLoc st fc), b0)
  lowerTree cb fc leaf lenv (Case idx p scrutTyLeaf alts) tgt b0 =
    let scrutTyAct : Core (Term vars)
        scrutTyAct = do st0 <- leafTerm leaf scrutTyLeaf; pure (replace {p = Term} (appendNilRightNeutral vars) st0)
    in case lookupLocal idx lenv p of
      VStatic sTm => do
        defs <- get Ctxt
        val <- nfOpts withAll defs Env.empty sTm
        case val of
          NErased _ _ => lowerErasedCase cb fc leaf lenv (Just idx) "VStatic/NErased" scrutTyAct alts tgt b0
          -- An unevaluated head proves no mismatch with a constructor.
          NApp {} => lowerErasedCase cb fc leaf lenv (Just idx) "VStatic/NApp" scrutTyAct alts tgt b0
          NForce {} => lowerErasedCase cb fc leaf lenv (Just idx) "VStatic/NForce" scrutTyAct alts tgt b0
          _ => lowerStaticCase cb fc leaf lenv val alts tgt b0
      VStaticCap capTm capVals => do
        consumer <- activeFn <$> get LSt
        selector <- selectsField leaf idx alts
        let matchCapTerm : {0 bvars : Scope} -> List Name -> LocalEnv bvars -> Term bvars -> FnBuilder ->
                           Core (Either FrontErr RegionEnd)
            matchCapTerm seen bEnv bTm bx =
              let fallback : Core (Either FrontErr RegionEnd)
                  fallback = do
                    st <- scrutTyAct
                    let domain = substStaticEnv lenv st
                    let runtime = bindL (lowerTypeTerm fc domain) $ \sTy =>
                                  bindL (cb.cbLowerExpr fc bEnv bTm sTy bx) $ \(u, b1) =>
                                    inFunction consumer (lowerRuntimeCase cb fc leaf lenv Nothing u sTy Nothing st alts tgt b1)
                    -- A field declared at Type can itself be scrutinised.
                    -- Check its domain, never normalise a payload to guess.
                    LNil <- pure bEnv | _ => runtime
                    TType {} <- normaliseHead domain | _ => runtime
                    defs <- get Ctxt
                    ty <- nfOpts withAll defs Env.empty bTm
                    lowerStaticCase cb fc leaf lenv ty alts tgt bx
              in case bTm of
                As _ _ _ p                      => matchCapTerm seen bEnv p bx
                Erased _ (Dotted t)             => matchCapTerm seen bEnv t bx
                TForce _ _ (TDelay _ _ _ inner) => matchCapTerm seen bEnv inner bx
                Bind _ _ (Let _ rig val ty) sc  =>
                  if selector
                    then bindL (bindLocalArg cb fc bEnv rig val ty bx) $ \(lv, b1) =>
                           matchCapTerm seen (LCons lv bEnv) sc b1
                    else fallback
                Bind _ _ (PLet _ rig val ty) sc =>
                  if selector
                    then bindL (bindLocalArg cb fc bEnv rig val ty bx) $ \(lv, b1) =>
                           matchCapTerm seen (LCons lv bEnv) sc b1
                    else fallback
                _ =>
                  let (h, hArgs) = unwindApp bTm in
                  case h of
                    Ref _ (DataCon tag ar) dname => do
                      fullD <- toFullNames dname
                      let matchAlt : List (CaseAlt' t vars) -> Core (Either FrontErr RegionEnd)
                          matchAlt [] = ok (CrashAt CrashNoClauseMatched (fcToLoc fc), bx)
                          matchAlt (DefaultCase sc :: _) = inFunction consumer (lowerTree cb fc leaf lenv sc tgt bx)
                          matchAlt (ConCase cname t cargs sc :: rest) = do
                            fullC <- toFullNames cname
                            if fullD == fullC
                              then do
                                True <- pure (t == tag) | False => fallback
                                Just fArgs <- constructorFields fullC tag ar (length cargs) hArgs | _ => fallback
                                fVals <- traverse (storedField fc bEnv) fArgs
                                bindL (bindCaseVars fc (show fullC) cargs fVals lenv) $ \env' =>
                                  inFunction consumer (lowerTree cb fc leaf env' sc tgt bx)
                              else matchAlt rest
                          matchAlt (_ :: rest) = matchAlt rest
                      matchAlt alts
                    Bind _ _ (Lam _ rig _ domTy) sc =>
                      case (selector, hArgs) of
                        (True, a :: as) =>
                          bindL (bindLocalArg cb fc bEnv rig a domTy bx) $ \(lv, b1) =>
                            matchCapTerm seen (LCons lv bEnv) (foldl (\acc, x => App fc acc x) sc (map weaken as)) b1
                        _ => fallback
                    Local _ _ bIdx bp =>
                      if not selector then fallback
                      else case lookupLocal bIdx bEnv bp of
                        VStatic sTm =>
                          let (sh, shArgs) = unwindApp sTm in
                          matchCapTerm seen bEnv
                            (foldl (\acc, x => App fc acc x) (weakenClosed bEnv sh) (map (weakenClosed bEnv) shArgs ++ hArgs)) bx
                        VStaticCap cTm cVals =>
                          peelCapLams bEnv (weakenClosed bEnv cTm) cVals hArgs $ \e', t', a' =>
                            matchCapTerm seen e' (foldl (\acc, x => App fc acc x) t' a') bx
                        _ => fallback
                    Ref rfc Func fn =>
                      if not selector then fallback
                      else do
                        fullN <- toFullNames fn
                        -- Equality transports need the premise check at the call site.
                        if opaqueProducer seen fullN
                          then fallback
                          else do
                          defs <- get Ctxt
                          Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => fallback
                          case gdef.definition of
                            PMDef _ pmArgs pmBody =>
                              let ar = length pmArgs in
                              if length hArgs < ar then fallback
                              else do
                                let (callArgs, extraArgs) = splitAt ar hArgs
                                    callFc = if rfc == EmptyFC then fc else rfc
                                True <- canApplyBefore gdef callArgs extraArgs | False => fallback
                                bindL (partitionCallArgs callFc ar gdef.type callArgs bEnv) $ \(sArgs, rtTerms, retT) =>
                                   bindL (classifyFnParams callFc ar gdef.type sArgs) $ \(pClasses, _) =>
                                     let prepExtra : Core (Either FrontErr (Maybe (List ParamClass, List RtArg)))
                                         prepExtra =
                                           if isNil extraArgs then ok (Just ([], []))
                                           else bindL (partitionCallArgs callFc (length extraArgs) retT extraArgs bEnv) $ \(exS, exRt, _) =>
                                                bindL (classifyFnParams callFc (length extraArgs) retT exS) $ \(exC, _) =>
                                                  ok (if length exC == length extraArgs then Just (exC, exRt) else Nothing)
                                     in bindL prepExtra $ \case
                                          Nothing => fallback
                                          Just (exClasses, exRtTerms) =>
                                            bindL (lowerRtArgList cb callFc rtTerms bx) $ \(rtUids, bx1) =>
                                            bindL (lowerRtArgList cb callFc exRtTerms bx1) $ \(exUids, bx2) =>
                                            bindL (bindPmArgs callFc pmArgs pClasses rtUids) $ \pmEnv =>
                                            bindL (paramLocals callFc exClasses exUids) $ \extraVals => do
                                              st0 <- get LSt
                                              let current = functionScope fullN gdef (sourceAt st0 callFc gdef) gdef.type ar
                                                  cbUnfold : LowerCallbacks
                                                  cbUnfold = { cbLowerTail := \_, leafEnv, leafTm, _, bLeaf =>
                                                                 pushExtraArgs callFc leafEnv leafTm extraVals $ \appEnv, appTm =>
                                                                   matchCapTerm (fullN :: seen) appEnv appTm bLeaf
                                                             } cb
                                                  bodyFc = if gdef.location == EmptyFC then callFc else gdef.location
                                              inFunction current $ walkTree pmBody (\pmLeaf, pmTree =>
                                                lowerTree cbUnfold bodyFc pmLeaf pmEnv pmTree tgt bx2)
                            _ => fallback
                    _ => fallback
        case capVals of
          [] => case getFn capTm of
            Ref _ Func _ => do
              Just (path, obj) <- formedConstructor [] capTm | _ => matchCapTerm [] LNil capTm b0
              matchCapTerm path LNil obj b0
            _ => matchCapTerm [] LNil capTm b0
          _ => peelCapLams lenv (weakenClosed lenv capTm) capVals [] $ \extEnv, bodyTm, _ =>
                 matchCapTerm [] extEnv bodyTm b0
      VErased => lowerErasedCase cb fc leaf lenv (Just idx) "VErased" scrutTyAct alts tgt b0
      VRefined uid ty sh => scrutTyAct >>= \st => lowerRuntimeCase cb fc leaf lenv (Just idx) uid ty (Just sh) st alts tgt b0
      VRuntime uid ty    => scrutTyAct >>= \st => lowerRuntimeCase cb fc leaf lenv (Just idx) uid ty Nothing st alts tgt b0
