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
import Front.Representation.Sequence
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
-- pattern. An alternative binds every argument its constructor declares.
constructorFields : {auto c : Ref Ctxt Defs} -> Name -> Int -> Nat ->
                    List a -> Core (Maybe (List (Bool, a)))
constructorFields name tag ar args = do
  defs <- get Ctxt
  Just def <- lookupCtxtExact name defs.gamma | _ => pure Nothing
  DCon actual size _ <- pure def.definition | _ => pure Nothing
  pure (if tag == actual && ar == size && ar == length args then align def.type args else Nothing)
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

bindCaseVars : FC -> Name -> (cargs : Scope) -> List LocalVal -> LocalEnv vars ->
               LowerM (LocalEnv (Scope.addInner vars cargs))
bindCaseVars fc con cargs vals lenv =
  case prependLocalsExact cargs vals lenv of
    Just env => ok env
    Nothing  => failE (refuse RefType fc
                  ("case alternative " ++ show con ++ " binds " ++ show (length cargs)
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

shellHeadCtor : {auto c : Ref Ctxt Defs} -> Maybe ClosedTerm -> Core (Maybe Name)
shellHeadCtor Nothing = pure Nothing
shellHeadCtor (Just sh) = case fst (unwindApp sh) of
  Ref _ (DataCon _ _) dn => Just <$> toFullNames dn
  _                      => pure Nothing

shellInnerPred : Maybe ClosedTerm -> Maybe ClosedTerm
shellInnerPred Nothing = Nothing
shellInnerPred (Just sh) = case reverse (snd (unwindApp sh)) of
  (a :: _) => case fst (unwindApp a) of Ref _ (DataCon _ _) _ => Just a; _ => Nothing
  []       => Nothing

-- Which locals have no value here, innermost first.
absentLocals : LocalEnv vs -> List Bool
absentLocals LNil = []
absentLocals (LCons VErased env) = True :: absentLocals env
absentLocals (LCons _ env) = False :: absentLocals env
absentLocals (LIndex _ env) = False :: absentLocals env
absentLocals (LTerm _ _ env) = False :: absentLocals env
absentLocals (LWitness _ env) = absentLocals env

mutual
  -- The clauses a tree can still select.
  clausesOf : {0 vs : Scope} -> CaseTree' t vs -> List Int
  clausesOf (STerm i _) = [i]
  clausesOf (Case _ _ _ alts) = concatMap altClauses alts
  clausesOf _ = []

  altClauses : {0 vs : Scope} -> CaseAlt' t vs -> List Int
  altClauses (ConCase _ _ _ sc) = clausesOf sc
  altClauses (DelayCase _ _ sc) = clausesOf sc
  altClauses (ConstCase _ sc) = clausesOf sc
  altClauses (DefaultCase sc) = clausesOf sc

-- Every alternative beside the clauses that only its siblings select.
beside : List Int -> List (CaseAlt' t vs) -> List (List Int, CaseAlt' t vs)
beside others alts = go [] alts
  where
    go : List Int -> List (CaseAlt' t vs) -> List (List Int, CaseAlt' t vs)
    go _ [] = []
    go before (a :: rest) =
      (others ++ before ++ concatMap altClauses rest, a) :: go (before ++ altClauses a) rest

mutual
  -- Does every path of runtime matches here end in a clause outside
  -- `others`? Such a clause took the enclosing erased value apart, and its
  -- patterns on runtime values all hold. The checker admits a pattern on an
  -- erased value only where those determine it, so it holds with them.
  settles : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} ->
            List Int -> List Bool -> CaseTree' t vs -> Core Bool
  settles others _ (STerm i _) = pure (not (elem i others))
  settles others gone (Case i _ _ alts) =
    if fromMaybe False (getAt i gone)
      then pure (length !(settled others gone alts) == 1)
      else do
        True <- namesEvery alts | False => pure False
        pure (length !(filterM (settlesAlt others gone False) alts) == length alts)
  settles _ _ _ = pure False

  settled : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} ->
            List Int -> List Bool -> List (CaseAlt' t vs) -> Core (List (CaseAlt' t vs))
  settled others gone [alt] = filterM (settlesAlt others gone True) [alt]
  -- A clause that took nothing apart says nothing of the value it ignored.
  settled others gone alts =
    let named = filter (\case (_, DefaultCase _) => False; _ => True) (beside others alts)
    in map snd <$> filterM (\(rest, alt) => settlesAlt rest gone True alt) named

  settlesAlt : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} ->
               List Int -> List Bool -> Bool -> CaseAlt' t vs -> Core Bool
  settlesAlt others gone erased (ConCase cn _ args sc) = do
    fields <- if erased then pure (replicate (length args) True) else do
      defs <- get Ctxt
      Just (DCon _ ar _) <- lookupDefExact !(toFullNames cn) defs.gamma
        | _ => pure (replicate (length args) False)
      flags <- ctorErasedArgFlags cn ar
      pure (maybe (replicate (length args) False) (drop (minus ar (length args))) flags)
    settles others (fields ++ gone) sc
  settlesAlt others gone erased (DelayCase _ _ sc) = settles others (True :: erased :: gone) sc
  settlesAlt others gone _ (ConstCase _ sc) = settles others gone sc
  settlesAlt others gone _ (DefaultCase sc) = settles others gone sc

  -- A value no alternative names would reach no clause at all.
  namesEvery : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} ->
               List (CaseAlt' t vs) -> Core Bool
  namesEvery alts = if any (\case DefaultCase _ => True; DelayCase _ _ _ => True; _ => False) alts then pure True else do
    let ConCase cn _ _ _ :: _ = alts | _ => pure False
    defs <- get Ctxt
    Just d <- lookupCtxtExact !(toFullNames cn) defs.gamma | Nothing => pure False
    Just tn <- dconRetTyCon d.type | Nothing => pure False
    Just (TCon _ _ _ fl _ (Just cons) _) <- lookupDefExact tn defs.gamma | _ => pure False
    pure (not fl.external && length cons == length alts)

mutual
  -- Erasure gives us no tag or literal to dispatch on. Only a unique
  -- surviving branch can determine a result, regardless of source order.
  lowerErasedCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                    Maybe Nat -> String -> Core (Term vars) -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM RegionEnd
  lowerErasedCase cb fc leaf lenv mIdx origin scrutTyAct alts tgt b0 =
    case !(chosen (candidates !(reachable alts))) of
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
      -- Several arms can survive by type while the patterns on runtime values
      -- above this match leave only one.
      chosen : List (CaseAlt' t vars) -> Core (List (CaseAlt' t vars))
      chosen arms@(_ :: _ :: _) = do
        [arm] <- settled [] (absentLocals lenv) arms | _ => pure arms
        pure [arm]
      chosen arms = pure arms

      -- Prune constructor arms proved disjoint by the scrutinee type, and drop
      -- an overlapping catch-all only when every omitted constructor is proved
      -- disjoint. Never drop an arm on an open index.
      reachable : List (CaseAlt' t vars) -> Core (List (CaseAlt' t vars))
      reachable xs = do
        ty <- normaliseHead (substStaticEnv lenv !scrutTyAct)
        let (Ref _ (TyCon _) tn, args) = unwindApp ty | _ => pure xs
        defs <- get Ctxt
        Just (TCon ar _ _ fl _ (Just dcons) _) <- lookupDefExact tn defs.gamma | _ => pure xs
        if fl.external || ar /= length args then pure xs else do
          named : List Name <- traverse toFullNames (mapMaybe (\case ConCase cn _ _ _ => Just cn; _ => Nothing) xs)
          allDcons : List Name <- traverse toFullNames dcons
          let keep : CaseAlt' t vars -> Core Bool
              keep (ConCase cn _ _ _) = mayBuild ty cn
              keep (DefaultCase _)    = if isNil named then pure True else anyM (mayBuild ty) (filter (not . flip elem named) allDcons)
              keep _                  = pure True
          filterM keep xs

      -- Keep the failure kind when the family already determines the arm.
      candidates : List (CaseAlt' t vars) -> List (CaseAlt' t vars)
      candidates [arm] = [arm]
      candidates xs = filter (\case ConCase _ _ _ sc => live sc; DelayCase _ _ sc => live sc; ConstCase _ sc => live sc; DefaultCase sc => live sc) xs
        where
          live : {0 vs : Scope} -> CaseTree' t vs -> Bool
          live Unmatched = False; live Impossible = False; live _ = True

  lowerStaticCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                    NF [] -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM RegionEnd
  lowerStaticCase _ fc _ _ _ [] _ b0 = ok (CrashAt CrashNoClauseMatched (fcToLoc fc), b0)
  lowerStaticCase cb fc leaf lenv val (alt :: rest) tgt b0 = do
        False <- undecided val alt
          | True => failE (refuse RefUnsupported fc "type case on a type its patterns do not decide"
                             "match no erased, linear or implicit function type against an arrow, or pass an explicit tag")
        case !(matchStaticAlt fc val alt) of
          Nothing   => lowerStaticCase cb fc leaf lenv val rest tgt b0
          Just vals => case alt of
            DefaultCase sc    => lowerTree cb fc leaf lenv sc tgt b0
            ConstCase _ sc    => lowerTree cb fc leaf lenv sc tgt b0
            ConCase cn _ cs sc =>
              bindL (bindCaseVars fc cn cs vals lenv) $ \env' =>
                lowerTree cb fc leaf env' sc tgt b0
            DelayCase _ _ sc  =>
              let env' = case vals of [qTy, qArg] => LCons qTy (LCons qArg lenv); _ => LCons VErased (LCons VErased lenv)
              in lowerTree cb fc leaf env' sc tgt b0

  buildDefaultArm : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                    Maybe (CaseTree' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM (RegionId, FnBuilder)
  buildDefaultArm cb fc leaf lenv mDef tgt b0 =
    bindL (lowerTree cb fc leaf lenv (fromMaybe Unmatched mDef) tgt (enterArm b0)) (\end => finishSubRegionM end)

  emitZeroSuccSwitch : FC -> UOpId -> Bool -> Bool ->
                       (Bool -> FnBuilder -> Core (Either FrontErr RegionEnd)) ->
                       FnBuilder -> LowerM RegionEnd
  emitZeroSuccSwitch fc isZ zDead sDead runArm b0 =
    let deadArm = \bx => ok (CrashAt CrashPremiseFalse (fcToLoc fc), bx) in
    bindL (if zDead then deadArm (enterArm b0) else runArm True (enterArm b0)) $ \zeroEnd =>
    bindL (finishSubRegionM zeroEnd) $ \(zRgn, b1) =>
    bindL (if sDead then deadArm (enterArm b1) else runArm False (enterArm b1)) $ \succEnd =>
    bindL (finishSubRegionM succEnd) $ \(sRgn, b2) =>
      ok (BranchOn isZ [(1, zRgn)] sRgn, b2)

  lowerZeroSuccCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                      Maybe Nat -> UOpId -> Ty -> Maybe ClosedTerm -> Term vars ->
                      List (CaseAlt' t vars) -> Maybe (CaseTree' t vars) -> LowerTarget ->
                      UOpId -> Bool ->
                      (Maybe KnownDataCon -> Bool) -> (Maybe KnownDataCon -> Bool) ->
                      (FnBuilder -> Either FrontErr (UOpId, FnBuilder)) -> FnBuilder -> LowerM RegionEnd
  lowerZeroSuccCase cb fc leaf lenv mScrutIdx scrutUid predTy mShell scrutTyTerm alts mDef tgt
                    isZ alwaysRefine isZCon isSCon mkPred b0 = do
    mShName <- shellHeadCtor mShell
    let zDead = maybe False (isSCon . classifyDataCon) mShName
        sDead = maybe False (isZCon . classifyDataCon) mShName
        count = mShell >>= evalClosedNat
    emitZeroSuccSwitch fc isZ (zDead || maybe False (> 0) count) (sDead || count == Just 0) (\isZero, bx => runBranch (shellInnerPred mShell) isZero alts bx) b0
    where
      runBranch : Maybe ClosedTerm -> Bool -> List (CaseAlt' t vars) -> FnBuilder -> Core (Either FrontErr RegionEnd)
      runBranch _ _ [] b = maybe (emitUnmatchedCrash fc b) (\def => lowerTree cb fc leaf lenv def tgt b) mDef
      runBranch mInnerSh isZero (ConCase cn ctag cargs sc :: rs) b = do
        fullC <- toFullNames cn
        let dc = classifyDataCon fullC
            enterCtor : Bool -> Maybe ClosedTerm -> List LocalVal -> FnBuilder -> Core (Either FrontErr RegionEnd)
            enterCtor doRefine mRef vals bx =
              let finish : LocalEnv vars -> List LocalVal -> FnBuilder -> Core (Either FrontErr RegionEnd)
                  finish baseEnv vs b1 = do
                    let env0 = case (mScrutIdx, mRef) of
                                 (Just sIdx, Just sh) => setLocalVal sIdx (VRefined scrutUid TBig sh) baseEnv
                                 _ => baseEnv
                    env1 <- if isJust mRef then refineFromEqWitnesses fc env0 else pure env0
                    bindL (bindCaseVars fc fullC cargs vs env1) $ \env' => lowerTree cb fc leaf env' sc tgt b1
              in if not doRefine then finish lenv vals bx
                 else bindL (refineEnvForCtor fc lenv scrutTyTerm fullC vals bx) $ \case
                   Nothing => ok (CrashAt CrashPremiseFalse (fcToLoc fc), bx)
                   Just (refEnv, vals', _, _, b') => finish refEnv vals' b'
        if isZero && (isZCon dc || ctag == 0)
          then let zShell = if dc == Just DCZ then Just (Ref fc (DataCon 0 0) fullC) else Nothing in
               enterCtor (alwaysRefine || dc == Just DCFZ) zShell (replicate (length cargs) VErased) b
          else if not isZero && (isSCon dc || ctag == 1)
            then bindL (pure (mkPred b)) $ \(predU, ba) =>
                   let predV = maybe (VRuntime predU predTy) (VRefined predU predTy) mInnerSh in
                   enterCtor (alwaysRefine || dc == Just DCFS) Nothing (replicate (minus (length cargs) 1) VErased ++ [predV]) ba
            else runBranch mInnerSh isZero rs b
      runBranch mInnerSh isZero (_ :: rs) b = runBranch mInnerSh isZero rs b

  lowerNatCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                 Maybe Nat -> UOpId -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> Maybe (CaseTree' t vars) ->
                 LowerTarget -> FnBuilder -> LowerM RegionEnd
  lowerNatCase cb fc leaf lenv mScrutIdx scrutUid mShell scrutTyTerm alts mDef tgt b0 = do
    let (zBig, b1) = emitConst (CBig 0) b0
    Right (ord32, b2) <- pure (emitBuiltin (fcToLoc fc) SymBigCmp [scrutUid, zBig] b1) | Left err => failE err
    Right (isZ, b3) <- pure (cmpEqZero (fcToLoc fc) ord32 b2) | Left err => failE err
    lowerZeroSuccCase cb fc leaf lenv mScrutIdx scrutUid TBig mShell scrutTyTerm alts mDef tgt isZ False
      (\dc => dc == Just DCZ || dc == Just DCFZ) (\dc => dc == Just DCS || dc == Just DCFS)
      (\b => emitBuiltin (fcToLoc fc) SymBigPred [scrutUid] b) b3

  lowerFinCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Leaves t -> LocalEnv vars ->
                 Maybe Nat -> UOpId -> Ty -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> Maybe (CaseTree' t vars) ->
                 LowerTarget -> FnBuilder -> LowerM RegionEnd
  lowerFinCase cb fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts mDef tgt b0 = do
    let loc = fcToLoc fc
    Right (uVal, w, b1) <- pure (emitFinUnwrap loc scrutUid scrutTy b0) | Left err => failE err
    let predBnd = fromMaybe 2 (finBoundOfTy scrutTy) - 1
        predTy = finTyForBound predBnd
        (zU, b2) = emitConst (CBits w Unsigned 0) b1
    Right (isZ, b3) <- pure (emitPrimAlu loc AluEq TBool [uVal, zU] b2) | Left err => failE err
    let mkFinPred : FnBuilder -> Either FrontErr (UOpId, FnBuilder)
        mkFinPred b = case predTy of
          TUnit => Right (emitConst CUnit b)
          _ => let (oneU, ba) = emitConst (CBits w Unsigned 1) b in
               emitPrimAlu loc AluSub (TInt w Unsigned) [uVal, oneU] ba >>= \(subU, bb) => emitFinWrap loc subU predBnd predTy bb
    lowerZeroSuccCase cb fc leaf lenv mScrutIdx scrutUid predTy mShell scrutTyTerm alts mDef tgt isZ True
      (== Just DCFZ) (== Just DCFS) mkFinPred b3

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
      (DelayCase _ _ sc :: _) => do
        st <- get LSt
        Right (fUid, elemTy, b1) <- pure (emitMemoForce (crashLoc st fc) scrutUid b0) | Left err => failE err
        lowerTree cb fc leaf (LCons VErased (LCons (VRuntime fUid elemTy) lenv)) sc tgt b1
      (ConCase cn _ cargs sc :: _) => do
        fullC <- toFullNames cn
        let bindSingle : List LocalVal -> Core (Either FrontErr RegionEnd)
            bindSingle vals = bindL (bindCaseVars fc fullC cargs vals lenv) $ \env' => lowerTree cb fc leaf env' sc tgt b0
            projFields : Nat -> Nat -> Maybe Nat -> List (Nat, Nat) -> List ClosedTerm -> List LocalVal
            projFields dAr valIdx mTokIdx pBinds tArgs =
              map (\pos =>
                if pos == valIdx then VRuntime scrutUid scrutTy
                else if mTokIdx == Just pos then VErased
                else maybe VErased VStatic (lookup pos pBinds >>= flip getAt tArgs)) [0 .. minus dAr 1]
            matchScrutTy : Name -> Nat -> UnitTokenCond -> Bool -> Core (Maybe (List ClosedTerm))
            matchScrutTy tyCon numP cond allowAlways = do
              (headTy, tyArgs) <- unwindApp <$> normaliseHead (substStaticEnv lenv scrutTyTerm)
              let safeArgs = if length tyArgs == numP then tyArgs else []
              case (allowAlways, cond) of
                (True, TokAlwaysUnit) => pure (Just safeArgs)
                _ => case headTy of
                  Ref _ (TyCon _) tn =>
                    if !(toFullNames tn) == tyCon && length tyArgs == numP && !(condHoldsForTyArgs cond tyArgs)
                      then pure (Just tyArgs) else pure Nothing
                  _ => pure Nothing
        let ioArgs : Core (List ClosedTerm)
            ioArgs = snd . unwindApp <$> normaliseHead (substStaticEnv lenv scrutTyTerm)
        case classifyDataCon fullC of
          Just DCMkIORes => ioArgs >>= bindSingle . projFields 3 1 (Just 2) [(0, 0)]
          Just DCMkIO    => ioArgs >>= bindSingle . projFields 2 1 Nothing [(0, 0)]
          _ => case !(lookupReceiptCon fullC) of
            Just rspec => do
              Just tyArgs <- matchScrutTy rspec.tyConName rspec.numParams rspec.tokenCond False | Nothing => dispatchByTy
              bindSingle (projFields rspec.dconArity rspec.valIdx (Just rspec.tokIdx) rspec.paramBinds tyArgs)
            Nothing => case scrutTy of
              TClosure _ => case !(lookupIONewtypeCon fullC) of
                Just spec => do
                  Just tyArgs <- matchScrutTy spec.tyConName spec.numParams spec.tokenCond True | Nothing => dispatchByTy
                  bindSingle (projFields (S spec.numParams) spec.fieldIdx Nothing spec.paramBinds tyArgs)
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

      lowerDistinctArms : (CaseAlt' t vars -> Core (Either FrontErr (Maybe (Integer, FnBuilder -> Core (Either FrontErr RegionEnd))))) ->
                          List Integer -> List (CaseAlt' t vars) -> FnBuilder ->
                          Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerDistinctArms _ _ [] b = ok ([], b)
      lowerDistinctArms matchArm seen (alt :: rs) b = bindL (matchArm alt) $ \case
        Nothing => lowerDistinctArms matchArm seen rs b
        Just (key, runArm) =>
          if elem key seen then lowerDistinctArms matchArm seen rs b
          else bindL (runArm (enterArm b)) $ \term =>
               bindL (finishSubRegionM term) $ \(armR, bc) =>
               bindL (lowerDistinctArms matchArm (key :: seen) rs bc) $ \(rest, bd) => ok ((key, armR) :: rest, bd)

      lowerBoolArms : Maybe Integer -> List (CaseAlt' t vars) -> FnBuilder ->
                      Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerBoolArms knownKey = lowerDistinctArms (\case
        ConCase cn tag cargs sc => do
          fullC <- toFullNames cn
          let Just key = boolKey (classifyDataCon fullC)
            | Nothing => failE (refuse RefUnsupported fc ("unexpected Bool constructor " ++ show fullC) "match on False and True")
          ok (Just (key, \ba => do
            let val = VRefined scrutUid TBool (Ref fc (DataCon tag 0) fullC)
            refEnv <- refineFromEqWitnesses fc (maybe lenv (\i => setLocalVal i val lenv) mScrutIdx)
            lowerTree cb fc leaf (prependErased cargs refEnv) (if maybe False (/= key) knownKey then Impossible else sc) tgt ba))
        _ => ok Nothing) []

      -- Single-source constructor arm lowering: ties constructor ID, impossibility,
      -- erased positions, field projections, alternative arity, scrutinee refinement,
      -- and witness inhabitation to the selected `CtorInfo` inside its lexical boundary.
      lowerCtorArm : CtorInfo -> Name -> List Bool -> Maybe Nat -> (cargs : Scope) ->
                     CaseTree' t (Scope.addInner vars cargs) -> FnBuilder -> Core (Either FrontErr RegionEnd)
      lowerCtorArm ci srcName srcErased mShId cargs sc ba =
        if ci.isImpossible
          then ok (CrashAt CrashNoClauseMatched (fcToLoc fc), ba)
        else if maybe False (/= ci.ctorId) mShId
          then ok (CrashAt CrashPremiseFalse (fcToLoc fc), ba)
        else bindL (pure (bindConFieldsWith fc ci srcErased scrutUid ba)) $ \(fVals, bb) =>
            bindL (refineEnvForCtor fc lenv scrutTyTerm srcName fVals bb) $ \case
              Nothing => ok (CrashAt CrashPremiseFalse (fcToLoc fc), bb)
              Just (refEnv, fVals', links, mCTy, bb') => do
                let ctorTerm = foldl (\a, _ => App fc a (Erased fc Placeholder))
                                 (Ref fc (DataCon (cast ci.ctorId) (length srcErased)) srcName) srcErased
                    refEnv1  = maybe refEnv (\sIdx => setLocalVal sIdx (VRefined scrutUid scrutTy ctorTerm) refEnv) mScrutIdx
                if !(hasEmptyErasedWitness refEnv1)
                  then ok (CrashAt CrashPremiseFalse (fcToLoc fc), bb')
                  else do
                    refEnv2 <- refineFromEqWitnesses fc refEnv1
                    bindL (bindCaseVars fc srcName cargs fVals' refEnv2) $ \innerEnv => do
                      let linked = foldl (\env, (pos, target) =>
                            let after = minus (length fVals') (S pos) in
                            case target of
                              Left outer => linkIndex pos (after + outer) env
                              Right tm   => linkTerm pos after tm env)
                            innerEnv links
                          eqWits = maybe [] ctorEqWitnesses mCTy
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
            mSh <- shellHeadCtor mShell
            let mShId = map (\nm => if nm == ci.ctorName then ci.ctorId else S ci.ctorId) mSh
            lowerCtorArm ci ci.ctorName ci.erasedPos mShId cargs sc b0
      lowerSoleCtor ci (_ :: rs) = lowerSoleCtor ci rs

      lowerSumArms : SumInfo -> Maybe Nat -> List (CaseAlt' t vars) -> FnBuilder ->
                     Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerSumArms sinfo mShId = lowerDistinctArms (\case
        ConCase cn _ cargs sc => map (map (\(ci, srcN, srcE) => (cast ci.ctorId, lowerCtorArm ci srcN srcE mShId cargs sc))) <$> (toFullNames cn >>= resolveSumCtor fc sinfo)
        _ => ok Nothing) []

      lowerIntArms : List (CaseAlt' t vars) -> FnBuilder ->
                     Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerIntArms = lowerDistinctArms (\case
        ConstCase c sc => ok (map (\k => (k, \ba => lowerTree cb fc leaf lenv sc tgt ba)) (constToSwitchKey c))
        _ => ok Nothing) []

      -- TUnit also represents erased values and Fin 0 / Fin 1. Only a real
      -- MkUnit or Fin 1 FZ pattern establishes that the default is unreachable.
      lowerUnitCase : Core (Either FrontErr RegionEnd)
      lowerUnitCase = do
        st <- normaliseHead (substStaticEnv lenv scrutTyTerm)
        False <- pure (case st of TType {} => True; _ => False)
          | True => failE (refuse RefUnsupported fc "runtime type case requires a type representation"
                             "pass an explicit tag or specialize at a known type")
        case !(extractFinBound st) of
          Just 0 => maybe (ok (CrashAt CrashPremiseFalse (fcToLoc fc), b0)) (\d => lowerTree cb fc leaf lenv d tgt b0) mDef
          Just 1 => runFin1 alts
          _ =>
            let erased = lowerErasedCase cb fc leaf lenv mScrutIdx "TUnit" (pure scrutTyTerm) alts tgt b0 in
            case filter (\case DefaultCase _ => False; _ => True) alts of
              [] => maybe (emitUnmatchedCrash fc b0) (\sc => lowerTree cb fc leaf lenv sc tgt b0) mDef
              [ConCase cn _ [] sc] => if classifyDataCon !(toFullNames cn) == Just DCMkUnit then lowerTree cb fc leaf lenv sc tgt b0 else erased
              _ => erased
        where
          runFin1 : List (CaseAlt' t vars) -> Core (Either FrontErr RegionEnd)
          runFin1 [] = maybe (emitUnmatchedCrash fc b0) (\sc => lowerTree cb fc leaf lenv sc tgt b0) mDef
          runFin1 (ConCase cn ctag cargs sc :: rs) = do
            fullC <- toFullNames cn
            if classifyDataCon fullC /= Just DCFZ && ctag /= 0 then runFin1 rs else
              bindL (refineEnvForCtor fc lenv scrutTyTerm fullC (replicate (length cargs) VErased) b0) $ \case
                Nothing => ok (CrashAt CrashPremiseFalse (fcToLoc fc), b0)
                Just (refEnv, vals', _, _, b1) => bindL (bindCaseVars fc fullC cargs vals' refEnv) $ \env' => lowerTree cb fc leaf env' sc tgt b1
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

      -- A `Fin` made where its bound was open stays a natural where the bound is
      -- known, so the type of the match never selects the member.
      dispatchUnionFin : SumInfo -> Core (Either FrontErr RegionEnd)
      dispatchUnionFin sinfo =
        bindL (ensureUnionFinFn fc sinfo) $ \info =>
        bindL (pure (emitCall (fcToLoc fc) info [scrutUid] b0)) $ \(u, b1) =>
          lowerRuntimeCase cb fc leaf lenv Nothing u TBig Nothing scrutTyTerm alts tgt b1

      unionConTy : KnownDataCon -> Maybe Ty
      unionConTy DCMkUnit = Just TUnit
      unionConTy DCTrue   = Just TBool
      unionConTy DCFalse  = Just TBool
      unionConTy DCZ      = Just TBig
      unionConTy DCS      = Just TBig
      unionConTy _        = Nothing

      dispatchByTy : Core (Either FrontErr RegionEnd)
      dispatchByTy =
        let nonScrutConst = lowerNonScrutConstCases cb fc leaf lenv scrutUid scrutTy
                              (mapMaybe (\case ConstCase c sc => Just (c, sc); _ => Nothing) alts) mDef tgt b0 in
        case scrutTy of
          TUnit => lowerUnitCase
          TBool => do
            mSh <- shellHeadCtor mShell
            let knownKey = boolKey (mSh >>= classifyDataCon)
            bindL (lowerBoolArms knownKey alts b0) $ \(arms, b1) =>
              finishExhaustiveSwitch scrutUid 2 knownKey arms b1
          TBig =>
            if hasConAlt alts
              then lowerNatCase cb fc leaf lenv mScrutIdx scrutUid mShell scrutTyTerm alts mDef tgt b0
              else nonScrutConst
          TSum sid =>
            bindL (lookupSumInfo sid) $ \case
              Nothing    => failE (refuse RefUnsupported fc ("unknown sum#" ++ show sid ++ " in case") "report this issue")
              Just sinfo =>
                if sinfo.isUnion
                  then case find (\case DefaultCase _ => False; _ => True) alts of
                    Just (ConCase cn _ _ _) => do
                      fullC <- toFullNames cn
                      let dc = classifyDataCon fullC
                      case dc >>= unionConTy of
                        Just uTy => dispatchUnionMember sinfo uTy
                        Nothing  => if dc == Just DCFZ || dc == Just DCFS then dispatchUnionFin sinfo else
                          bindL (lowerTypeTerm fc (substStaticEnv lenv scrutTyTerm)) $ \case
                            ty@(TSum _) => dispatchUnionMember sinfo ty
                            ty => failE (refuse RefUnsupported fc ("cannot match " ++ show fullC ++ " on " ++ show ty)
                                           "refine the type index before matching the value")
                    Just (ConstCase c _) => dispatchUnionMember sinfo (maybe scrutTy primTypeToTy (primType c))
                    _ => maybe (emitUnmatchedCrash fc b0) (\sc => lowerTree cb fc leaf lenv sc tgt b0) mDef
                  else case sinfo.ctors of
                    [ci] => lowerSoleCtor ci alts
                    _ => do
                      mSh <- shellHeadCtor mShell
                      Right mShInfo <- maybe (ok Nothing) (resolveSumCtor fc sinfo) mSh | Left err => failE err
                      let mShId = map (\(ci, _, _) => ci.ctorId) mShInfo
                      Right (tagUid, b1) <- pure (emitTag (fcToLoc fc) scrutUid b0) | Left err => failE err
                      bindL (lowerSumArms sinfo mShId alts b1) $ \(arms, b2) =>
                        finishExhaustiveSwitch tagUid (length sinfo.ctors) (map cast mShId) arms b2
          _ =>
            if hasConAlt alts && isJust (finBoundOfTy scrutTy)
              then lowerFinCase cb fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts mDef tgt b0
            else if isScrutTyBool scrutTy
              then bindL (lowerIntArms alts b0) $ \(arms, b1) =>
                   bindL (buildDefaultArm cb fc leaf lenv mDef tgt b1) $ \(defR, b2) =>
                     ok (BranchOn scrutUid arms defR, b2)
            else nonScrutConst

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
        val <- evaluateIn withAll id Env.empty sTm
        -- An unevaluated head proves no mismatch with a constructor. A type
        -- that waits on what a run does not know has the sole arm the rest of
        -- the match leaves it; one that holds no such part (`holdsUnknown`)
        -- has no arm yet.
        let unevaluated : String -> Core (Either FrontErr RegionEnd)
            unevaluated origin = do
              let erased = lowerErasedCase cb fc leaf lenv (Just idx) origin scrutTyAct alts tgt b0
              False <- pure (holdsUnknown sTm) | True => erased
              TType {} <- normaliseHead (substStaticEnv lenv !scrutTyAct) | _ => erased
              lowerStaticCase cb fc leaf lenv val alts tgt b0
        case val of
          NErased _ _ => lowerErasedCase cb fc leaf lenv (Just idx) "VStatic/NErased" scrutTyAct alts tgt b0
          NApp {} => unevaluated "VStatic/NApp"
          NForce {} => unevaluated "VStatic/NForce"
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
                    ty <- evaluateIn withAll id Env.empty bTm
                    inFunction consumer (lowerStaticCase cb fc leaf lenv ty alts tgt bx)
                  bindCapLet : {0 x : Name} -> RigCount -> Term bvars -> Term bvars -> Term (x :: bvars) -> Core (Either FrontErr RegionEnd)
                  bindCapLet rig val ty sc =
                    if selector then bindL (bindLocalArg cb fc bEnv rig val ty bx) $ \(lv, b1) => matchCapTerm seen (LCons lv bEnv) sc b1
                    else fallback
              in case bTm of
                As _ _ _ p                      => matchCapTerm seen bEnv p bx
                TForce _ _ (TDelay _ _ _ inner) => matchCapTerm seen bEnv inner bx
                Bind _ _ (Let _ rig val ty) sc  => bindCapLet rig val ty sc
                Bind _ _ (PLet _ rig val ty) sc => bindCapLet rig val ty sc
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
                                Just fArgs <- constructorFields fullC tag ar hArgs | _ => fallback
                                fVals <- traverse (storedField fc bEnv) fArgs
                                bindL (bindCaseVars fc fullC cargs fVals lenv) $ \env' =>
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
                    Ref rfc Func fn => do
                      True <- pure selector | False => fallback
                      fullN <- toFullNames fn
                      -- Equality transports need the premise check at the call site.
                      False <- pure (opaqueProducer seen fullN) | True => fallback
                      defs <- get Ctxt
                      Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => fallback
                      PMDef _ pmArgs pmBody <- pure gdef.definition | _ => fallback
                      let ar = length pmArgs
                      True <- pure (length hArgs >= ar) | False => fallback
                      let (callArgs, extraArgs) = splitAt ar hArgs
                          callFc = if rfc == EmptyFC then fc else rfc
                      True <- canApplyBefore gdef callArgs extraArgs | False => fallback
                      bindL (partitionCallArgs callFc ar gdef callArgs bEnv) $ \(params, rtTerms) =>
                        bindL (paramClasses callFc params.steps) $ \pClasses =>
                          let prepExtra : Core (Either FrontErr (Maybe (List ParamClass, List RtArg)))
                              prepExtra = if isNil extraArgs then ok (Just ([], []))
                                          else bindL (classifyArgs Nothing callFc (length extraArgs) !(unopened params.result) (map (, Nothing) extraArgs) bEnv) $ \(_, extra, exRt) =>
                                               bindL (paramClasses callFc extra.steps) $ \exC =>
                                                 ok (if length exC == length extraArgs then Just (exC, exRt) else Nothing)
                          in bindL prepExtra $ \case
                               Nothing => fallback
                               Just (exClasses, exRtTerms) =>
                                 bindL (lowerRtArgList cb callFc rtTerms (map fst (runtimeParams pClasses)) bx) $ \(rtUids, bx1) =>
                                 bindL (lowerRtArgList cb callFc exRtTerms (map fst (runtimeParams exClasses)) bx1) $ \(exUids, bx2) =>
                                 bindL (bindPmArgs callFc pmArgs pClasses rtUids) $ \pmEnv =>
                                 bindL (paramLocals callFc exClasses exUids) $ \extraVals => do
                                   st0 <- get LSt
                                   let current = functionScope fullN gdef (sourceAt st0 callFc gdef) gdef.type ar
                                       cbUnfold = { cbLowerTail := \_, leafEnv, leafTm, _, bLeaf =>
                                                      pushExtraArgs callFc leafEnv leafTm extraVals $ \appEnv, appTm =>
                                                        matchCapTerm (fullN :: seen) appEnv appTm bLeaf } cb
                                       bodyFc = if gdef.location == EmptyFC then callFc else gdef.location
                                   inFunction current $ walkTree pmBody (\pmLeaf, pmTree => lowerTree cbUnfold bodyFc pmLeaf pmEnv pmTree tgt bx2)
                    _ => fallback
        -- The term is closed but for its captures, so they are all its scope.
        -- A slot of that scope is no parameter of the function being lowered.
        formed <- if isNil capVals then formedConstructor [] capTm else pure Nothing
        let (path, obj) = fromMaybe ([], capTm) formed
        inFunction ({ curFnNames := [] } consumer) $ peelCapLams LNil obj capVals [] $ \extEnv, bodyTm, _ =>
          matchCapTerm path extEnv bodyTm b0
      VErased => lowerErasedCase cb fc leaf lenv (Just idx) "VErased" scrutTyAct alts tgt b0
      VRefined uid ty sh => scrutTyAct >>= \st => lowerRuntimeCase cb fc leaf lenv (Just idx) uid ty (Just sh) st alts tgt b0
      VRuntime uid ty    => scrutTyAct >>= \st => lowerRuntimeCase cb fc leaf lenv (Just idx) uid ty Nothing st alts tgt b0
