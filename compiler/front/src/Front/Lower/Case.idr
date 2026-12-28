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
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Stored
import Data.DPair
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
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import Front.Representation.Sequence
import Libraries.Data.IntMap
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


inFunction : {auto ls : Ref LSt (LowerState world)} -> FnScope -> Core a -> Core a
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

-- A leaf can see a sibling's clause only if that clause occurs in both
-- alternatives. Repeated leaves of the same alternative have one owner.
sharedClauses : IntMap () -> List (CaseAlt' t vs) -> IntMap ()
sharedClauses outer = go 0 (IntMap.empty, outer)
  where
    mark : Nat -> (IntMap Nat, IntMap ()) -> Int -> (IntMap Nat, IntMap ())
    mark arm acc@(seen, shared) i = case IntMap.lookup i seen of
      Nothing => (IntMap.insert i arm seen, shared)
      Just first => if first == arm then acc else (seen, IntMap.insert i () shared)

    go : Nat -> (IntMap Nat, IntMap ()) -> List (CaseAlt' t vs) -> IntMap ()
    go _ (_, shared) [] = shared
    go n acc (a :: rest) = go (S n) (foldl (mark n) acc (withAltTree 0 a (\_, sc => clausesIn sc))) rest

mutual
  -- Does every path of runtime matches here end in a clause outside
  -- `others`? Such a clause took the enclosing erased value apart, and its
  -- patterns on runtime values all hold. The checker admits a pattern on an
  -- erased value only where those determine it, so it holds with them.
  settles : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
            IntMap () -> List Bool -> CaseTree' t vs -> Core Bool
  settles others _ (STerm i _) = pure (isNothing (IntMap.lookup i others))
  settles others gone (Case i _ _ alts) = case getAt i gone of
    Nothing => pure False
    Just True => pure (length !(settled others gone alts) == 1)
    Just False => if !(namesEvery alts) then allM (settlesAlt others gone False) alts else pure False
  settles _ _ _ = pure False

  settled : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
            IntMap () -> List Bool -> List (CaseAlt' t vs) -> Core (List (CaseAlt' t vs))
  settled others gone [alt] = filterM (settlesAlt others gone True) [alt]
  -- A clause that took nothing apart says nothing of the value it ignored.
  settled others gone alts =
    filterM (settlesAlt (sharedClauses others alts) gone True) (filter (not . isDefault) alts)

  settlesAlt : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
               IntMap () -> List Bool -> Bool -> CaseAlt' t vs -> Core Bool
  settlesAlt others gone erased (ConCase cn tag args sc) = do
    Just fields <- pure (!(constructorMask cn tag) >>= sourceMask (length args)) | Nothing => pure False
    settles others (map (\e => erased || e) fields ++ gone) sc
  settlesAlt others gone erased (DelayCase _ _ sc) = settles others (True :: erased :: gone) sc
  settlesAlt others gone _ (ConstCase _ sc) = settles others gone sc
  settlesAlt others gone _ (DefaultCase sc) = settles others gone sc

  -- A value no alternative names would reach no clause at all.
  namesEvery : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
               List (CaseAlt' t vs) -> Core Bool
  namesEvery alts = if any (\case DefaultCase _ => True; DelayCase _ _ _ => True; _ => False) alts then pure True else do
    let ConCase cn _ _ _ :: _ = alts | _ => pure False
    Just (DeclaredCtor _ _ _ _ _ (Just tn)) <- constructorDecl cn | _ => pure False
    Just (TCon _ _ _ fl _ (Just cons) _) <- lookupDefExact tn (!(get Ctxt)).gamma | _ => pure False
    names <- traverse toFullNames (mapMaybe (\case ConCase n _ _ _ => Just n; _ => Nothing) alts)
    pure (not fl.external && length names == length alts && sort names == sort !(traverse toFullNames cons))

record LeafLower (0 world : CheckedWorld) where
  constructor MkLeafLower
  runLeaf : {0 lvars : Scope} -> FC -> LocalEnv lvars -> Term lvars -> LowerTarget -> FnBuilder -> LowerM {world} RegionEnd

mutual
  -- Erasure gives us no tag or literal to dispatch on. Only a unique
  -- surviving branch can determine a result, regardless of source order.
  lowerErasedCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> LeafLower world -> FC -> Leaves t -> LocalEnv vars ->
                    Maybe Nat -> String -> Core (Term vars) -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM {world} RegionEnd
  lowerErasedCase cb onLeaf fc leaf lenv mIdx origin scrutTyAct alts tgt b0 =
    case !(chosen (candidates !(reachable alts))) of
      [] => lowerTreeWith cb onLeaf fc leaf lenv Impossible tgt b0
      [ConCase cn _ cargs sc] => do
        st <- scrutTyAct
        fullC <- toFullNames cn
        bindL (refineEnvForCtor fc lenv st fullC [] b0) $ \case
          Nothing => lowerTreeWith cb onLeaf fc leaf lenv Impossible tgt b0
          Just (refEnv, _, _, _, b1) =>
            lowerTreeWith cb onLeaf fc leaf (prependErased cargs refEnv) sc tgt b1
      [DelayCase _ _ sc] => lowerTreeWith cb onLeaf fc leaf (LCons VErased (LCons VErased lenv)) sc tgt b0
      [ConstCase _ sc] => lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0
      [DefaultCase sc] => lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0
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
        [arm] <- settled IntMap.empty (absentLocals lenv) arms | _ => pure arms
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

  lowerStaticCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> LeafLower world -> FC -> Leaves t -> LocalEnv vars ->
                    NF [] -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM {world} RegionEnd
  lowerStaticCase _ _ fc _ _ _ [] _ b0 = emitUnmatchedCrash fc b0
  lowerStaticCase cb onLeaf fc leaf env val (alt :: rest) tgt b0 = case (val, alt) of
    (_, DefaultCase sc) => enter env sc
    (NApp {}, _) => stuck
    (NForce {}, _) => stuck
    (NErased {}, _) => stuck
    (NPrimVal _ x, ConstCase y sc) => if x == y then enter env sc else next
    (NDelay _ _ ty arg, DelayCase _ _ sc) => do
      dom <- quoted ty
      body <- quoted arg
      enter (LCons dom (LCons body env)) sc
    (_, ConCase name tag xs sc) => do
      con <- toFullNames name
      let fields : List LocalVal -> Core (Either FrontErr RegionEnd)
          fields vs = bindL (bindCaseVars fc con xs vs env) $ \inner => enter inner sc
          named : Name -> Core (Either FrontErr RegionEnd)
          named n = if con == n then enter (prependErased xs env) sc else next
      case val of
        NDCon _ n k _ args => do
          let matches = !(toFullNames n) == con
          if matches /= (tag == k) then stuck else if matches then traverse (quoted . snd) args >>= fields else next
        NTCon _ n _ args => if !(toFullNames n) == con then traverse (quoted . snd) args >>= fields else next
        NType {} => named (knownUN KType)
        NPrimVal _ (PrT pt) => named (knownUN (primTypeKnown pt))
        NBind _ _ (Pi _ r info _) _ => do
          True <- pure (con == knownUN KArrow) | False => next
          True <- pure (plainArrow r info) | False => stuck
          Bind _ _ (Pi _ _ _ dom) cod <- quoteCleared !(get Ctxt) Env.empty val >>= toFullNames | _ => stuck
          fields [VStatic dom, VStatic (subst (Erased fc Placeholder) cod)]
        _ => next
    _ => next
    where
      quoted : Closure [] -> Core LocalVal
      quoted cl = VStatic <$> (quoteCleared !(get Ctxt) Env.empty cl >>= toFullNames)
      enter : {0 ws : Scope} -> LocalEnv ws -> CaseTree' t ws -> Core (Either FrontErr RegionEnd)
      enter inner sc = lowerTreeWith cb onLeaf fc leaf inner sc tgt b0
      next : Core (Either FrontErr RegionEnd)
      next = lowerStaticCase cb onLeaf fc leaf env val rest tgt b0
      stuck : Core (Either FrontErr RegionEnd)
      stuck = failE (refuse RefUnsupported fc "type case on a type its patterns do not decide"
                       "match no erased, linear or implicit function type against an arrow, or pass an explicit tag")

  buildDefaultArm : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> LeafLower world -> FC -> Leaves t -> LocalEnv vars ->
                    Maybe (CaseTree' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM {world} (RegionId, FnBuilder)
  buildDefaultArm cb onLeaf fc leaf lenv mDef tgt b0 =
    bindL (lowerTreeWith cb onLeaf fc leaf lenv (fromMaybe Unmatched mDef) tgt (enterArm b0)) (\end => finishSubRegionM end)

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

  lowerZeroSuccCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> LeafLower world -> FC -> Leaves t -> LocalEnv vars ->
                      Maybe Nat -> UOpId -> Ty -> Maybe ClosedTerm -> Term vars ->
                      List (CaseAlt' t vars) -> Maybe (CaseTree' t vars) -> LowerTarget ->
                      Bool ->
                      (Maybe KnownDataCon -> Bool) -> (Maybe KnownDataCon -> Bool) ->
                      ((isZero : Bool) -> (zDead : Bool) -> (sDead : Bool) ->
                       (runZero : FnBuilder -> Core (Either FrontErr RegionEnd)) ->
                       (runSucc : FnBuilder -> Lazy (Either FrontErr (UOpId, FnBuilder)) -> Core (Either FrontErr RegionEnd)) ->
                       Core (Either FrontErr RegionEnd)) ->
                      LowerM {world} RegionEnd
  lowerZeroSuccCase cb onLeaf fc leaf lenv mScrutIdx scrutUid predTy mShell scrutTyTerm alts mDef tgt
                    alwaysRefine isZCon isSCon dispatch = do
    mShName <- shellHeadCtor mShell
    let zDead = maybe False (isSCon . classifyDataCon) mShName || maybe False (> 0) (mShell >>= evalClosedNat)
        sDead = maybe False (isZCon . classifyDataCon) mShName || (mShell >>= evalClosedNat) == Just 0
        deadArm : FnBuilder -> Core (Either FrontErr RegionEnd)
        deadArm bx = ok (CrashAt CrashPremiseFalse (fcToLoc fc), bx)
    dispatch False zDead sDead
      (\bZ => if zDead then deadArm bZ else runBranch (shellInnerPred mShell) True (delay (Left (refuse RefType fc "zero constructor has no predecessor" "internal zero/succ lowering"))) alts bZ)
      (\bS, predRes => if sDead then deadArm bS else runBranch (shellInnerPred mShell) False predRes alts bS)
    where
      runBranch : Maybe ClosedTerm -> Bool -> Lazy (Either FrontErr (UOpId, FnBuilder)) -> List (CaseAlt' t vars) -> FnBuilder -> Core (Either FrontErr RegionEnd)
      runBranch _ _ _ [] b = maybe (emitUnmatchedCrash fc b) (\def => lowerTreeWith cb onLeaf fc leaf lenv def tgt b) mDef
      runBranch mInnerSh isZero predRes (ConCase cn ctag cargs sc :: rs) b = do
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
                    bindL (bindCaseVars fc fullC cargs vs env1) $ \env' => lowerTreeWith cb onLeaf fc leaf env' sc tgt b1
              in if not doRefine then finish lenv vals bx
                 else bindL (refineEnvForCtor fc lenv scrutTyTerm fullC vals bx) $ \case
                   Nothing => ok (CrashAt CrashPremiseFalse (fcToLoc fc), bx)
                   Just (refEnv, vals', _, _, b') => finish refEnv vals' b'
        if isZero && (isZCon dc || ctag == 0)
          then let zShell = if dc == Just DCZ then Just (Ref fc (DataCon 0 0) fullC) else Nothing in
               enterCtor (alwaysRefine || dc == Just DCFZ) zShell (replicate (length cargs) VErased) b
          else if not isZero && (isSCon dc || ctag == 1)
            then bindL (pure (force predRes)) $ \(predU, ba) =>
                   let predV = maybe (VRuntime predU predTy) (VRefined predU predTy) mInnerSh in
                   enterCtor (alwaysRefine || dc == Just DCFS) Nothing (replicate (minus (length cargs) 1) VErased ++ [predV]) ba
            else runBranch mInnerSh isZero predRes rs b
      runBranch mInnerSh isZero predRes (_ :: rs) b = runBranch mInnerSh isZero predRes rs b

  lowerNatCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> LeafLower world -> FC -> Leaves t -> LocalEnv vars ->
                 Maybe Nat -> UOpId -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> Maybe (CaseTree' t vars) ->
                 LowerTarget -> FnBuilder -> LowerM {world} RegionEnd
  lowerNatCase cb onLeaf fc leaf lenv mScrutIdx scrutUid mShell scrutTyTerm alts mDef tgt b0 = do
    let (zBig, b1) = emitConst (CBig 0) b0
    Right (ord32, b2) <- pure (emitBuiltin (fcToLoc fc) SymBigCmp [scrutUid, zBig] b1) | Left err => failE err
    Right (isZ, b3) <- pure (cmpEqZero (fcToLoc fc) ord32 b2) | Left err => failE err
    lowerZeroSuccCase cb onLeaf fc leaf lenv mScrutIdx scrutUid TBig mShell scrutTyTerm alts mDef tgt False
      (\dc => dc == Just DCZ || dc == Just DCFZ) (\dc => dc == Just DCS || dc == Just DCFS)
      (\_, zDead, sDead, runZero, runSucc =>
        emitZeroSuccSwitch fc isZ zDead sDead
          (\isZero, bx => if isZero then runZero bx else runSucc bx (delay (emitBuiltin (fcToLoc fc) SymBigPred [scrutUid] bx)))
          b3)

  lowerFinCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> LeafLower world -> FC -> Leaves t -> LocalEnv vars ->
                 Maybe Nat -> UOpId -> Ty -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> Maybe (CaseTree' t vars) ->
                 LowerTarget -> FnBuilder -> LowerM {world} RegionEnd
  lowerFinCase cb onLeaf fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts mDef tgt b0 = do
    let loc = fcToLoc fc
    Right fv <- pure (emitFinUnwrap loc scrutUid scrutTy b0) | Left err => failE err
    let predTy = finTyForBound (fv.fvBound - 1)
    lowerZeroSuccCase cb onLeaf fc leaf lenv mScrutIdx scrutUid predTy mShell scrutTyTerm alts mDef tgt True
      (== Just DCFZ) (== Just DCFS)
      (\_, _, _, runZero, runSucc =>
        emitFinZeroSuccSwitch @{Core.Core.Monad.CORE} loc fv
          (\bZ => runZero bZ)
          (\nz => runSucc (finNonZeroBuilder nz) (delay (emitFinPred loc nz predTy))))

  lowerNonScrutConstCases : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> LeafLower world -> FC -> Leaves t -> LocalEnv vars ->
                            UOpId -> Ty -> List (Constant, CaseTree' t vars) ->
                            Maybe (CaseTree' t vars) -> LowerTarget -> FnBuilder ->
                            LowerM {world} RegionEnd
  lowerNonScrutConstCases cb onLeaf fc leaf lenv _ _ [] mDef tgt b0 =
    maybe (emitUnmatchedCrash fc b0) (\def => lowerTreeWith cb onLeaf fc leaf lenv def tgt b0) mDef
  lowerNonScrutConstCases cb onLeaf fc leaf lenv scrutUid scrutTy ((c, armTree) :: rest) mDef tgt b0 =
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
          in bindL (lowerTreeWith cb onLeaf fc leaf lenv armTree tgt b3) $ \matchEnd =>
             bindL (finishSubRegionM matchEnd) $ \(matchR, b5) =>
               let b6 = enterArm b5 in
               bindL (lowerNonScrutConstCases cb onLeaf fc leaf lenv scrutUid scrutTy rest mDef tgt b6) $ \elseEnd =>
               bindL (finishSubRegionM elseEnd) $ \(elseR, b8) =>
                 ok (BranchOn eqBool [(1, matchR)] elseR, b8)

  lowerRuntimeCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> LeafLower world -> FC -> Leaves t -> LocalEnv vars ->
                     Maybe Nat -> UOpId -> Ty -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                     LowerM {world} RegionEnd
  lowerRuntimeCase cb onLeaf fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts tgt b0 =
    case alts of
      [DefaultCase sc]   => lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0
      (DelayCase _ _ sc :: _) => do
        st <- get LSt
        Right (fUid, elemTy, b1) <- pure (emitMemoForce (crashLoc st fc) scrutUid b0) | Left err => failE err
        lowerTreeWith cb onLeaf fc leaf (LCons VErased (LCons (VRuntime fUid elemTy) lenv)) sc tgt b1
      (ConCase cn _ cargs sc :: _) => do
        fullC <- toFullNames cn
        -- Only the declared parameters are static. A state token has no
        -- payload, even when its unit condition holds unconditionally.
        let project : (Name -> Bool) -> UnitTokenCond -> Nat -> Nat -> List (Nat, Nat) ->
                      Core (Either FrontErr RegionEnd)
            project matches cond ar slot params = do
              (Ref _ (TyCon _) n, args) <- unwindApp <$> normaliseHead (substStaticEnv lenv scrutTyTerm)
                | _ => dispatchByTy
              True <- pure (matches n && length args == length params) | False => dispatchByTy
              True <- condHoldsForTyArgs cond args | False => dispatchByTy
              let field = \i => if i == slot then VRuntime scrutUid scrutTy
                                else maybe VErased VStatic (lookup i params >>= flip getAt args)
              bindL (bindCaseVars fc fullC cargs (map field [0 .. minus ar 1]) lenv) $ \env' =>
                lowerTreeWith cb onLeaf fc leaf env' sc tgt b0
        case classifyDataCon fullC of
          Just DCMkIORes => project (\n => classifyTyConName n == Just STIORes) TokAlwaysUnit 3 1 [(0, 0)]
          Just DCMkIO    => project (\n => classifyTyConName n == Just STIO) TokAlwaysUnit 2 1 [(0, 0)]
          _ => case !(lookupReceiptCon fullC) of
            Just r => project (== r.tyConName) r.tokenCond r.dconArity r.valIdx r.paramBinds
            Nothing => case scrutTy of
              TClosure _ => case !(lookupIONewtypeCon fullC) of
                Just a => project (== a.tyConName) a.tokenCond (S a.numParams) a.fieldIdx a.paramBinds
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
          if elem key seen
            then failE (refuse RefUnsupported fc ("duplicate case switch key " ++ show key) "remove redundant overlapping case branch")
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
            lowerTreeWith cb onLeaf fc leaf (prependErased cargs refEnv) (if maybe False (/= key) knownKey then Impossible else sc) tgt ba))
        _ => ok Nothing) []

      -- Single-source constructor arm lowering: ties constructor ID, impossibility,
      -- erased positions, field projections, alternative arity, scrutinee refinement,
      -- and witness inhabitation to the selected `CtorInfo` inside its lexical boundary.
      lowerCtorArm : CtorInfo -> Name -> List Bool -> Maybe Nat -> (cargs : Scope) ->
                     CaseTree' t (Scope.addInner vars cargs) -> FnBuilder -> Core (Either FrontErr RegionEnd)
      lowerCtorArm ci srcName srcErased mShId cargs sc ba =
        if ci.isImpossible
          then emitUnmatchedCrash fc ba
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
                      finalEnv <- linkCtorIndices fc (length fVals') links mCTy innerEnv
                      lowerTreeWith cb onLeaf fc leaf finalEnv sc tgt bb'

      -- A singleton sum fixes the tag. The pattern still has to name that constructor.
      lowerSoleCtor : CtorInfo -> List (CaseAlt' t vars) -> Core (Either FrontErr RegionEnd)
      lowerSoleCtor _ [] = maybe (emitUnmatchedCrash fc b0) (\sc => lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0) mDef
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
        ConstCase c sc => ok (map (\k => (k, \ba => lowerTreeWith cb onLeaf fc leaf lenv sc tgt ba)) (constSwitchKey c))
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
          Just 0 => maybe (ok (CrashAt CrashPremiseFalse (fcToLoc fc), b0)) (\d => lowerTreeWith cb onLeaf fc leaf lenv d tgt b0) mDef
          Just 1 => runFin1 alts
          _ =>
            let erased = lowerErasedCase cb onLeaf fc leaf lenv mScrutIdx "TUnit" (pure scrutTyTerm) alts tgt b0 in
            case filter (\case DefaultCase _ => False; _ => True) alts of
              [] => maybe (emitUnmatchedCrash fc b0) (\sc => lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0) mDef
              [ConCase cn _ [] sc] => if classifyDataCon !(toFullNames cn) == Just DCMkUnit then lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0 else erased
              _ => erased
        where
          runFin1 : List (CaseAlt' t vars) -> Core (Either FrontErr RegionEnd)
          runFin1 [] = maybe (emitUnmatchedCrash fc b0) (\sc => lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0) mDef
          runFin1 (ConCase cn _ cargs sc :: rs) = do
            fullC <- toFullNames cn
            if classifyDataCon fullC /= Just DCFZ then runFin1 rs else
              bindL (refineEnvForCtor fc lenv scrutTyTerm fullC (replicate (length cargs) VErased) b0) $ \case
                Nothing => ok (CrashAt CrashPremiseFalse (fcToLoc fc), b0)
                Just (refEnv, vals', _, _, b1) => bindL (bindCaseVars fc fullC cargs vals' refEnv) $ \env' => lowerTreeWith cb onLeaf fc leaf env' sc tgt b1
          runFin1 (_ :: rs) = runFin1 rs

      dispatchUnionMember : SumInfo -> Ty -> Core (Either FrontErr RegionEnd)
      dispatchUnionMember sinfo innerTy =
        case unionMember innerTy sinfo of
          Just uci =>
            let isSole = case sinfo.ctors of [_] => True; _ => False
            in bindL (pure (emitSelectMember (fcToLoc fc) isSole uci scrutUid b0)) $ \(u, b1) =>
                 lowerRuntimeCase cb onLeaf fc leaf lenv Nothing u innerTy Nothing scrutTyTerm alts tgt b1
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
            bindL (buildDefaultArm cb onLeaf fc leaf lenv def tgt b) $ \(defR, b') =>
              ok (BranchOn scrut arms defR, b')

      unionConTy : KnownDataCon -> Maybe Ty
      unionConTy DCMkUnit = Just TUnit
      unionConTy DCTrue   = Just TBool
      unionConTy DCFalse  = Just TBool
      unionConTy DCZ      = Just TBig
      unionConTy DCS      = Just TBig
      unionConTy _        = Nothing

      dispatchByTy : Core (Either FrontErr RegionEnd)
      dispatchByTy =
        let nonScrutConst = lowerNonScrutConstCases cb onLeaf fc leaf lenv scrutUid scrutTy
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
              then lowerNatCase cb onLeaf fc leaf lenv mScrutIdx scrutUid mShell scrutTyTerm alts mDef tgt b0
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
                        Nothing  => if dc == Just DCFZ || dc == Just DCFS then bindL (coerceUnionVal fc scrutUid scrutTy TBig b0) $ \(u, b1) =>
                          lowerRuntimeCase cb onLeaf fc leaf lenv Nothing u TBig Nothing scrutTyTerm alts tgt b1 else
                          bindL (lowerTypeTerm fc (substStaticEnv lenv scrutTyTerm)) $ \case
                            ty@(TSum _) => dispatchUnionMember sinfo ty
                            ty => failE (refuse RefUnsupported fc ("cannot match " ++ show fullC ++ " on " ++ show ty)
                                           "refine the type index before matching the value")
                    Just (ConstCase c _) => dispatchUnionMember sinfo (maybe scrutTy primTypeToTy (primType c))
                    _ => maybe (emitUnmatchedCrash fc b0) (\sc => lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0) mDef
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
            if hasConAlt alts && isJust (tyFinBound scrutTy)
              then lowerFinCase cb onLeaf fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts mDef tgt b0
            else if isScrutTyBool scrutTy
              then bindL (lowerIntArms alts b0) $ \(arms, b1) =>
                   bindL (buildDefaultArm cb onLeaf fc leaf lenv mDef tgt b1) $ \(defR, b2) =>
                     ok (BranchOn scrutUid arms defR, b2)
            else nonScrutConst

  lowerTreeWith : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> LeafLower world -> FC -> Leaves t -> LocalEnv vars ->
                  CaseTree' t vars -> LowerTarget -> FnBuilder ->
                  LowerM {world} RegionEnd
  lowerTreeWith cb onLeaf fc leaf lenv (STerm _ rhs) tgt b0 = do
    tm <- leafTerm leaf rhs
    onLeaf.runLeaf fc lenv (replace {p = Term} (appendNilRightNeutral vars) tm) tgt b0
  lowerTreeWith _ _ fc _ _ Unmatched _ b0 = emitUnmatchedCrash fc b0
  lowerTreeWith _ _ fc _ _ Impossible _ b0 = do
    st <- get LSt
    ok (CrashAt CrashPremiseFalse (crashLoc st fc), b0)
  lowerTreeWith cb onLeaf fc leaf lenv (Case idx p scrutTyLeaf alts) tgt b0 =
    let scrutTyAct : Core (Term vars)
        scrutTyAct = do st0 <- leafTerm leaf scrutTyLeaf; pure (replace {p = Term} (appendNilRightNeutral vars) st0)
    in case lookupLocal idx lenv p of
      VStatic sTm => do
        val <- evaluateIn ReturnsEvery Env.empty sTm
        -- An unevaluated head proves no mismatch with a constructor. A type
        -- that waits on what a run does not know has the sole arm the rest of
        -- the match leaves it; one that holds no such part (`holdsUnknown`)
        -- has no arm yet.
        let unevaluated : String -> Core (Either FrontErr RegionEnd)
            unevaluated origin = do
              let erased = lowerErasedCase cb onLeaf fc leaf lenv (Just idx) origin scrutTyAct alts tgt b0
              False <- pure (holdsUnknown sTm) | True => erased
              TType {} <- normaliseHead (substStaticEnv lenv !scrutTyAct) | _ => erased
              lowerStaticCase cb onLeaf fc leaf lenv val alts tgt b0
        case val of
          NErased _ _ => lowerErasedCase cb onLeaf fc leaf lenv (Just idx) "VStatic/NErased" scrutTyAct alts tgt b0
          NApp {} => unevaluated "VStatic/NApp"
          NForce {} => unevaluated "VStatic/NForce"
          _ => lowerStaticCase cb onLeaf fc leaf lenv val alts tgt b0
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
                                  bindL (lowerExprU cb fc bEnv bTm sTy bx) $ \(u, b1) =>
                                    inFunction consumer (lowerRuntimeCase cb onLeaf fc leaf lenv Nothing u sTy Nothing st alts tgt b1)
                    -- A field declared at Type can itself be scrutinised.
                    -- Check its domain, never normalise a payload to guess.
                    LNil <- pure bEnv | _ => runtime
                    TType {} <- normaliseHead domain | _ => runtime
                    ty <- evaluateIn ReturnsEvery Env.empty bTm
                    inFunction consumer (lowerStaticCase cb onLeaf fc leaf lenv ty alts tgt bx)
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
                          matchAlt [] = inFunction consumer (emitUnmatchedCrash fc bx)
                          matchAlt (DefaultCase sc :: _) = inFunction consumer (lowerTree cb fc leaf lenv sc tgt bx)
                          matchAlt (ConCase cname t cargs sc :: rest) = do
                            fullC <- toFullNames cname
                            if fullD == fullC
                              then do
                                Just mask <- constructorMask fullC tag | _ => fallback
                                True <- pure (t == tag && ar == length hArgs && ar == length mask) | False => fallback
                                fVals <- traverse (storedField fc bEnv) (zip mask hArgs)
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
                      Nothing <- passage fullN gdef | Just _ => fallback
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
                                       bodyFc = if gdef.location == EmptyFC then callFc else gdef.location
                                   inFunction current $ walkTree pmBody (\pmLeaf, pmTree =>
                                     lowerTreeWith cb (MkLeafLower (\_, leafEnv, leafTm, _, bLeaf =>
                                       pushExtraArgs callFc leafEnv leafTm extraVals $ \appEnv, appTm =>
                                         matchCapTerm (fullN :: seen) appEnv appTm bLeaf))
                                       bodyFc pmLeaf pmEnv pmTree tgt bx2)
                    _ => fallback
        -- The term is closed but for its captures, so they are all its scope.
        -- A slot of that scope is no parameter of the function being lowered.
        formed <- if isNil capVals then formedConstructor [] capTm else pure Nothing
        let (path, obj) = fromMaybe ([], capTm) formed
        inFunction ({ curFnNames := [] } consumer) $ peelCapLams LNil obj capVals [] $ \extEnv, bodyTm, _ =>
          matchCapTerm path extEnv bodyTm b0
      VErased => lowerErasedCase cb onLeaf fc leaf lenv (Just idx) "VErased" scrutTyAct alts tgt b0
      VRefined uid ty sh => scrutTyAct >>= \st => lowerRuntimeCase cb onLeaf fc leaf lenv (Just idx) uid ty (Just sh) st alts tgt b0
      VRuntime uid ty    => scrutTyAct >>= \st => lowerRuntimeCase cb onLeaf fc leaf lenv (Just idx) uid ty Nothing st alts tgt b0

  lowerTree : {0 world : CheckedWorld} -> {0 t : Scoped} -> LowerCallbacks world -> FC -> Leaves t -> LocalEnv vars ->
              CaseTree' t vars -> LowerTarget -> FnBuilder ->
              LowerM {world} RegionEnd
  lowerTree cb = lowerTreeWith cb (MkLeafLower (lowerTailU cb))

-- Only the producer can connect a checked tree to its actual exit. The
-- type records the inputs and result without evaluating a lowering action.
%default total

export
data LoweredTree : (0 w : CheckedWorld) -> {0 vs : Scope} -> LocalEnv vs ->
                   LowerTarget -> CaseTree vs -> FnBuilder -> RegionEnd -> Type where
  RanTree : LoweredTree w env tgt tree b end

export covering
runTree : {0 w : CheckedWorld} -> {0 vs : Scope} ->
          LowerCallbacks w -> FC -> (env : LocalEnv vs) -> (tree : CaseTree vs) -> (tgt : LowerTarget) -> (b : FnBuilder) ->
          LowerM {world = w} (Subset RegionEnd (LoweredTree w env tgt tree b))
runTree cb fc env tree tgt b =
  let live : Leaves Term = MkLeaves (\tm => pure (ownScope tm)) (\tm => pure (resultHead tm)) in
  bindL (lowerTree cb fc live env tree tgt b) $ \end => ok (Element end RanTree)
