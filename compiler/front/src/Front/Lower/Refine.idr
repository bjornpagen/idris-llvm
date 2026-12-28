-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| GADT constructor index compatibility and branch environment refinement.
module Front.Lower.Refine

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Normalise
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.Value
import Data.List
import Data.Maybe
import Data.SortedMap
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Prims.Types
import Front.Representation.Sequence
import Libraries.Data.IntMap
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

||| Project all non-erased fields of a matched constructor arm using an explicit
||| source erased-argument mask (supporting certified sequence representations).
public export total
bindConFieldsWith : FC -> CtorInfo -> List Bool -> UOpId -> FnBuilder -> Either FrontErr (List LocalVal, FnBuilder)
bindConFieldsWith fc ci erasedMask scrut b = do
  (fields, b1) <- emitFields (fcToLoc fc) ci scrut b
  Just vals <- pure (maskToLocalVals erasedMask fields)
    | Nothing => Left (refuse RefType fc ("constructor " ++ show ci.ctorName ++ " field layout mismatch in sum#" ++ show ci.ctorSum)
                         "report this internal constructor layout mismatch")
  Right (vals, b1)

public export total
findDefault : List (CaseAlt' t vars) -> Maybe (CaseTree' t vars)
findDefault = choiceMap (\case DefaultCase sc => Just sc; _ => Nothing)

public export total
hasConAlt : List (CaseAlt' t vars) -> Bool
hasConAlt = any (\case ConCase {} => True; _ => False)

public export total
emitPredN : FC -> Nat -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitPredN fc Z     u b = Right (u, b)
emitPredN fc (S d) u b = emitBuiltin (fcToLoc fc) SymBigPred [u] b >>= uncurry (emitPredN fc d)

public export
emitUnmatchedCrash : FC -> FnBuilder -> LowerM RegionEnd
emitUnmatchedCrash fc b = do
  st <- get LSt
  let Just fn = st.activeFn.partialName | Nothing => ok (CrashAt CrashPremiseFalse (crashLoc st fc), b)
      (text, b1) = emitConst (CStr ("no clause matched in " ++ show fn)) b
  ok (CrashMessage (crashLoc st fc) text, b1)

||| Whether a constructor of this type may build a value of a closed type. False
||| is a proof that it does not. A type that is not of the constructor's family says nothing.
fitsType : {auto c : Ref Ctxt Defs} -> ClosedTerm -> ClosedTerm -> Core Bool
fitsType cTy ty = do
  (Ref _ (TyCon ar) tn, args) <- pure (unwindApp (stripWrap ty)) | _ => pure True
  True <- pure (length args == ar && declaredFamily cTy == Just !(toFullNames tn)) | False => pure True
  isJust <$> bindersAt ScrutineeIndex cTy args

||| Whether a constructor may build a value of a closed type.
export
mayBuild : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> ClosedTerm -> Name -> Core Bool
mayBuild ty cn = maybe (pure True) (\cTy => fitsType cTy ty) !(constructorType cn)

||| True when substituting the current branch's refined parameter values into
||| the enclosing function's telescope renders an erased indexed data parameter
||| uninhabited (zero constructors compatible by `mayBuild`).
public export
hasEmptyErasedWitness : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                        LocalEnv vars -> Core Bool
hasEmptyErasedWitness lenv = do
  st <- get LSt
  let ss = localSubsts lenv
  (empty, opened) <- openAt st.activeFn.curFnType (drop (minus (length ss) st.activeFn.curFnArity) ss)
  update LSt { activeFn.curFnType := opened }
  pure empty
  where
    isUninhabited : ClosedTerm -> Core Bool
    isUninhabited rawDom = do
      normDom <- normaliseHead rawDom
      (Ref _ (TyCon _) tn, dArgs@(_ :: _)) <- pure (unwindApp normDom) | _ => pure False
      if all (\case Erased _ _ => True; _ => False) dArgs then pure False else do
        defs <- get Ctxt
        Just (TCon _ _ _ _ _ (Just dcons@(_ :: _)) _) <- lookupDefExact !(toFullNames tn) defs.gamma | _ => pure False
        not <$> anyM (mayBuild normDom) dcons

    openAt : Opened -> List ClosedTerm -> Core (Bool, Opened)
    openAt opened [] = pure (False, opened)
    openAt (Settled empty) _ = pure (empty, Settled empty)
    openAt (Raw env ty) (v :: vs) = do
      Arrow env rig dom sc <- piHead env ty | NonPi => pure (False, Settled False)
      if isErased rig && !(isUninhabited (instantiateAll env dom)) then pure (True, Settled True)
        else map (Open env sc v) <$> openAt (Raw (v :: env) sc) vs
    openAt (Open env sc at rest) (v :: vs) =
      let keep = sameIndex Reopening at v || not (NatSet.elem 0 (freeIndicesSet 0 sc))
      in map (Open env sc v) <$> openAt (if keep then rest else Raw (v :: env) sc) vs

agreed : (a -> a -> Bool) -> List a -> Maybe a
agreed _ [] = Nothing
agreed same (v :: vs) = toMaybe (all (same v) vs) v

uniqueRows : (a -> a -> Bool) -> List (Nat, a) -> List (Nat, a)
uniqueRows same = mapMaybe (\(i, vs) => (i,) <$> agreed same vs) . SortedMap.toList . rows

-- Each edge comes with its reverse. Collect the entire component before
-- refining any slot. Distinct live values with the same representation
-- cannot stand in for one another solely on an erased premise.
resolveBindings : LocalEnv vars -> List (Nat, Nat) -> List (Nat, UOpId, Ty) -> SortedMap Nat (UOpId, Ty)
resolveBindings _ [] fields = SortedMap.fromList (uniqueRows (==) fields)
resolveBindings env edges fields = gather (rows fields) (rows (edges ++ map (\(i, _) => (i, i)) fields)) SortedMap.empty
  where
    visit : SortedMap Nat (List Nat) -> List Nat -> List Nat -> (SortedMap Nat (List Nat), List Nat)
    visit graph [] acc = (graph, acc)
    visit graph (i :: todo) acc = case lookup i graph of
      Nothing => visit graph todo acc
      Just ns => visit (SortedMap.delete i graph) (ns ++ todo) (i :: acc)

    observations : SortedMap Nat (List (UOpId, Ty)) -> Nat -> List (UOpId, Ty)
    observations stored i = maybe id (::) (runtimeAt i env) (fromMaybe [] (lookup i stored))

    gather : SortedMap Nat (List (UOpId, Ty)) -> SortedMap Nat (List Nat) -> SortedMap Nat (UOpId, Ty) -> SortedMap Nat (UOpId, Ty)
    gather stored graph acc = case leftMost graph of
      Nothing => acc
      Just (i, _) => let (rest, slots) = visit graph [i] [] in
        case agreed (==) (concatMap (observations stored) slots) of
          Nothing => gather stored rest acc
          Just v => gather stored rest (foldl (\m, k => SortedMap.insert k v m) acc slots)

||| Resolve a source data constructor against a lowered `SumInfo`, mapping
||| certified sequence constructors onto their verified `List` carrier constructors.
public export
resolveSumCtor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                 FC -> SumInfo -> Name -> Core (Either FrontErr (Maybe (CtorInfo, Name, List Bool)))
resolveSumCtor fc sinfo fullC = case placeCtor sinfo fullC Nothing of
  Just match => ok (Just match)
  Nothing => case !(lookupSequenceCtor fullC) of
    Left rej => failE (refuseSequenceRep fc rej)
    Right Nothing => ok Nothing
    Right use => case placeCtor sinfo fullC use of
      Just placed => ok (Just placed)
      Nothing => failE (refuseSequenceRep fc (RejMissingCarrier fullC))

-- Keep sole/tag-checked payload selection in Front.Builder (single source of truth).

||| Normalize each witness once. Aliases are already expanded by the scoped substitution.
public export
refineFromEqWitnesses : {auto c : Ref Ctxt Defs} -> FC -> LocalEnv vars -> Core (LocalEnv vars)
refineFromEqWitnesses fc lenv = case collectEqWitnesses fc lenv of
  [] => pure lenv
  wits => do
    edges <- traverse (\(l, r) => injectiveEqualities <$> traverse normSide [l, r]) wits
    pure (refineLocalEnv (resolveBindings lenv (concat edges) []) lenv)
  where
    hasFunc : ClosedTerm -> Bool
    hasFunc tm = case stripWrap tm of
      Ref _ Func _ => True
      App _ f a    => hasFunc f || hasFunc a
      TDelayed _ _ a => hasFunc a
      _            => False

    normSide : ClosedTerm -> Core ClosedTerm
    normSide t = if hasFunc t then normaliseIn Env.empty t else toFullNames t

-- A repeated index binds the fresh field to every occurrence in the outer
-- scope. Keep the field in the same equality component until a later match
-- supplies one agreed live value. Choosing an arbitrary alias here could
-- hide conflicting observations.
export
linkCtorIndices : {auto c : Ref Ctxt Defs} -> FC -> Nat -> List (Nat, Either Nat ClosedTerm) ->
                  Maybe ClosedTerm -> LocalEnv vs -> Core (LocalEnv vs)
linkCtorIndices fc width links cTy env =
  let (linked, eqs) = foldl attach (env, maybe [] ctorEqWitnesses cTy) (SortedMap.toList (rows links))
  in if isNil eqs then pure linked else refineFromEqWitnesses fc (addEqWitnesses eqs linked)
  where
    sameLink : Either Nat ClosedTerm -> Either Nat ClosedTerm -> Bool
    sameLink (Left i) (Left j) = i == j
    sameLink (Right t) (Right u) = sameIndex Reopening t u
    sameLink _ _ = False

    ref : Nat -> ClosedTerm
    ref i = Ref fc Bound (MN (known Kx) (cast i))

    attach : (LocalEnv vs, List (ClosedTerm, ClosedTerm)) -> (Nat, List (Either Nat ClosedTerm)) ->
             (LocalEnv vs, List (ClosedTerm, ClosedTerm))
    attach acc@(scope, eqs) (pos, dests) = case agreed sameLink dests of
      Just link => (linkField pos (minus width (S pos)) link scope, eqs)
      Nothing => case valueAt pos scope of
        Just VErased => (scope, mapMaybe (\case Left i => Just (ref pos, ref (width + i)); _ => Nothing) dests ++ eqs)
        _ => acc

||| Refine lexical environment and constructor fields for a matched GADT constructor branch.
||| Returns `Nothing` when the constructor's index pattern conflicts with the scrutinee type.
public export
refineEnvForCtor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars ->
                   Name -> List LocalVal -> FnBuilder ->
                   Core (Either FrontErr (Maybe (LocalEnv vars, List LocalVal, List (Nat, Either Nat ClosedTerm), Maybe ClosedTerm, FnBuilder)))
refineEnvForCtor fc lenv scrutTyTerm fullC fVals bIn = do
  Just cTy <- constructorType fullC | Nothing => ok (Just (lenv, fVals, [], Nothing, bIn))
  closedScrut0 <- normaliseHead (substStaticEnv lenv scrutTyTerm)
  True <- fitsType cTy closedScrut0 | False => ok Nothing
  -- All three environments must see the same exposed index heads. A
  -- constructor can force a type family even when no bound refs remain.
  let observe : ClosedTerm -> Core Meeting
      observe t0 = case unwindApp t0 of
        (h@(Ref _ (TyCon _) _), args@(_ :: _)) => do
          args' <- traverse (\a => case getFn a of Ref _ Func _ => normaliseHead a; _ => pure a) args
          pure (meeting cTy (apply fc h args'))
        _ => pure (meeting cTy t0)
  exposed <- observe closedScrut0
  let stBinds = SortedMap.fromList (uniqueRows (sameIndex Reopening) exposed.binds)
      fillStatic : Nat -> LocalVal -> LocalVal
      fillStatic i VErased = maybe VErased VStatic (lookup i stBinds)
      fillStatic i v@(VRuntime u TUnit) = maybe v (VRefined u TUnit) (lookup i stBinds)
      fillStatic _ v = v
      slots = zip [0 .. length fVals] fVals
      fVals' = map (uncurry fillStatic) slots
      fieldByPos = SortedMap.fromList slots
  byIndex <- normaliseHead (closeWithIndexRefs fc lenv scrutTyTerm) >>= observe
  refined <- normaliseHead (closeWithRefinedRefs fc lenv scrutTyTerm) >>= observe
  let met = byIndex <+> refined
      pairs = distinct (refinements met)
      eqPairs = distinct (concatMap injectiveEqualities (SortedMap.values (rows met.binds)))
      ref : Nat -> ClosedTerm
      ref i = Ref fc Bound (MN (known Kx) (cast i))
      deferredEqs = mapMaybe (\(a, b) => toMaybe (a < b) (ref a, ref b)) eqPairs
      buildFromFields : List (Nat, Nat, Nat) -> FnBuilder -> Either FrontErr (List (Nat, UOpId, Ty), FnBuilder)
      buildFromFields [] b = Right ([], b)
      buildFromFields ((outIdx, bPos, d) :: ps) b = do
        (rest, b1) <- buildFromFields ps b
        case (d, SortedMap.lookup bPos fieldByPos >>= rtValOf) of
          (Z, Just (u, t)) => Right ((outIdx, u, t) :: rest, b1)
          (_, Just (u, TBig)) => do
            (pu, b2) <- emitPredN fc d u b1
            Right ((outIdx, pu, TBig) :: rest, b2)
          _ => Right (rest, b1)
  Right (fromFields, bOut) <- pure (buildFromFields pairs bIn) | Left err => failE err
  let known = resolveBindings lenv eqPairs fromFields
      splits : SortedMap Nat ((UOpId, Ty), Name, Nat, Nat)
      splits = SortedMap.fromList $ uniqueRows (==) $ mapMaybe (\(ri, bp, cn, ai, n) =>
        (\rt => (bp, rt, cn, ai, n)) <$> runtimeAt ri lenv) met.splits
  let resolveExtract : List (Nat, Nat, Nat) -> FnBuilder -> Core (Either FrontErr (List (Nat, UOpId, Ty), FnBuilder))
      resolveExtract [] b = ok ([], b)
      resolveExtract ((outIdx, bPos, d) :: ps) b = do
        Right (rest, b1) <- resolveExtract ps b | Left err => failE err
        let skip = ok (rest, b1)
        if d /= 0 || isJust (lookup outIdx known) then skip else do
          Just (rt, cn, argIdx, nCArgs) <- pure (lookup bPos splits) | Nothing => skip
          case rt of
            (u, TSum sid) => do
              fullCn <- toFullNames cn; st <- get LSt
              Just sinfo <- pure (lookupSumInfoReg sid st.sumReg) | Nothing => skip
              bindL (resolveSumCtor fc sinfo fullCn) $ \case
                Nothing => skip
                Just (ci, _, erasedMask) => if ci.isImpossible then skip else do
                  Just trimE <- pure (sourceMask nCArgs erasedMask) | Nothing => skip
                  let rtBefore = length (filter not (take argIdx trimE))
                  case (getAt argIdx trimE, getAt rtBefore ci.fieldTys) of
                    (Just False, Just fTy) => pure $ do
                      let isSole = case sinfo.ctors of [_] => True; _ => False
                      (fUid, b2) <- emitSelectField (fcToLoc fc) isSole ci rtBefore u b1
                      Right ((outIdx, fUid, fTy) :: rest, b2)
                    _ => skip
            (u, TBig) => case classifyDataCon !(toFullNames cn) of
              Just DCS => bindL (pure (emitBuiltin (fcToLoc fc) SymBigPred [u] b1)) $ \(pu, b2) => ok ((outIdx, pu, TBig) :: rest, b2)
              _       => skip
            _ => skip
  bindL (resolveExtract pairs bOut) $ \(fromExt, bOut2) =>
    let resolved = if isNil fromExt then known else resolveBindings lenv eqPairs (fromExt ++ fromFields)
        refEnv0 = addEqWitnesses deferredEqs (refineLocalEnv resolved lenv)
    in ok (Just (refEnv0, fVals', indexLinks byIndex, Just cTy, bOut2))
