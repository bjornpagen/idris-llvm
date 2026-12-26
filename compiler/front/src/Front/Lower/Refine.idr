-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| GADT constructor index compatibility, branch environment refinement,
||| and compile-time static case-alternative matching.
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
import Core.Primitives.Names
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.Value
import Data.List
import Data.Maybe
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Representation.Sequence
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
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
  Just vals <- pure (go erasedMask fields)
    | Nothing => Left (refuse RefType fc ("constructor " ++ show ci.ctorName ++ " field layout mismatch in sum#" ++ show ci.ctorSum)
                         "report this internal constructor layout mismatch")
  Right (vals, b1)
  where
    go : List Bool -> List (UOpId, Ty) -> Maybe (List LocalVal)
    go [] [] = Just []
    go (True :: es) fields = (VErased ::) <$> go es fields
    go (False :: es) ((u, t) :: fields) = (VRuntime u t ::) <$> go es fields
    go _ _ = Nothing

public export total
findDefault : List (CaseAlt' t vars) -> Maybe (CaseTree' t vars)
findDefault []                    = Nothing
findDefault (DefaultCase sc :: _) = Just sc
findDefault (_ :: rs)             = findDefault rs

public export total
hasConAlt : List (CaseAlt' t vars) -> Bool
hasConAlt []                = False
hasConAlt (ConCase {} :: _) = True
hasConAlt (_ :: rs)         = hasConAlt rs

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
  True <- pure (length args == ar && family cTy == Just !(toFullNames tn)) | False => pure True
  isJust <$> bindersAt openIndex cTy args
  where
    family : Term vs -> Maybe Name
    family (Bind _ _ (Pi {}) sc) = family sc
    family t = case getFn (stripWrap t) of Ref _ (TyCon _) n => Just n; _ => Nothing

||| Whether a constructor may build a value of a closed type.
export
mayBuild : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> ClosedTerm -> Name -> Core Bool
mayBuild ty cn = maybe (pure True) (\cTy => fitsType cTy ty) !(constructorType cn)

||| True when substituting the current branch's refined parameter values into
||| the enclosing function's telescope renders an erased indexed data parameter
||| uninhabited (zero constructors compatible by `mayBuild`).
public export
hasEmptyErasedWitness : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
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
      normDom <- normaliseTypeTerm rawDom
      (Ref _ (TyCon _) tn, dArgs@(_ :: _)) <- pure (unwindApp normDom) | _ => pure False
      if all (\case Erased _ _ => True; _ => False) dArgs then pure False else do
        defs <- get Ctxt
        Just (TCon _ _ _ _ _ (Just dcons@(_ :: _)) _) <- lookupDefExact !(toFullNames tn) defs.gamma | _ => pure False
        not <$> anyM (mayBuild normDom) dcons

    openAt : Opened -> List ClosedTerm -> Core (Bool, Opened)
    openAt opened [] = pure (False, opened)
    openAt (Settled empty) _ = pure (empty, Settled empty)
    openAt (Raw sz env ty) (v :: vs) = do
      Arrow sz env rig dom sc <- piHead sz env ty | NonPi => pure (False, Settled False)
      if isErased rig && !(isUninhabited (substs sz env (Core.Name.Scoped.embed dom))) then pure (True, Settled True)
        else map (Open sz env sc v) <$> openAt (Raw (suc sz) (v :: env) sc) vs
    openAt (Open sz env sc at rest) (v :: vs) =
      let keep = same at v || not (NatSet.elem 0 (freeIndicesSet 0 sc))
      in map (Open sz env sc v) <$> openAt (if keep then rest else Raw (suc sz) (v :: env) sc) vs

-- Two outer indices that name the same unshifted constructor binder agree.
-- Prefer the first other runtime variable in lexical order.
total
equalRefinement : List (Nat, Nat, Nat) -> LocalEnv vars -> (Nat, Nat, Nat) -> Maybe (Nat, UOpId, Ty)
equalRefinement pairs env (outIdx, bPos, Z) =
  let others = map fst (filter (\(ri, b, d) => ri /= outIdx && b == bPos && d == 0) pairs)
  in (outIdx,) <$> head' (mapMaybe (\ri => runtimeAt ri env) (sort others))
equalRefinement _ _ _ = Nothing

||| Resolve a source data constructor against a lowered `SumInfo`, mapping
||| certified sequence constructors onto their verified `List` carrier constructors.
public export
resolveSumCtor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 FC -> SumInfo -> Name -> Core (Either FrontErr (Maybe (CtorInfo, Name, List Bool)))
resolveSumCtor fc sinfo fullC = case find (\ci => ci.ctorName == fullC) sinfo.ctors of
  Just ci => ok (Just (ci, ci.ctorName, ci.erasedPos))
  Nothing => case !(lookupSequenceCtor fullC) of
    Left rej => failE (refuseSequenceRep fc rej)
    Right (Just (rep, role)) =>
      let (cName, _, srcEr) = sequenceCtorSpec rep role in
      ok (map (\ci => (ci, fullC, srcEr)) (find (\ci => ci.ctorName == cName) sinfo.ctors))
    Right Nothing => ok Nothing

-- A type index can identify a constructor on a different runtime
-- value from the one just matched. Establish the layout on the cell
-- actually projected, including closed type-family results.
export
projectIndexed : Loc -> SumInfo -> CtorInfo -> Nat -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
projectIndexed loc info ci slot cell b = case info.ctors of
  [_] => emitField loc ci slot cell b
  _ => do
    (actual, next) <- emitTag loc cell b
    let (expected, lit) = emitConst (CBits W32 Unsigned (cast ci.ctorId)) next
    (_, checked) <- emitGuardVal GuardTag CrashPremiseFalse loc actual [expected] lit
    emitField loc ci slot cell checked

||| Normalize all recorded equality witnesses (`LWitness`) in `lenv` and refine
||| any erased/static variable that becomes equal to a runtime variable by
||| constructor injectivity, iterating to a fixed point for transitive chains.
public export
refineFromEqWitnesses : {auto c : Ref Ctxt Defs} -> FC -> LocalEnv vars -> Core (LocalEnv vars)
refineFromEqWitnesses fc lenv =
  if not (hasEqWitnesses lenv) then pure lenv else step lenv
  where
    hasFunc : ClosedTerm -> Bool
    hasFunc tm = case stripWrap tm of
      Ref _ Func _ => True
      App _ f a    => hasFunc f || hasFunc a
      _            => False

    normSide : ClosedTerm -> Core ClosedTerm
    normSide t = if hasFunc t then normaliseFullTerm t else toFullNames t

    step : LocalEnv vars -> Core (LocalEnv vars)
    step cur = case collectEqWitnesses fc cur of
      [] => pure cur
      wits => do
        rawPairs <- concat <$> traverse (\(l, r) => [| injectiveEqualities (normSide l) (normSide r) |]) wits
        let eqPairs = map (\(a, b) => (derefIndex a cur, derefIndex b cur)) rawPairs
            newRefs = mapMaybe (\(outIdx, otherIdx) =>
                        if canRefineLocal outIdx cur then (outIdx,) <$> runtimeAt otherIdx cur else Nothing) eqPairs
        if isNil newRefs then pure cur else step (refineLocalEnv newRefs cur)

||| Refine lexical environment and constructor fields for a matched GADT constructor branch.
||| Returns `Nothing` when the constructor's index pattern conflicts with the scrutinee type.
public export
refineEnvForCtor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars ->
                   Name -> List LocalVal -> FnBuilder ->
                   Core (Either FrontErr (Maybe (LocalEnv vars, List LocalVal, List (Nat, Either Nat ClosedTerm), Maybe ClosedTerm, FnBuilder)))
refineEnvForCtor fc lenv scrutTyTerm fullC fVals bIn = do
  Just cTy <- constructorType fullC | Nothing => ok (Just (lenv, fVals, [], Nothing, bIn))
  let rawScrut = substStaticEnv lenv scrutTyTerm
  closedScrut0 <- normaliseTypeTerm rawScrut
  True <- fitsType cTy closedScrut0 | False => ok Nothing
  -- All three environments must see the same exposed index heads. A
  -- constructor can force a type family even when no bound refs remain.
  let normArgs : ClosedTerm -> Core ClosedTerm
      normArgs t0 = case unwindApp t0 of
        (h@(Ref _ (TyCon _) _), args@(_ :: _)) => do
          args' <- traverse (\a => case fst (unwindApp a) of
                     Ref _ Func _ => normaliseHead a
                     _            => pure a) args
          pure (foldl (\acc, x => App fc acc x) h args')
        _ => pure t0
  exposed <- normArgs closedScrut0
  let stBinds = (meeting cTy exposed).binds
  let fillStatic : Nat -> List LocalVal -> List LocalVal
      fillStatic _ []              = []
      fillStatic i (VErased :: rs) = maybe VErased VStatic (lookup i stBinds) :: fillStatic (S i) rs
      fillStatic i (VRuntime u TUnit :: rs) =
        maybe (VRuntime u TUnit) (VRefined u TUnit) (lookup i stBinds) :: fillStatic (S i) rs
      fillStatic i (v :: rs)       = v :: fillStatic (S i) rs
  let fVals' = fillStatic 0 fVals
  normScrut0 <- normaliseTypeTerm (closeWithIndexRefs fc lenv scrutTyTerm)
  normScrut <- normArgs normScrut0
  normRef0 <- normaliseTypeTerm (closeWithRefinedRefs fc lenv scrutTyTerm)
  normRef <- normArgs normRef0
  let byIndex = meeting cTy normScrut
      refined = meeting cTy normRef
      met = byIndex <+> refined
      pairs = refinements met
      eqPairs = map (\(a, b) => (derefIndex a lenv, derefIndex b lenv)) (equalities byIndex ++ equalities refined)
      deferredEqs =
        map (\(a, b) => (Ref fc Bound (MN (known Kx) (cast a)), Ref fc Bound (MN (known Kx) (cast b))))
            (nubBy (==) (filter (\(a, b) => a < b) eqPairs))
      buildFromFields : List (Nat, Nat, Nat) -> FnBuilder -> Either FrontErr (List (Nat, UOpId, Ty), FnBuilder)
      buildFromFields [] b = Right ([], b)
      buildFromFields ((outIdx, bPos, d) :: ps) b = do
        (rest, b1) <- buildFromFields ps b
        case (d, getAt bPos fVals >>= rtValOf) of
          (Z, Just (u, t)) => Right ((outIdx, u, t) :: rest, b1)
          (_, Just (u, TBig)) => do
            (pu, b2) <- emitPredN fc d u b1
            Right ((outIdx, pu, TBig) :: rest, b2)
          _ => Right (rest, b1)
  Right (fromFields, bOut) <- pure (buildFromFields pairs bIn) | Left err => failE err
  let eqRefined = mapMaybe (\(outIdx, otherIdx) => (outIdx,) <$> runtimeAt otherIdx lenv) eqPairs
      known = fromFields ++ mapMaybe (equalRefinement pairs lenv) pairs ++ eqRefined
  let resolveExtract : List (Nat, Nat, Nat) -> FnBuilder -> Core (Either FrontErr (List (Nat, UOpId, Ty), FnBuilder))
      resolveExtract [] b = ok ([], b)
      resolveExtract ((outIdx, bPos, d) :: ps) b = do
        Right (rest, b1) <- resolveExtract ps b | Left err => failE err
        let skip = ok (rest, b1)
        if d /= 0 || isJust (lookup outIdx known) then skip else do
          Just (rtIdx, _, cn, argIdx, nCArgs) <- pure (find (\(ri, bp, _, _, _) => bp == bPos && isJust (runtimeAt ri lenv)) met.splits) | Nothing => skip
          case runtimeAt rtIdx lenv of
            Just (u, TSum sid) => do
              fullCn <- toFullNames cn; st <- get LSt
              Just sinfo <- pure (lookup (cast sid) st.sumInfos) | Nothing => skip
              bindL (resolveSumCtor fc sinfo fullCn) $ \case
                Nothing => skip
                Just (ci, _, erasedMask) =>
                  let trimE = drop (minus (length erasedMask) nCArgs) erasedMask
                      rtBefore = length (filter not (take argIdx trimE)) in
                  case (getAt argIdx trimE, getAt rtBefore ci.fieldTys) of
                    (Just False, Just fTy) => bindL (pure (projectIndexed (fcToLoc fc) sinfo ci rtBefore u b1)) $ \(fUid, b2) => ok ((outIdx, fUid, fTy) :: rest, b2)
                    _ => skip
            Just (u, TBig) => case knownRoot (dropAllNS !(toFullNames cn)) of
              Just KS => bindL (pure (emitBuiltin (fcToLoc fc) SymBigPred [u] b1)) $ \(pu, b2) => ok ((outIdx, pu, TBig) :: rest, b2)
              _       => skip
            _ => skip
  bindL (resolveExtract pairs bOut) $ \(fromExt, bOut2) =>
    let refEnv0 = addEqWitnesses deferredEqs (refineLocalEnv (known ++ fromExt) lenv) in
    ok (Just (refEnv0, fVals', indexLinks byIndex, Just cTy, bOut2))

quoteClosedArg : {auto c : Ref Ctxt Defs} -> (FC, Closure []) -> Core ClosedTerm
quoteClosedArg (_, cl) = quoteCleared !(get Ctxt) Env.empty cl >>= toFullNames

quoteStaticArgs : {auto c : Ref Ctxt Defs} -> List (FC, Closure []) -> Core (Maybe (List LocalVal))
quoteStaticArgs args = Just . map VStatic <$> traverse quoteClosedArg args

||| Whether an alternative is neither matched nor missed: a type that does not
||| compute, or an arrow against a function type it does not decide.
public export
undecided : {auto c : Ref Ctxt Defs} -> NF [] -> CaseAlt' t vars -> Core Bool
undecided (NApp {}) (ConCase {}) = pure True
undecided (NForce {}) (ConCase {}) = pure True
undecided (NErased {}) (ConCase {}) = pure True
undecided (NBind _ _ (Pi _ r e _) _) (ConCase cname _ _ _) = (\f => f == knownUN KArrow && not (plainArrow r e)) <$> toFullNames cname
undecided _ _ = pure False

||| Match one static `CaseAlt'` against a normalised compile-time value `NF []`,
||| returning the list of `LocalVal` bindings for the alternative when it matches.
public export
matchStaticAlt : {auto c : Ref Ctxt Defs} -> {0 t : Scoped} ->
                 FC -> NF [] -> CaseAlt' t vars -> Core (Maybe (List LocalVal))
matchStaticAlt _ _ (DefaultCase _) = pure (Just [])
matchStaticAlt _ (NDCon _ dname dtag _ dargs) (ConCase cname ctag _ _) = do
  if !(toFullNames dname) == !(toFullNames cname) || dtag == ctag
    then quoteStaticArgs dargs else pure Nothing
matchStaticAlt _ (NTCon _ tname _ targs) (ConCase cname _ _ _) = do
  if !(toFullNames tname) == !(toFullNames cname)
    then quoteStaticArgs targs else pure Nothing
matchStaticAlt _ (NType _ _) (ConCase cname _ cargs _) =
  (\f => if f == knownUN KType then Just (replicate (length cargs) VErased) else Nothing) <$> toFullNames cname
matchStaticAlt _ (NPrimVal _ (PrT pt)) (ConCase cname _ cargs _) =
  (\f => if f == knownUN (primTypeKnown pt) then Just (replicate (length cargs) VErased) else Nothing) <$> toFullNames cname
matchStaticAlt fc v@(NBind _ _ (Pi {}) _) (ConCase cname _ cargs _) = do
  True <- (== knownUN KArrow) <$> toFullNames cname | False => pure Nothing
  qPi <- quoteCleared !(get Ctxt) Env.empty v >>= toFullNames
  pure $ Just $ case qPi of
    Bind _ _ (Pi _ _ _ d) c => [VStatic d, VStatic (subst (Erased fc Placeholder) c)]
    _                       => replicate (length cargs) VErased
matchStaticAlt _ (NPrimVal _ vc) (ConstCase cc _) = pure (if vc == cc then Just [] else Nothing)
matchStaticAlt fc (NDelay _ _ tyCl argCl) (DelayCase _ _ _) =
  (\qTy, qArg => Just [VStatic qTy, VStatic qArg]) <$> quoteClosedArg (fc, tyCl) <*> quoteClosedArg (fc, argCl)
matchStaticAlt _ _ _ = pure Nothing
