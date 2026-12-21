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
import Front.Lower.State
import Front.Prims.Arith
import Front.Representation.Sequence
import Libraries.Data.IntMap
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

public export total
constToSwitchKey : Constant -> Maybe Integer
constToSwitchKey (I n) = Just (cast n);   constToSwitchKey (I8 n) = Just (cast n);  constToSwitchKey (I16 n) = Just (cast n)
constToSwitchKey (I32 n) = Just (cast n); constToSwitchKey (I64 n) = Just (cast n); constToSwitchKey (B8 n) = Just (cast n)
constToSwitchKey (B16 n) = Just (cast n); constToSwitchKey (B32 n) = Just (cast n); constToSwitchKey (B64 n) = Just (cast n)
constToSwitchKey (Ch c) = Just (cast (ord c)); constToSwitchKey _ = Nothing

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
  let cause = if st.activeFn.inCovering then CrashPremiseFalse else CrashNoClauseMatched
  ok (CrashAt cause (crashLoc st fc), b)

||| Check whether a constructor's return-type indices are compatible with a closed scrutinee type.
public export
ctorIndexCompat : {auto c : Ref Ctxt Defs} -> ClosedTerm -> ClosedTerm -> Core Bool
ctorIndexCompat cTy closedScrut = peelAndGo cTy closedScrut
  where
    normClosed : ClosedTerm -> Core ClosedTerm
    normClosed t = case fst (unwindApp t) of Ref _ Func _ => normaliseFullTerm t; _ => pure t

    goArgs : {0 vs : Scope} -> List (Term vs) -> List ClosedTerm -> Core Bool
    compatArg : {0 vs : Scope} -> Term vs -> ClosedTerm -> Core Bool

    etaTerm : {0 vs : Scope} -> Term vs -> Term vs
    etaTerm tm@(Bind _ _ (Lam {}) (App _ f (Local _ _ 0 _))) =
      if not (elem 0 (freeIndicesTerm 0 f)) then etaTerm (subst (Erased EmptyFC Placeholder) f) else tm
    etaTerm t = t

    unfoldFuncLam : {0 vs : Scope} -> Term vs -> Core (Term vs)
    unfoldFuncLam tm@(Ref _ Func fn) = do
      defs <- get Ctxt
      fullN <- toFullNames fn
      case !(lookupCtxtExact fullN defs.gamma) of
        Just gd => case gd.definition of
          PMDef _ [] body => walkTree body (\leaf, tree => case tree of
            STerm _ rhs => Core.Name.Scoped.embed <$> (leafTerm leaf rhs >>= toFullNames >>= normClosed)
            _ => pure tm)
          PMDef _ [p0] body => walkTree body (\leaf, tree => case tree of
            STerm _ rhs => do
              rhsTm <- leafTerm leaf rhs >>= toFullNames
              let lamClosed : ClosedTerm =
                    Bind EmptyFC p0 (Lam EmptyFC top Explicit (Erased EmptyFC Placeholder)) rhsTm
              pure (Core.Name.Scoped.embed lamClosed)
            _ => pure tm)
          _ => pure tm
        Nothing => pure tm
    unfoldFuncLam tm = pure tm

    compatArg pat0 val0 = do
      pat1 <- unfoldFuncLam (etaTerm pat0)
      val1 <- normClosed (etaTerm val0) >>= unfoldFuncLam
      let pat = etaTerm pat1
          val = etaTerm val1
          (ph, pArgs) = unwindApp pat
          (vh, vArgs) = unwindApp val
      case (ph, vh) of
        (Ref _ (TyCon _) pn, Ref _ (TyCon _) vn) => do
          pFull <- toFullNames pn; vFull <- toFullNames vn
          if pFull == vFull && length pArgs == length vArgs then goArgs pArgs vArgs else pure False
        (Ref _ (DataCon pt _) _, Ref _ (DataCon vt _) _) =>
          if pt == vt && length pArgs == length vArgs then goArgs pArgs vArgs else pure False
        (Ref _ (TyCon _) _, Bind _ _ (Lam {}) _) => pure False
        (Bind _ _ (Lam {}) _, Ref _ (TyCon _) _) => pure False
        (Bind _ _ (Lam {}) pSc, Bind _ _ (Lam {}) vSc) =>
          compatArg pSc (subst (Erased EmptyFC Placeholder) vSc)
        (Ref _ (TyCon _) _, PrimVal _ _)         => pure False
        (PrimVal _ _, Ref _ (TyCon _) _)         => pure False
        (PrimVal _ c1, PrimVal _ c2)             => pure (c1 == c2)
        _                                        => pure True

    goArgs (p :: ps) (v :: vs) = do ok1 <- compatArg p v; if ok1 then goArgs ps vs else pure False
    goArgs _ _                 = pure True

    peelAndGo : {0 vs : Scope} -> Term vs -> ClosedTerm -> Core Bool
    peelAndGo (Bind _ _ (Pi {}) sc) scrut = peelAndGo sc scrut
    peelAndGo tm scrut =
      let (ch, cArgs) = unwindApp tm
          (sh, sArgs) = unwindApp scrut
      in case (ch, sh) of
           (Ref _ (TyCon _) cn, Ref _ (TyCon _) sn) => do
             cFull <- toFullNames cn; sFull <- toFullNames sn
             if cFull == sFull && length cArgs == length sArgs then goArgs cArgs sArgs else pure True
           _ => pure True

||| True when substituting the current branch's refined parameter values into
||| the enclosing function's telescope renders an erased indexed data parameter
||| uninhabited (zero constructors compatible under `ctorIndexCompat`).
public export
hasEmptyErasedWitness : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        LocalEnv vars -> Core Bool
hasEmptyErasedWitness lenv = do
  st <- get LSt
  case st.activeFn.curFnTy of
    Nothing => pure False
    Just fnTy =>
      let ss = localSubsts lenv
          pVals = drop (minus (length ss) st.activeFn.curFnArity) ss
      in walkTele fnTy pVals
  where
    isPlaceholder : ClosedTerm -> Bool
    isPlaceholder (Erased _ _) = True
    isPlaceholder _            = False

    anyCtorCompat : ClosedTerm -> List Name -> Core Bool
    anyCtorCompat _ [] = pure False
    anyCtorCompat domTy (cn :: rs) = do
      defs <- get Ctxt
      fullC <- toFullNames cn
      Just cdef <- lookupCtxtExact fullC defs.gamma | Nothing => pure True
      cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
      if !(ctorIndexCompat cTy domTy) then pure True else anyCtorCompat domTy rs

    isUninhabited : ClosedTerm -> Core Bool
    isUninhabited rawDom = case unwindApp !(normaliseTypeTerm rawDom) of
      (Ref _ (TyCon _) tn, dArgs@(_ :: _)) =>
        if all isPlaceholder dArgs then pure False
        else do defs <- get Ctxt; fullT <- toFullNames tn
                case !(lookupCtxtExact fullT defs.gamma) of
                  Just tdef => case tdef.definition of
                    TCon _ _ _ _ _ (Just dcons@(_ :: _)) _ => not <$> anyCtorCompat !(normaliseTypeTerm rawDom) dcons
                    _ => pure False
                  Nothing => pure False
      _ => pure False

    walkTele : ClosedTerm -> List ClosedTerm -> Core Bool
    walkTele _ [] = pure False
    walkTele rawTy (v :: vs) = case !(normaliseTypeTerm rawTy) of
      Bind _ _ (Pi _ rig _ dom) sc =>
        if isErased rig then if !(isUninhabited dom) then pure True else walkTele (subst v sc) vs
        else walkTele (subst v sc) vs
      _ => pure False

-- Two outer indices that name the same unshifted constructor binder agree.
-- Prefer the first other runtime variable in lexical order.
total
equalRefinement : List (Nat, Nat, Nat) -> List (Nat, UOpId, Ty) ->
                  (Nat, Nat, Nat) -> Maybe (Nat, UOpId, Ty)
equalRefinement pairs ((ri, u, t) :: rs) p@(outIdx, bPos, Z) =
  if ri /= outIdx && elem (ri, bPos, 0) pairs then Just (outIdx, u, t)
  else equalRefinement pairs rs p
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
    hasFunc (Ref _ Func _) = True
    hasFunc (App _ f a) = hasFunc f || hasFunc a
    hasFunc (As _ _ _ p) = hasFunc p
    hasFunc (Erased _ (Dotted p)) = hasFunc p
    hasFunc _ = False

    normSide : ClosedTerm -> Core ClosedTerm
    normSide t = if hasFunc t then normaliseFullTerm t else toFullNames t

    resolveWit : (ClosedTerm, ClosedTerm) -> Core (List (Nat, Nat))
    resolveWit (lhs, rhs) = do
      l' <- normSide lhs
      r' <- normSide rhs
      pure (injectiveEqualities l' r')

    step : LocalEnv vars -> Core (LocalEnv vars)
    step cur = case collectEqWitnesses fc cur of
      [] => pure cur
      wits => do
        rawPairs <- concat <$> traverse resolveWit wits
        let eqPairs = map (\(a, b) => (derefIndex a cur, derefIndex b cur)) rawPairs
            rtVars = collectRuntimeVars cur
            newRefs = mapMaybe (\(outIdx, otherIdx) =>
                        if not (canRefineLocal outIdx cur) then Nothing
                        else map (\(u, t) => (outIdx, u, t)) (lookup otherIdx rtVars)) eqPairs
        case newRefs of
          [] => pure cur
          _ => step (refineLocalEnv newRefs cur)

||| Refine lexical environment and constructor fields for a matched GADT constructor branch.
||| Returns `Nothing` when the constructor's index pattern conflicts with the scrutinee type.
public export
refineEnvForCtor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars ->
                   Name -> List LocalVal -> FnBuilder ->
                   Core (Either FrontErr (Maybe (LocalEnv vars, List LocalVal, List (Nat, Either Nat ClosedTerm), Maybe ClosedTerm, FnBuilder)))
refineEnvForCtor fc lenv scrutTyTerm fullC fVals bIn = do
  defs <- get Ctxt
  Just cdef <- lookupCtxtExact fullC defs.gamma | Nothing => ok (Just (lenv, fVals, [], Nothing, bIn))
  cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
  let rawScrut = substStaticEnv lenv scrutTyTerm
  closedScrut0 <- normaliseTypeTerm rawScrut
  True <- ctorIndexCompat cTy closedScrut0 | False => ok Nothing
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
  let stBinds = collectCtorStaticBinds cTy exposed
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
  let pairs  = collectCtorRefinements cTy normScrut ++ collectCtorRefinements cTy normRef ++ collectCtorRefinements cTy scrutTyTerm
      rawEqPairs = collectCtorEqualities cTy normScrut ++ collectCtorEqualities cTy normRef ++ collectCtorEqualities cTy scrutTyTerm
      eqPairs = map (\(a, b) => (derefIndex a lenv, derefIndex b lenv)) rawEqPairs
      deferredEqs =
        map (\(a, b) => (Ref fc Bound (MN (known Kx) (cast a)), Ref fc Bound (MN (known Kx) (cast b))))
            (nubBy (==) (filter (\(a, b) => a < b) eqPairs))
      rtVars = collectRuntimeVars lenv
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
  let eqRefined = mapMaybe (\(outIdx, otherIdx) =>
        map (\(u, t) => (outIdx, u, t)) (lookup otherIdx rtVars)) eqPairs
      known = fromFields ++ mapMaybe (equalRefinement pairs rtVars) pairs ++ eqRefined
  let exts = collectCtorExtractions cTy normScrut ++ collectCtorExtractions cTy scrutTyTerm
  let resolveExtract : List (Nat, Nat, Nat) -> FnBuilder -> Core (Either FrontErr (List (Nat, UOpId, Ty), FnBuilder))
      resolveExtract [] b = ok ([], b)
      resolveExtract ((outIdx, bPos, d) :: ps) b = do
        Right (rest, b1) <- resolveExtract ps b | Left err => failE err
        if d /= 0 || isJust (lookup outIdx known)
          then ok (rest, b1)
          else case find (\(ri, bp, _, _, _) => bp == bPos && isJust (lookup ri rtVars)) exts of
          Nothing => ok (rest, b1)
          Just (rtIdx, _, cn, argIdx, nCArgs) =>
            case lookup rtIdx rtVars of
              Just (u, TSum sid) => do
                fullCn <- toFullNames cn
                st <- get LSt
                let Just sinfo = lookup (cast sid) st.sumInfos | Nothing => ok (rest, b1)
                bindL (resolveSumCtor fc sinfo fullCn) $ \case
                  Nothing => ok (rest, b1)
                  Just (ci, _, erasedMask) =>
                    let trimE    = drop (minus (length erasedMask) nCArgs) erasedMask
                        rtBefore = length (filter not (take argIdx trimE))
                    in case (getAt argIdx trimE, getAt rtBefore ci.fieldTys) of
                         (Just False, Just fTy) =>
                           bindL (pure (projectIndexed (fcToLoc fc) sinfo ci rtBefore u b1)) $ \(fUid, b2) =>
                             ok ((outIdx, fUid, fTy) :: rest, b2)
                         _ => ok (rest, b1)
              Just (u, TBig) => do
                fullCn <- toFullNames cn
                case knownRoot (dropAllNS fullCn) of
                  Just KS => bindL (pure (emitBuiltin (fcToLoc fc) SymBigPred [u] b1)) $ \(pu, b2) =>
                               ok ((outIdx, pu, TBig) :: rest, b2)
                  _       => ok (rest, b1)
              _ => ok (rest, b1)
  bindL (resolveExtract pairs bOut) $ \(fromExt, bOut2) =>
    let refEnv0 = addEqWitnesses deferredEqs (refineLocalEnv (known ++ fromExt) lenv) in
    ok (Just (refEnv0, fVals', indexLinks cTy normScrut, Just cTy, bOut2))

quoteClosedArg : {auto c : Ref Ctxt Defs} -> (FC, Closure []) -> Core ClosedTerm
quoteClosedArg (_, cl) = do
  defs <- get Ctxt
  quote (clearDefs defs) Env.empty cl >>= toFullNames

||| Match one static `CaseAlt'` against a normalised compile-time value `NF []`,
||| returning the list of `LocalVal` bindings for the alternative when it matches.
public export
matchStaticAlt : {auto c : Ref Ctxt Defs} -> {0 t : Scoped} ->
                 FC -> NF [] -> CaseAlt' t vars -> Core (Maybe (List LocalVal))
matchStaticAlt _ _ (DefaultCase _) = pure (Just [])
matchStaticAlt _ (NDCon _ dname dtag _ dargs) (ConCase cname ctag cargs _) = do
  fullD <- toFullNames dname
  fullC <- toFullNames cname
  if fullD == fullC || dtag == ctag
    then do
      qArgs <- traverse quoteClosedArg dargs
      pure (Just (map VStatic (drop (minus (length qArgs) (length cargs)) qArgs)))
    else pure Nothing
matchStaticAlt _ (NTCon _ tname _ targs) (ConCase cname _ cargs _) = do
  fullT <- toFullNames tname
  fullC <- toFullNames cname
  if fullT == fullC
    then do
      qArgs <- traverse quoteClosedArg targs
      pure (Just (map VStatic (drop (minus (length qArgs) (length cargs)) qArgs)))
    else pure Nothing
matchStaticAlt _ (NType _ _) (ConCase cname _ cargs _) = do
  fullC <- toFullNames cname
  pure (if fullC == knownUN KType then Just (replicate (length cargs) VErased) else Nothing)
matchStaticAlt _ (NPrimVal _ (PrT pt)) (ConCase cname _ cargs _) = do
  fullC <- toFullNames cname
  pure (if fullC == knownUN (primTypeKnown pt) then Just (replicate (length cargs) VErased) else Nothing)
matchStaticAlt fc v@(NBind _ _ (Pi {}) _) (ConCase cname _ cargs _) = do
  fullC <- toFullNames cname
  if fullC == knownUN KArrow
    then do
      defs <- get Ctxt
      qPi <- quote (clearDefs defs) Env.empty v >>= toFullNames
      let arrowArgs = case qPi of
                        Bind _ _ (Pi _ _ _ d) c => [VStatic d, VStatic (subst (Erased fc Placeholder) c)]
                        _                       => replicate (length cargs) VErased
      pure (Just arrowArgs)
    else pure Nothing
matchStaticAlt _ (NPrimVal _ vc) (ConstCase cc _) = pure (if vc == cc then Just [] else Nothing)
matchStaticAlt fc (NDelay _ _ tyCl argCl) (DelayCase _ _ _) = do
  qTy <- quoteClosedArg (fc, tyCl)
  qArg <- quoteClosedArg (fc, argCl)
  pure (Just [VStatic qTy, VStatic qArg])
matchStaticAlt _ _ _ = pure Nothing
