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

||| Project all non-erased fields of a matched constructor arm, keeping
||| constructor ID, erased positions, and field types tied to `CtorInfo`.
||| Returns `Nothing` if `erasedPos` and `fieldTys` disagree instead of fabricating `VErased`.
public export total
bindConFields : Nat -> CtorInfo -> UOpId -> FnBuilder -> Maybe (List LocalVal, FnBuilder)
bindConFields sid ci scrut = go ci.erasedPos ci.fieldTys 0
  where
    go : List Bool -> List Ty -> Nat -> FnBuilder -> Maybe (List LocalVal, FnBuilder)
    go [] [] _ b = Just ([], b)
    go (True :: es) tys fidx b0 = do
      (rest, b1) <- go es tys fidx b0
      Just (VErased :: rest, b1)
    go (False :: es) (fty :: tys) fidx b0 = do
      let (fUid, b1) = emitField sid ci.ctorId fidx fty scrut b0
      (rest, b2) <- go es tys (S fidx) b1
      Just (vRt fUid fty :: rest, b2)
    go _ _ _ _ = Nothing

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

hasBoundRef : Term vs -> Bool
hasBoundRef (Ref _ Bound _)       = True
hasBoundRef (App _ f a)           = hasBoundRef f || hasBoundRef a
hasBoundRef (As _ _ _ p)          = hasBoundRef p
hasBoundRef (Erased _ (Dotted p)) = hasBoundRef p
hasBoundRef _                     = False

public export total
emitPredN : Nat -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitPredN Z     u b = (u, b)
emitPredN (S d) u b = let (p, b1) = emitBuiltin SymBigPred [u] b in emitPredN d p b1

public export
emitUnmatchedCrash : FC -> FnBuilder -> LowerM RegionEnd
emitUnmatchedCrash fc b = do
  st <- get LSt
  let cause = if st.inCovering then CrashPremiseFalse else CrashNoClauseMatched
  ok (InstCrash cause (crashLoc st fc), [], b)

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
  case st.curFnTy of
    Nothing => pure False
    Just fnTy =>
      let ss = localSubsts lenv
          pVals = drop (minus (length ss) st.curFnArity) ss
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

||| Refine lexical environment and constructor fields for a matched GADT constructor branch.
||| Returns `Nothing` when the constructor's index pattern conflicts with the scrutinee type.
public export
refineEnvForCtor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars ->
                   Name -> List LocalVal -> FnBuilder -> Core (Maybe (LocalEnv vars, List LocalVal, List (Nat,Nat), FnBuilder))
refineEnvForCtor fc lenv scrutTyTerm fullC fVals bIn = do
  defs <- get Ctxt
  Just cdef <- lookupCtxtExact fullC defs.gamma | Nothing => pure (Just (lenv, fVals, [], bIn))
  cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
  let rawScrut = substStaticEnv lenv scrutTyTerm
  closedScrut0 <- normaliseTypeTerm rawScrut
  True <- ctorIndexCompat cTy closedScrut0 | False => pure Nothing
  let stBinds = collectCtorStaticBinds cTy closedScrut0 ++ collectCtorStaticBinds cTy rawScrut
  let fillStatic : Nat -> List LocalVal -> List LocalVal
      fillStatic _ []              = []
      fillStatic i (VErased :: rs) = maybe VErased VStatic (lookup i stBinds) :: fillStatic (S i) rs
      fillStatic i (v :: rs)       = v :: fillStatic (S i) rs
  let fVals' = fillStatic 0 fVals
  normScrut0 <- normaliseTypeTerm (closeWithIndexRefs fc lenv scrutTyTerm)
  normScrut <- case unwindApp normScrut0 of
    (h@(Ref _ (TyCon _) _), args@(_ :: _)) => do
      args' <- traverse (\a => case fst (unwindApp a) of
                 Ref _ Func _ => if hasBoundRef a then normaliseTypeTerm a else pure a
                 _            => pure a) args
      pure (foldl (\acc, x => App fc acc x) h args')
    _ => pure normScrut0
  let pairs  = collectCtorRefinements cTy normScrut ++ collectCtorRefinements cTy scrutTyTerm
      rtVars = collectRuntimeVars lenv
      buildFromFields : List (Nat, Nat, Nat) -> FnBuilder -> (List (Nat, UOpId, Ty), FnBuilder)
      buildFromFields [] b = ([], b)
      buildFromFields ((outIdx, bPos, d) :: ps) b =
        let (rest, b1) = buildFromFields ps b in
        case getAt bPos fVals >>= rtValOf of
          Just (u, t) =>
            if d == 0 then ((outIdx, u, t) :: rest, b1)
            else if t == TBig then let (pu, b2) = emitPredN d u b1 in ((outIdx, pu, TBig) :: rest, b2)
            else (rest, b1)
          Nothing => (rest, b1)
  let (fromFields, bOut) = buildFromFields pairs bIn
  let known = fromFields ++ mapMaybe (equalRefinement pairs rtVars) pairs
  let exts = collectCtorExtractions cTy normScrut ++ collectCtorExtractions cTy scrutTyTerm
  let resolveExtract : List (Nat, Nat, Nat) -> FnBuilder -> Core (List (Nat, UOpId, Ty), FnBuilder)
      resolveExtract [] b = pure ([], b)
      resolveExtract ((outIdx, bPos, d) :: ps) b = do
        (rest, b1) <- resolveExtract ps b
        if d /= 0 || isJust (lookup outIdx known)
          then pure (rest, b1)
          else case find (\(ri, bp, _, _, _) => bp == bPos && isJust (lookup ri rtVars)) exts of
          Nothing => pure (rest, b1)
          Just (rtIdx, _, cn, argIdx, nCArgs) =>
            case lookup rtIdx rtVars of
              Just (u, TSum sid) => do
                fullCn <- toFullNames cn
                st <- get LSt
                let Just sinfo = lookup (cast sid) st.sumInfos | Nothing => pure (rest, b1)
                case find (\ci => ci.ctorName == fullCn) sinfo.ctors of
                  Just ci =>
                    let trimE    = drop (minus (length ci.erasedPos) nCArgs) ci.erasedPos
                        rtBefore = length (filter not (take argIdx trimE))
                    in case (getAt argIdx trimE, getAt rtBefore ci.fieldTys) of
                         (Just False, Just fTy) =>
                           let (fUid, b2) = emitField sid ci.ctorId rtBefore fTy u b1
                           in pure ((outIdx, fUid, fTy) :: rest, b2)
                         _ => pure (rest, b1)
                  Nothing => pure (rest, b1)
              Just (u, TBig) => do
                fullCn <- toFullNames cn
                case knownRoot (dropAllNS fullCn) of
                  Just KS => let (pu, b2) = emitBuiltin SymBigPred [u] b1 in pure ((outIdx, pu, TBig) :: rest, b2)
                  _       => pure (rest, b1)
              _ => pure (rest, b1)
  (fromExt, bOut2) <- resolveExtract pairs bOut
  pure (Just (refineLocalEnv (known ++ fromExt) lenv, fVals', indexLinks cTy normScrut, bOut2))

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
