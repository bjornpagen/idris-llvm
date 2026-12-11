-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Relevant-parameter fixpoint analysis and higher-order type-parameter extraction.
module Front.Lower.RelParam

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.String
import Front.Lower.Env
import Front.Lower.State
import Front.Prims.Types
import Libraries.Data.NatSet

%default covering

relCacheKey : Name -> List (Nat, ClosedTerm) -> String
relCacheKey fullN []       = canonicalNameKey fullN
relCacheKey fullN instArgs =
  canonicalNameKey fullN ++ "#" ++ joinBy "," (map (\(i, t) => show i ++ "=" ++ termKey t) instArgs)

||| Positions in a TyCon's Pi telescope whose domain is itself a function.
hoParamPositions : {auto c : Ref Ctxt Defs} -> Nat -> ClosedTerm -> Core NatSet
hoParamPositions i rawTy = do
  ty <- normaliseTypeTerm rawTy
  case ty of
    Bind _ _ (Pi _ _ _ dom) sc => do
      ndom <- normaliseTypeTerm dom
      let isHo = case ndom of Bind _ _ (Pi {}) _ => True; _ => False
      rest <- hoParamPositions (S i) (subst (Erased EmptyFC Placeholder) sc)
      pure (if isHo then NatSet.insert i rest else rest)
    _ => pure NatSet.empty

public export
extractHoInst : {auto c : Ref Ctxt Defs} -> Name -> List (Nat, ClosedTerm) -> List (Term vars) ->
                Core (List (Nat, ClosedTerm))
extractHoInst fullN hoBinds args = do
  defs <- get Ctxt
  Just tdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure []
  hoPos <- hoParamPositions 0 tdef.type
  if isNil (toList hoPos) then pure [] else go 0 hoPos args
  where
    normRef : FC -> NameType -> Name -> Core ClosedTerm
    normRef fc nt n = toFullNames n >>= normaliseHead . Ref fc nt

    go : Nat -> NatSet -> List (Term vars) -> Core (List (Nat, ClosedTerm))
    go _ _ [] = pure []
    go i hoPos (a :: as) = do
      rest <- go (S i) hoPos as
      if not (NatSet.elem i hoPos)
        then pure rest
        else case a of
        Local _ _ k _ => pure (maybe rest (\v => (i, v) :: rest) (lookup k hoBinds))
        Ref fc nt n   => (\v => (i, v) :: rest) <$> normRef fc nt n
        Bind lfc lx (Lam bfc rig _ _) (Local vfc nt 0 _) =>
          pure ((i, Bind lfc lx (Lam bfc rig Explicit (Erased EmptyFC Placeholder)) (Local vfc nt 0 First)) :: rest)
        Bind lfc lx (Lam bfc rig _ _) body =>
          if not (elem 0 (freeIndicesTerm 0 body))
            then pure ((i, Bind lfc lx (Lam bfc rig Explicit (Erased EmptyFC Placeholder)) (Erased EmptyFC Placeholder)) :: rest)
            else case body of
              App _ (Ref fc nt n) (Local _ _ 0 _) => (\v => (i, v) :: rest) <$> normRef fc nt n
              _ => pure rest
        _ => pure rest

public export
extractHoInstClosed : {auto c : Ref Ctxt Defs} -> Name -> List ClosedTerm -> Core (List (Nat, ClosedTerm))
extractHoInstClosed fullN args = do
  defs <- get Ctxt
  Just tdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure []
  hoPos <- hoParamPositions 0 tdef.type
  if isNil (toList hoPos) then pure [] else go 0 hoPos args
  where
    go : Nat -> NatSet -> List ClosedTerm -> Core (List (Nat, ClosedTerm))
    go _ _ [] = pure []
    go i hoPos (a :: as) = do
      rest <- go (S i) hoPos as
      if NatSet.elem i hoPos then (\v => (i, v) :: rest) <$> normaliseHead a else pure rest

data RelBatch : Type where

RelEntry : Type
RelEntry = (String, List (Nat, ClosedTerm), NatSet, List Name)

mutual
  discoverRelPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   {auto rb : Ref RelBatch (List RelEntry)} ->
                   Name -> List (Nat, ClosedTerm) -> Core NatSet
  discoverRelPos fullN instArgs = do
    st <- get LSt
    let key = relCacheKey fullN instArgs
    case lookup key st.relParamMap of
      Just cached => pure cached
      Nothing => do
        defs <- get Ctxt
        Just tdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure NatSet.empty
        case tdef.definition of
          TCon _ paramPos _ fl _ mCons _ =>
            if fl.external
              then do
                st' <- get LSt
                put LSt ({ relParamMap $= insert key paramPos } st')
                pure paramPos
              else do
                let dcons = fromMaybe [] mCons
                put LSt ({ relParamMap $= insert key NatSet.empty } st)
                bs <- get RelBatch
                put RelBatch ((key, instArgs, paramPos, dcons) :: bs)
                rel1 <- scanCtorsRel instArgs paramPos dcons NatSet.empty
                st' <- get LSt
                put LSt ({ relParamMap $= insert key rel1 } st')
                pure rel1
          _ => pure NatSet.empty

  scanCtorsRel : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 {auto rb : Ref RelBatch (List RelEntry)} ->
                 List (Nat, ClosedTerm) -> NatSet -> List Name -> NatSet -> Core NatSet
  scanCtorsRel _ _ [] acc = pure acc
  scanCtorsRel instArgs ppos (cn :: cns) acc = do
    defs <- get Ctxt
    fullC <- toFullNames cn
    Just cdef <- lookupCtxtExact fullC defs.gamma | Nothing => scanCtorsRel instArgs ppos cns acc
    cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
    let (depth, retArgs) = peelCtorRet 0 cTy
    let barePairs = bareBinderPairs 0 depth retArgs
    let allPairs  = barePairs ++ idxBinderPairs (map snd barePairs) 0 depth retArgs
    acc' <- walkCtorBinders barePairs allPairs 0 cTy acc
    scanCtorsRel instArgs ppos cns acc'
    where
      peelCtorRet : {0 vs : Scope} -> Nat -> Term vs -> (Nat, List (Maybe Nat, List Nat))
      peelCtorRet d (Bind _ _ (Pi {}) sc) = peelCtorRet (S d) sc
      peelCtorRet d tm =
        (d, map (\a => (case a of Local _ _ dbIdx _ => Just dbIdx; _ => Nothing,
                        nubNat (freeIndicesTerm 0 a))) (snd (unwindApp tm)))

      bareBinderPairs : Nat -> Nat -> List (Maybe Nat, List Nat) -> List (Nat, Nat)
      bareBinderPairs _ _ [] = []
      bareBinderPairs argIdx depth ((mDb, _) :: rs) =
        let rest = bareBinderPairs (S argIdx) depth rs in
        maybe rest (\dbIdx => (argIdx, minus (minus depth 1) dbIdx) :: rest) mDb

      idxBinderPairs : List Nat -> Nat -> Nat -> List (Maybe Nat, List Nat) -> List (Nat, Nat)
      idxBinderPairs _ _ _ [] = []
      idxBinderPairs bareB argIdx depth ((Just _, _) :: rs) = idxBinderPairs bareB (S argIdx) depth rs
      idxBinderPairs bareB argIdx depth ((Nothing, dbs) :: rs) =
        let here = mapMaybe (\dbIdx =>
              let bp = minus (minus depth 1) dbIdx
              in if elem bp bareB then Nothing else Just (argIdx, bp)) dbs
        in here ++ idxBinderPairs bareB (S argIdx) depth rs

      hoBindsAt : Nat -> List (Nat, Nat) -> List (Nat, ClosedTerm)
      hoBindsAt pos = mapMaybe (\(argIdx, bPos) =>
        if bPos < pos then map (\v => (minus (minus pos 1) bPos, v)) (lookup argIdx instArgs) else Nothing)

      checkPairsInDom : Nat -> Term vs -> List (Nat, Nat) -> List (Nat, Nat) -> NatSet -> Core NatSet
      checkPairsInDom pos dom bareP pairs acc = go pairs acc
        where
          hb : List (Nat, ClosedTerm)
          hb = hoBindsAt pos bareP

          go : List (Nat, Nat) -> NatSet -> Core NatSet
          go [] a = pure a
          go ((argIdx, bPos) :: ps) a =
            if NatSet.elem argIdx a || bPos >= pos
              then go ps a
              else do
              rel <- isRelevantInTypeWith hb (minus (minus pos 1) bPos) dom
              go ps (if rel then NatSet.insert argIdx a else a)

      walkCtorBinders : List (Nat, Nat) -> List (Nat, Nat) -> Nat -> Term vs -> NatSet -> Core NatSet
      walkCtorBinders bareP allP pos (Bind _ _ (Pi _ rig _ dom) sc) acc =
        if isErased rig then walkCtorBinders bareP allP (S pos) sc acc
        else checkPairsInDom pos dom bareP allP acc >>= walkCtorBinders bareP allP (S pos) sc
      walkCtorBinders _ _ _ _ acc = pure acc

  isRelevantInTypeWith : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         {auto rb : Ref RelBatch (List RelEntry)} ->
                         List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool
  isRelevantInTypeWith _ idx (Local _ _ k _) = pure (k == idx)
  isRelevantInTypeWith hb idx (Bind _ _ b sc) =
    let hb' = map (\(k, v) => (S k, v)) hb
        scK = isRelevantInTypeWith hb' (S idx) sc
    in case b of
         Pi _ rig _ dom => if isErased rig then scK else checkPair hb idx dom scK
         Lam _ _ _ dom  => checkPair hb idx dom scK
         Let _ _ v t    => checkPair hb idx v (checkPair hb idx t scK)
         PLet _ _ v t   => checkPair hb idx v (checkPair hb idx t scK)
         _              => pure False
  isRelevantInTypeWith hb idx (TDelayed _ _ inner)    = isRelevantInTypeWith hb idx inner
  isRelevantInTypeWith hb idx (TDelay _ _ ty a)       = checkPair hb idx ty (isRelevantInTypeWith hb idx a)
  isRelevantInTypeWith hb idx (TForce _ _ inner)      = isRelevantInTypeWith hb idx inner
  isRelevantInTypeWith hb idx (As _ _ _ p)            = isRelevantInTypeWith hb idx p
  isRelevantInTypeWith hb idx (Erased _ (Dotted t))   = isRelevantInTypeWith hb idx t
  isRelevantInTypeWith hb idx tm@(App {}) =
    let (h, args) = unwindApp tm in
    case h of
      Ref _ (TyCon _) tn => toFullNames tn >>= \fullN => checkTyConArgs fullN args
      Local _ _ k _ =>
        if k == idx then pure True
        else case lookup k hb of
          Just instTm => case unwindApp instTm of
            (Ref _ (TyCon _) tn, preArgs) => do
              fullT <- toFullNames tn
              checkTyConArgs fullT (replicate (length preArgs) (Erased EmptyFC Placeholder) ++ args)
            (Bind _ _ (Lam {}) body, []) => case args of
              (a0 :: rest) => do r0 <- isRelevantInTypeWith [] 0 body
                                 checkAny (if r0 then a0 :: rest else rest)
              [] => pure False
            _ => checkAny args
          Nothing => checkAny args
      Ref _ Func fn => do
        fullN <- toFullNames fn
        if show fullN == "Builtin.(===)" || show fullN == "Builtin.(~=)"
          then pure False
          else do
          defs <- get Ctxt
          case !(lookupCtxtExact fullN defs.gamma) of
            Just gd => case gd.definition of
              PMDef _ pmArgs body =>
                if length args < length pmArgs then checkPair hb idx h (checkAny args)
                else walkTree body (\leaf, tree => case tree of
                  STerm _ rhs => do
                    rhsTm <- leafTerm leaf rhs
                    let fallbackUsed =
                          let used = nubNat (freeIndicesTerm 0 rhsTm)
                          in checkPair hb idx h (checkAny (mapMaybe (\i => getAt i args) used ++ drop (length pmArgs) args))
                    case unwindApp rhsTm of
                      (Ref _ (TyCon _) tn, rhsArgs) => do
                        fullT <- toFullNames tn
                        case traverse (subArg args 0) rhsArgs of
                          Just instArgs => checkTyConArgs fullT (instArgs ++ drop (length pmArgs) args)
                          Nothing       => fallbackUsed
                      _ => fallbackUsed
                  _ => checkPair hb idx h (checkAny args))
              _ => checkPair hb idx h (checkAny args)
            Nothing => checkPair hb idx h (checkAny args)
      _ => checkPair hb idx h (checkAny args)
    where
      subArg : {0 vs : Scope} -> List (Term vars) -> Nat -> Term vs -> Maybe (Term vars)
      subArg as sh (Local _ _ k _)          = if k >= sh then Just (fromMaybe (Erased EmptyFC Placeholder) (getAt (minus k sh) as)) else Nothing
      subArg _  _  (Ref rfc nt n)           = Just (Ref rfc nt n)
      subArg as sh (App afc f x)            = [| App (pure afc) (subArg as sh f) (subArg as sh x) |]
      subArg as sh (TDelayed dfc lr t)      = TDelayed dfc lr <$> subArg as sh t
      subArg _  _  (PrimVal pfc c)          = Just (PrimVal pfc c)
      subArg _  _  (TType tfc u)            = Just (TType tfc u)
      subArg as sh (As _ _ _ p)             = subArg as sh p
      subArg as sh (Erased _ (Dotted t))    = subArg as sh t
      subArg _  _  (Erased efc Placeholder) = Just (Erased efc Placeholder)
      subArg _  _  (Erased efc Impossible)  = Just (Erased efc Impossible)
      subArg as sh (Bind bfc x (Lam lfc rig _ dom) body) =
        if not (elem 0 (freeIndicesTerm 0 body))
          then do d <- subArg as sh dom; b <- subArg as (S sh) body
                  Just (Bind bfc x (Lam lfc rig Explicit d) (weaken b))
          else Nothing
      subArg _  _  _                        = Nothing

      checkAny : List (Term vars) -> Core Bool
      checkAny []        = pure False
      checkAny (a :: as) = do r <- isRelevantInTypeWith hb idx a; if r then pure True else checkAny as

      checkParamArgs : Nat -> NatSet -> List (Term vars) -> Core Bool
      checkParamArgs _ _ [] = pure False
      checkParamArgs pos ppos (a :: as) =
        if NatSet.elem pos ppos
          then do r <- isRelevantInTypeWith hb idx a; if r then pure True else checkParamArgs (S pos) ppos as
          else checkParamArgs (S pos) ppos as

      checkTyConArgs : Name -> List (Term vars) -> Core Bool
      checkTyConArgs fullN as =
        case classifyTyConName fullN of
          Just stc => checkParamArgs 0 (specialTyConRelPos stc) as
          Nothing => do
            hoInst <- extractHoInst fullN hb as
            relPos <- discoverRelPos fullN hoInst
            checkParamArgs 0 relPos as
  isRelevantInTypeWith _ _ _ = pure False

  checkPair : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
              {auto rb : Ref RelBatch (List RelEntry)} ->
              List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool -> Core Bool
  checkPair hb idx t k = do
    r1 <- isRelevantInTypeWith hb idx t
    if r1 then pure True else k

runRelBatchFixpoint : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      {auto rb : Ref RelBatch (List RelEntry)} -> Core ()
runRelBatchFixpoint = do
  entries <- get RelBatch
  changed <- stepAll entries False
  when changed runRelBatchFixpoint
  where
    stepAll : List RelEntry -> Bool -> Core Bool
    stepAll [] ch = pure ch
    stepAll ((k, iArgs, pPos, dcons) :: rest) ch = do
      st0 <- get LSt
      let prev = fromMaybe NatSet.empty (lookup k st0.relParamMap)
      next <- scanCtorsRel iArgs pPos dcons prev
      if toList next == toList prev
        then stepAll rest ch
        else do
          st1 <- get LSt
          put LSt ({ relParamMap $= insert k next } st1)
          stepAll rest True

public export
relevantParamPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Name -> List (Nat, ClosedTerm) -> Core NatSet
relevantParamPos fullN instArgs = do
  st <- get LSt
  let key = relCacheKey fullN instArgs
  case lookup key st.relParamMap of
    Just cached => pure cached
    Nothing => do
      rb <- newRef RelBatch (the (List RelEntry) [])
      _ <- discoverRelPos fullN instArgs
      runRelBatchFixpoint
      st' <- get LSt
      pure (fromMaybe NatSet.empty (lookup key st'.relParamMap))

public export
isRelevantInType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Nat -> Term vars -> Core Bool
isRelevantInType idx tm = do
  rb <- newRef RelBatch (the (List RelEntry) [])
  r0 <- isRelevantInTypeWith [] idx tm
  entries <- get RelBatch
  if isNil entries then pure r0 else runRelBatchFixpoint >> isRelevantInTypeWith [] idx tm
