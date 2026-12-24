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
import Core.TT.Subst
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Libraries.Data.List.SizeOf
import Data.SortedMap
import Data.Maybe
import Data.String
import Front.Lower.Env
import Front.Lower.State
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet

%default covering

public export
returnsType : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
returnsType (TType _ _)                = pure True
returnsType (Bind _ _ (Pi {}) sc)      = returnsType (subst (Erased EmptyFC Placeholder) sc)
returnsType rawTm = case fst (unwindApp rawTm) of
  Ref _ Func _ => case !(normaliseTypeTerm rawTm) of
    TType _ _ => pure True; Bind _ _ (Pi {}) sc => returnsType (subst (Erased EmptyFC Placeholder) sc); _ => pure False
  _ => pure False

-- Keep the pending erasures at the scope in which we found each Pi.
-- Substitution cannot change a Pi or universe head. A reducible head
-- still sees exactly the preceding binders replaced by placeholders.
data PiHead : Type where
  NonPi : PiHead
  Arrow : {0 vs : Scope} -> {0 x : Name} ->
          SizeOf vs -> SubstEnv vs [] -> RigCount -> Term vs -> Term (x :: vs) -> PiHead

piHead : {auto c : Ref Ctxt Defs} -> SizeOf vs -> SubstEnv vs [] -> Term vs -> Core PiHead
piHead sz env (Bind _ _ (Pi _ rig _ dom) sc) = pure (Arrow sz env rig dom sc)
piHead _ _ (TType {}) = pure NonPi
piHead sz env t = do
  Bind _ _ (Pi _ rig _ dom) sc <- normaliseTypeTerm (substs sz env (Core.Name.Scoped.embed t))
    | _ => pure NonPi
  pure (Arrow zero [] rig dom sc)

cachedNameMap : {auto ls : Ref LSt LowerState} ->
                (LowerState -> NameMap a) -> ((NameMap a -> NameMap a) -> LowerState -> LowerState) ->
                Name -> Core a -> Core a
cachedNameMap getM updM key compute = case NameMap.lookup key (getM !(get LSt)) of
  Just cached => pure cached
  Nothing => do res <- compute; update LSt (updM (NameMap.insert key res)); pure res

||| Positions in a TyCon's Pi telescope whose domain is itself a function.
hoParamPositions : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Name -> Core NatSet
hoParamPositions fullN = cachedNameMap (.hoParamMap) (\f, s => { hoParamMap $= f } s) fullN $ do
  Just tdef <- lookupCtxtExact fullN (!(get Ctxt)).gamma | Nothing => pure NatSet.empty
  scan 0 zero [] tdef.type
  where
    scan : Nat -> SizeOf vs -> SubstEnv vs [] -> Term vs -> Core NatSet
    scan i sz env rawTy = do
      Arrow n sub _ dom sc <- piHead sz env rawTy | NonPi => pure NatSet.empty
      domain <- piHead n sub dom
      rest <- scan (S i) (suc n) (Erased EmptyFC Placeholder :: sub) sc
      pure $ case domain of
        Arrow {} => NatSet.insert i rest
        NonPi => rest

extractAt : {auto c : Ref Ctxt Defs} -> NatSet -> List (Nat, ClosedTerm) -> List (Term vars) ->
            Core (List (Nat, ClosedTerm))
extractAt positions hoBinds args =
  if NatSet.isEmpty positions then pure [] else go 0 positions args
  where
    normRef : FC -> NameType -> Name -> Core ClosedTerm
    normRef fc nt n = toFullNames n >>= normaliseHead . Ref fc nt

    closeLamBody : {0 lx : Name} -> {0 vs : Scope} -> Term (lx :: vs) -> Maybe (Term [lx])
    closeLamBody (Local lfc nt Z _)       = Just (Local lfc nt 0 First)
    closeLamBody (Ref rfc nt n)           = Just (Ref rfc nt n)
    closeLamBody (App afc f x)            = [| App (pure afc) (closeLamBody f) (closeLamBody x) |]
    closeLamBody (TDelayed dfc r t)       = TDelayed dfc r <$> closeLamBody t
    closeLamBody (PrimVal pfc c)          = Just (PrimVal pfc c); closeLamBody (TType tfc u) = Just (TType tfc u)
    closeLamBody (As _ _ _ p)             = closeLamBody p;       closeLamBody (Erased _ (Dotted t)) = closeLamBody t
    closeLamBody (Erased efc Placeholder) = Just (Erased efc Placeholder); closeLamBody (Erased efc Impossible) = Just (Erased efc Impossible)
    closeLamBody _                        = Nothing

    go : Nat -> NatSet -> List (Term vars) -> Core (List (Nat, ClosedTerm))
    go _ _ [] = pure []
    go i hoPos (a :: as) = do
      rest <- go (S i) hoPos as
      if not (NatSet.elem i hoPos) then pure rest
        else case a of
        Local _ _ k _ => pure (maybe rest (\v => (i, v) :: rest) (lookup k hoBinds))
        Ref fc nt n   => (\v => (i, v) :: rest) <$> normRef fc nt n
        Bind lfc lx (Lam bfc rig _ _) body =>
          let mkLam = \b => Bind lfc lx (Lam bfc rig Explicit (Erased EmptyFC Placeholder)) b in
          case body of
            Local vfc nt 0 _ => pure ((i, mkLam (Local vfc nt 0 First)) :: rest)
            _ => if not (NatSet.elem 0 (freeIndicesSet 0 body)) then pure ((i, mkLam (Erased EmptyFC Placeholder)) :: rest)
                 else case body of
                   App _ (Ref fc nt n) (Local _ _ 0 _) => (\v => (i, v) :: rest) <$> normRef fc nt n
                   _ => pure (maybe rest (\cBody => (i, mkLam cBody) :: rest) (closeLamBody body))
        _ => pure rest

public export
extractHoInst : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                Name -> List (Nat, ClosedTerm) -> List (Term vars) -> Core (List (Nat, ClosedTerm))
extractHoInst fullN hoBinds args = extractAt !(hoParamPositions fullN) hoBinds args

public export
extractHoInstClosed : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      Name -> List ClosedTerm -> Core (List (Nat, ClosedTerm))
extractHoInstClosed fullN args = do
  hoPos <- hoParamPositions fullN
  if NatSet.isEmpty hoPos then pure [] else go 0 hoPos args
  where
    normHo : ClosedTerm -> Core ClosedTerm
    normHo a = do
      v <- normaliseHead a
      case unwindApp v of
        (Ref _ Func fn, [_, _, _, f, g]) => do
          fnFull <- toFullNames fn
          if isBasicsCompose fnFull
            then pure (Bind EmptyFC (MN (known Kx) 0) (Lam EmptyFC top Explicit (Erased EmptyFC Placeholder))
                         (App EmptyFC (weaken f) (App EmptyFC (weaken g) (Local EmptyFC Nothing 0 First))))
            else pure v
        _ => pure v

    go : Nat -> NatSet -> List ClosedTerm -> Core (List (Nat, ClosedTerm))
    go _ _ [] = pure []
    go i hoPos (a :: as) = do
      rest <- go (S i) hoPos as
      if NatSet.elem i hoPos then (\v => (i, v) :: rest) <$> normHo a else pure rest

data RelBatch : Type where

data ExVisited : Type where

-- The declaration is closed and fixed throughout lowering. Relevance
-- depends on the current arguments and fixed point, so only share the type.
constructorType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  Name -> Core (Maybe ClosedTerm)
constructorType cn = do
  name <- toFullNames cn
  Nothing <- pure (NameMap.lookup name (!(get LSt)).constructorTypes)
    | Just ty => pure (Just ty)
  Just def <- lookupCtxtExact name (!(get Ctxt)).gamma | Nothing => pure Nothing
  ty <- unfoldPiSpine Env.empty def.type >>= toFullNames
  update LSt { constructorTypes $= NameMap.insert name ty }
  pure (Just ty)

-- The first visit follows source order and publishes an empty lower
-- bound before descending. Only a reader of an improved bound needs to
-- scan again. A pending key denotes one scan regardless of fan-in.
RelWork : Type
RelWork = (List (Nat, ClosedTerm), List Name)

-- What a scan of one type does, in source order. Verdicts, visited marks
-- and cuts depend on the path to the type, so none of them is kept.
data Step : Type where
  Asks   : {0 x : Name} -> Term [x] -> Step
  Visits : (Name, TypeArguments) -> List ClosedTerm -> List Name -> Step

record Dependencies where
  constructor Watching
  reader : Maybe (RelevanceKey, RelWork)
  readers : SortedMap RelevanceKey (SortedMap RelevanceKey RelWork)
  pending : SortedMap RelevanceKey RelWork
  scans : SortedMap (Name, TypeArguments) (List ClosedTerm, List Step)

freshBatch : Dependencies
freshBatch = Watching Nothing empty empty empty

observe : {auto rb : Ref RelBatch Dependencies} -> RelevanceKey -> Core ()
observe key = do
  batch <- get RelBatch
  let Just (caller, work) = batch.reader | Nothing => pure ()
  let waiting = fromMaybe empty (lookup key batch.readers)
  put RelBatch ({ readers $= insert key (insert caller work waiting) } batch)

-- Branch agreement signature for type-level case trees: two branches return an
-- equivalent representation only when their `TyCon` head, arity, and every
-- relevant/higher-order argument match identically.
record LeafSig where
  constructor MkLeafSig
  leafTyCon  : Name
  leafArity  : Nat
  leafRelKey : List (Nat, List KeyNode)

Eq LeafSig where
  a == b = a.leafTyCon == b.leafTyCon && a.leafArity == b.leafArity && a.leafRelKey == b.leafRelKey

-- Controls when `Data.Fin.Fin`'s bound parameter is treated as layout-relevant.
-- Bare `Fin n` arguments/results can be widened or narrowed at call boundaries,
-- whereas `Fin n` nested inside a container (`Maybe`, `Either`, `Pair`, `List`,
-- `IO`), `Lazy`, or closure type fixes the enclosing aggregate/ABI layout.
data FinMode = FinNever | FinSpine | FinField | FinAlways

-- A binder buried in a result index can change on each recursive step.
-- Its Fin bound must stay open through nested records. Cache this query
-- separately from the ordinary field layout at a fixed parameter.
relCacheKey : FinMode -> Name -> List (Nat, ClosedTerm) -> RelevanceKey
relCacheKey mode n args = ((n, case mode of FinNever => False; _ => True), map (\(i, t) => (i, termKey t)) args)

upgradeForTyCon : FinMode -> FinMode
upgradeForTyCon FinNever = FinNever
upgradeForTyCon _        = FinAlways

relPosForSpecial : FinMode -> SpecialTyCon -> NatSet
relPosForSpecial FinAlways STFin = NatSet.insert 0 NatSet.empty
relPosForSpecial _         stc   = specialTyConRelPos stc

mutual
  discoverRelPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   {auto rb : Ref RelBatch Dependencies} ->
                   FinMode -> Name -> List (Nat, ClosedTerm) -> Core NatSet
  discoverRelPos mode fullN instArgs = do
    st <- get LSt
    let key = relCacheKey mode fullN instArgs
    value <- case lookup key st.relParamMap of
      Just cached => pure cached
      Nothing => startRelPos key fullN instArgs
    observe key
    pure value

  -- Both an initial miss and a recursive discovery have already computed
  -- the specialization key. Publish the lower bound before visiting a cycle.
  startRelPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                {auto rb : Ref RelBatch Dependencies} ->
                RelevanceKey -> Name -> List (Nat, ClosedTerm) -> Core NatSet
  startRelPos key fullN instArgs = do
    defs <- get Ctxt
    Just tdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure NatSet.empty
    TCon _ paramPos _ fl _ mCons _ <- pure tdef.definition | _ => pure NatSet.empty
    st <- get LSt
    if fl.external
      then do
        put LSt ({ relParamMap $= insert key paramPos } st)
        pure paramPos
      else do
        let dcons = fromMaybe [] mCons
        put LSt ({ relParamMap $= insert key NatSet.empty } st)
        scanEntry key (instArgs, dcons) NatSet.empty

  scanEntry : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
              {auto rb : Ref RelBatch Dependencies} ->
              RelevanceKey -> RelWork -> NatSet -> Core NatSet
  scanEntry key work@(instArgs, dcons) prev = do
    before <- get RelBatch
    put RelBatch ({ reader := Just (key, work) } before)
    next <- scanCtorsRel (fst key) instArgs dcons prev
    after <- get RelBatch
    let done = { reader := before.reader } after
    -- Every scan only adds positions. Equal size means exact equality.
    if NatSet.size prev == NatSet.size next
      then put RelBatch done
      else do
        st <- get LSt
        put LSt ({ relParamMap $= insert key next } st)
        -- A notified scan will register the edges it still reads.
        let ready = fromMaybe empty (lookup key after.readers)
        put RelBatch ({ readers $= delete key, pending $= (\q => mergeLeft q ready) } done)
    pure next

  natSetUpTo : Nat -> NatSet
  natSetUpTo Z = NatSet.empty
  natSetUpTo (S k) = NatSet.insert k (natSetUpTo k)

  addFreeBinders : {0 ws : Scope} -> Nat -> Term ws -> NatSet -> NatSet
  addFreeBinders k tm acc =
    foldl (\s, db => maybe s (\bp => NatSet.insert bp s) (binderPos k db)) acc (freeIndicesTerm 0 tm)

  retBoundPositions : {0 vs : Scope} -> Nat -> Term vs -> NatSet
  retBoundPositions d (Bind _ _ (Pi {}) sc) = retBoundPositions (S d) sc
  retBoundPositions d ret = addFreeBinders d ret NatSet.empty

  tyFnBoundPositions : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} -> Nat -> Term vs -> Core NatSet
  tyFnBoundPositions d (Bind _ _ (Pi {}) sc) = tyFnBoundPositions (S d) sc
  tyFnBoundPositions d ret = collect d ret NatSet.empty
    where
      collect : {0 ws : Scope} -> Nat -> Term ws -> NatSet -> Core NatSet
      collectAll : {0 ws : Scope} -> Nat -> List (Term ws) -> NatSet -> Core NatSet

      collectAll _ [] acc = pure acc
      collectAll k (a :: as) acc = collect k a acc >>= collectAll k as

      collect k raw acc = case stripWrap raw of
        tm@(App {}) => case unwindApp tm of
          (Ref _ Func fn, args) => do
            fullN <- toFullNames fn
            defs <- get Ctxt
            isTyFn <- maybe (pure False) (returnsType . (.type)) !(lookupCtxtExact fullN defs.gamma)
            if isTyFn then pure (foldl (\s, a => addFreeBinders k a s) acc args) else collectAll k args acc
          (_, args) => collectAll k args acc
        _ => pure acc

  keyWeight : TypeArguments -> Nat
  keyWeight = foldl (\acc, ks => acc + length ks) 0

  visitedExistential : (Name, TypeArguments) -> List (Name, TypeArguments) -> Bool
  visitedExistential (fullN, argKeys) seen =
    let w = keyWeight argKeys in
    any (\(n, prev) => n == fullN && (prev == argKeys || keyWeight prev < w)) seen

  -- Adds the steps of one constructor, latest first. Nothing: one of them found a witness.
  walkExistential : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    {auto rb : Ref RelBatch Dependencies} -> {auto ev : Ref ExVisited (SortedMap (Name, TypeArguments) ())} ->
                    List (Name, TypeArguments) -> IntMap ClosedTerm -> ClosedTerm -> List Step -> Core (Maybe (List Step))
  walkExistential seen bMap cTy steps = do
    tyFnBound <- tyFnBoundPositions 0 cTy
    walk (retBoundPositions 0 cTy) tyFnBound zero [] 0 cTy steps
    where
      -- Keep the original telescope. Only a free erased binder asks about
      -- its entire scope. A stored field asks about its own domain.
      walk : NatSet -> NatSet -> SizeOf vs -> SubstEnv vs [] -> Nat -> Term vs -> List Step -> Core (Maybe (List Step))
      walk retBound tyFnBound sz env pos raw acc = do
        Arrow n sub rig dom sc <- piHead sz env raw | NonPi => pure (Just acc)
        let False = not (isErased rig) && NatSet.elem pos tyFnBound | True => pure Nothing
        step <- if isErased rig then
                  if NatSet.elem pos retBound then pure Nothing else do
                    Bind _ _ (Pi {}) body <- normaliseTypeTerm (substs sz env (Core.Name.Scoped.embed raw))
                      | _ => throw (InternalError "lost constructor binder during relevance analysis")
                    pure (Just (Asks body))
                else fieldStep (substs n sub (Core.Name.Scoped.embed dom))
        False <- maybe (pure False) (runStep seen) step | True => pure Nothing
        walk retBound tyFnBound (suc n) (fromMaybe (Erased EmptyFC Placeholder) (IntMap.lookup (cast pos) bMap) :: sub) (S pos) sc (maybe acc (:: acc) step)

  scanType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
             {auto rb : Ref RelBatch Dependencies} -> {auto ev : Ref ExVisited (SortedMap (Name, TypeArguments) ())} ->
             List (Name, TypeArguments) -> List ClosedTerm -> List Name -> List Step -> Core (Maybe (List Step))
  scanType _ _ [] steps = pure (Just steps)
  scanType seen args (cn :: cns) steps = do
    Just cTy <- constructorType cn | Nothing => scanType seen args cns steps
    let Just bMap = binderParamMap (natSetUpTo (length args)) args cTy | Nothing => scanType seen args cns steps
    Just steps' <- walkExistential seen bMap cTy steps | Nothing => pure Nothing
    scanType seen args cns steps'

  fieldStep : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Step)
  fieldStep rawTy = case !(normaliseHead rawTy) of
    TDelayed _ _ inner => fieldStep inner
    Erased _ (Dotted inner) => fieldStep inner
    ty => do
      let (Ref _ (TyCon _) tn, args) = unwindApp ty | _ => pure Nothing
      fullN <- toFullNames tn
      if isJust (classifyTyConName fullN) then pure Nothing else do
        normArgs <- traverse normaliseHead args
        Just tdef <- lookupCtxtExact fullN (!(get Ctxt)).gamma | Nothing => pure Nothing
        TCon _ _ _ fl _ (Just dcons) _ <- pure tdef.definition | _ => pure Nothing
        pure (if fl.external then Nothing else Just (Visits (fullN, map termKey normArgs) normArgs dcons))

  -- True when the step finds a witness. The visited set and the path are
  -- tested on every visit, before a recorded scan is run again.
  runStep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
            {auto rb : Ref RelBatch Dependencies} -> {auto ev : Ref ExVisited (SortedMap (Name, TypeArguments) ())} ->
            List (Name, TypeArguments) -> Step -> Core Bool
  runStep _ (Asks body) = isRelevantInTypeWith FinSpine [] [] 0 body
  runStep seen (Visits key args dcons) = do
    vis <- get ExVisited
    if isJust (lookup key vis) || visitedExistential key seen then pure False else do
      put ExVisited (insert key () vis)
      -- The key drops dotted wrappers, so the arguments must agree too.
      batch <- get RelBatch
      let Nothing = lookup key batch.scans >>= \(same, steps) => toMaybe (same == args) steps
        | Just steps => anyM (runStep (key :: seen)) steps
      Just steps <- scanType (key :: seen) args dcons [] | Nothing => pure True
      update RelBatch { scans $= insert key (args, reverse steps) }
      pure False

  scanCtorsRel : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 {auto rb : Ref RelBatch Dependencies} ->
                 (Name, Bool) -> List (Nat, ClosedTerm) -> List Name -> NatSet -> Core NatSet
  scanCtorsRel _ _ [] acc = pure acc
  scanCtorsRel query@(tyName, exact) instArgs (cn :: cns) acc = do
    Just cTy <- constructorType cn | Nothing => scanCtorsRel query instArgs cns acc
    let (retArgs, recursive) = peelCtorRet 0 cTy
    let barePairs = mapMaybe (\(i, b, _, _) => map (i,) b) retArgs
    let bound = map snd barePairs
    let allPairs = barePairs ++ concatMap (\(i, _, bs, _) => map (i,) (filter (not . flip elem bound) bs)) retArgs
    let fieldMode = \p => if exact && (elem p barePairs || not (elem p recursive)) then FinField else FinNever
    acc' <- walkCtorBinders barePairs (map (\p => (p, fieldMode p)) allPairs) 0 cTy acc
    let conPos = mapMaybe (\(i, _, _, dc) => if dc then Just i else Nothing) retArgs
    acc'' <- if any (\p => not (NatSet.elem p acc')) conPos
               then do
                 let phKeys = replicate (length retArgs) [Form "_"]
                 ev <- newRef ExVisited (insert (tyName, phKeys) () empty)
                 Nothing <- walkExistential [(tyName, phKeys)] IntMap.empty cTy [] | Just _ => pure acc'
                 pure (foldl (flip NatSet.insert) acc' conPos)
               else pure acc'
    scanCtorsRel query instArgs cns acc''
    where
      isDataConArg : Term vs -> Bool
      isDataConArg tm = case fst (unwindApp (stripWrap tm)) of Ref _ (DataCon _ _) _ => True; _ => False

      peelCtorRet : {0 vs : Scope} -> Nat -> Term vs -> (List (Nat, Maybe Nat, List Nat, Bool), List (Nat, Nat))
      peelCtorRet d (Bind _ _ (Pi _ rig _ dom) sc) =
        let (args, rec) = peelCtorRet (S d) sc in
        case unwindApp dom of
          (Ref _ (TyCon _) n, xs) =>
            if n == tyName && not (isErased rig)
              then (args, mapMaybe (\(i, x) => case x of Local _ _ k _ => map (i,) (binderPos d k); _ => Nothing)
                                   (zip [0 .. length xs] xs) ++ rec)
              else (args, rec)
          _ => (args, rec)
      peelCtorRet d tm =
        let args = snd (unwindApp tm) in
        (zipWith (\i, a => (i, case a of Local _ _ k _ => binderPos d k; _ => Nothing,
                            mapMaybe (binderPos d) (freeIndicesTerm 0 a), isDataConArg a)) [0 .. length args] args, [])

      checkPairsInDom : Nat -> Term vs -> List (Nat, Nat) -> List ((Nat, Nat), FinMode) -> NatSet -> Core NatSet
      checkPairsInDom pos dom bareP pairs acc = go pairs acc
        where
          hb : List (Nat, ClosedTerm)
          hb = mapMaybe (\(i, b) => if b < pos then map (minus (minus pos 1) b,) (lookup i instArgs)
                                               else Nothing) bareP

          go : List ((Nat, Nat), FinMode) -> NatSet -> Core NatSet
          go [] a = pure a
          go (((argIdx, bPos), mode) :: ps) a =
            if NatSet.elem argIdx a || bPos >= pos
              then go ps a
              else do
                rel <- isRelevantInTypeWith mode [] hb (minus (minus pos 1) bPos) dom
                go ps (if rel then NatSet.insert argIdx a else a)

      walkCtorBinders : List (Nat, Nat) -> List ((Nat, Nat), FinMode) -> Nat -> Term vs -> NatSet -> Core NatSet
      walkCtorBinders bareP allP pos (Bind _ _ (Pi _ rig _ dom) sc) acc =
        if isErased rig then walkCtorBinders bareP allP (S pos) sc acc
        else checkPairsInDom pos dom bareP allP acc >>= walkCtorBinders bareP allP (S pos) sc
      walkCtorBinders _ _ _ _ acc = pure acc

  isRelevantInTypeWith : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         {auto rb : Ref RelBatch Dependencies} ->
                         FinMode -> List Name -> List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool
  isRelevantInTypeWith _ _ _ idx (Local _ _ k _) = pure (k == idx)
  isRelevantInTypeWith mode seen hb idx (Bind _ _ b sc) =
    let hb' = map (\(k, v) => (S k, v)) hb
        domMode = case mode of
                    FinNever  => FinNever
                    FinSpine  => FinField
                    FinField  => FinAlways
                    FinAlways => FinAlways
        scMode  = case mode of
                    FinField  => FinAlways
                    other     => other
        scK = isRelevantInTypeWith scMode seen hb' (S idx) sc
    in case b of
         Pi _ rig _ dom => if isErased rig then scK else checkPair domMode seen hb idx dom scK
         Lam _ _ _ dom  => checkPair domMode seen hb idx dom scK
         Let _ _ v t    => checkPair domMode seen hb idx v (checkPair domMode seen hb idx t scK)
         PLet _ _ v t   => checkPair domMode seen hb idx v (checkPair domMode seen hb idx t scK)
         _              => pure False
  isRelevantInTypeWith mode seen hb idx (TDelayed _ _ inner)  = isRelevantInTypeWith (upgradeForTyCon mode) seen hb idx inner
  isRelevantInTypeWith mode seen hb idx (TDelay _ _ ty a)     = checkPair (upgradeForTyCon mode) seen hb idx ty (isRelevantInTypeWith (upgradeForTyCon mode) seen hb idx a)
  isRelevantInTypeWith mode seen hb idx (TForce _ _ inner)    = isRelevantInTypeWith mode seen hb idx inner
  isRelevantInTypeWith mode seen hb idx (As _ _ _ p)          = isRelevantInTypeWith mode seen hb idx p
  isRelevantInTypeWith mode seen hb idx (Erased _ (Dotted t)) = isRelevantInTypeWith mode seen hb idx t
  isRelevantInTypeWith mode seen hb idx tm@(App {})           = relevantHead mode seen hb idx tm
  isRelevantInTypeWith mode seen hb idx tm@(Meta {})          = relevantHead mode seen hb idx tm
  isRelevantInTypeWith _ _ _ _ _ = pure False

  relevantHead : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 {auto rb : Ref RelBatch Dependencies} ->
                 FinMode -> List Name -> List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool
  relevantHead mode seen hb idx tm =
    let (h, args) = unwindApp tm
        nestedMode = upgradeForTyCon mode
    in case h of
      -- A solved return type can still be quoted as a metavariable under
      -- binders. Its environment precedes the explicit application spine.
      Meta _ _ i env => checkMeta i (env ++ args)
      Ref _ (TyCon _) tn => toFullNames tn >>= \fullN => checkTyConArgs fullN args
      Local _ _ k _ =>
        if k == idx then pure True
        else case lookup k hb of
          Just instTm => case unwindApp instTm of
            (Ref _ (TyCon _) tn, preArgs) => do
              fullT <- toFullNames tn
              checkTyConArgs fullT (replicate (length preArgs) (Erased EmptyFC Placeholder) ++ args)
            (Ref _ Func fn, preArgs) => do
              fullN <- toFullNames fn
              checkFuncRel fullN (replicate (length preArgs) (Erased EmptyFC Placeholder) ++ args)
            (Bind _ _ (Lam {}) body, []) => case args of
              (a0 :: rest) => do r0 <- isRelevantInTypeWith nestedMode seen [] 0 body
                                 checkAny nestedMode (if r0 then a0 :: rest else rest)
              [] => pure False
            _ => checkAny nestedMode args
          Nothing => checkAny nestedMode args
      Ref _ Func fn => do
        fullN <- toFullNames fn
        if isBuiltinEq fullN
          then pure False
          else checkFuncRel fullN args
      _ => checkPair mode seen hb idx h (checkAny mode args)
    where
      subArg : {0 vs : Scope} -> List (Term vars) -> Nat -> Term vs -> Maybe (Term vars)
      subArg as sh (Local _ _ k _)          = if k >= sh then Just (fromMaybe (Erased EmptyFC Placeholder) (getAt (minus k sh) as)) else Nothing
      subArg _  _  (Ref rfc nt n)           = Just (Ref rfc nt n)
      subArg as sh (App afc f x)            = [| App (pure afc) (subArg as sh f) (subArg as sh x) |]
      subArg as sh (TDelayed dfc lr t)      = TDelayed dfc lr <$> subArg as sh t
      subArg _  _  (PrimVal pfc c)          = Just (PrimVal pfc c); subArg _ _ (TType tfc u) = Just (TType tfc u)
      subArg as sh (As _ _ _ p)             = subArg as sh p;       subArg as sh (Erased _ (Dotted t)) = subArg as sh t
      subArg _  _  (Erased efc Placeholder) = Just (Erased efc Placeholder); subArg _ _ (Erased efc Impossible) = Just (Erased efc Impossible)
      subArg as sh (Bind bfc x (Lam lfc rig _ dom) body) =
        if not (NatSet.elem 0 (freeIndicesSet 0 body))
          then do d' <- subArg as sh dom; b' <- subArg as (S sh) body
                  pure (Bind bfc x (Lam lfc rig Explicit d') (weaken b'))
          else Nothing
      subArg _  _  _                        = Nothing

      substEnvFor : (ps : Scope) -> List (Term vars) -> Maybe (SizeOf ps, SubstEnv ps vars, List (Term vars))
      substEnvFor [] rest = Just (zero, [], rest)
      substEnvFor (_ :: ps) (a :: as) = do
        (sz, sub, extra) <- substEnvFor ps as
        Just (suc sz, a :: sub, extra)
      substEnvFor (_ :: _) [] = Nothing

      checkAny : FinMode -> List (Term vars) -> Core Bool
      checkAny _ []        = pure False
      checkAny m (a :: as) = do r <- isRelevantInTypeWith m seen hb idx a; if r then pure True else checkAny m as

      -- A solved meta is a closed lambda over its lexical environment.
      -- Instantiate that telescope once, then inspect the actual result.
      -- The captured arguments alone do not imply type dependence.
      checkSolution : SizeOf vs -> SubstEnv vs vars -> Term vs -> List (Term vars) -> Core Bool
      checkSolution sz sub (Bind _ _ (Lam {}) body) (a :: rest) =
        checkSolution (suc sz) (a :: sub) body rest
      checkSolution sz sub rhs extra =
        isRelevantInTypeWith mode seen hb idx
          (foldl (App EmptyFC) (substs sz sub (Core.Name.Scoped.embed rhs)) extra)

      checkMeta : Int -> List (Term vars) -> Core Bool
      checkMeta i spine = do
        defs <- get Ctxt
        Just gd <- lookupCtxtExact (Resolved i) defs.gamma | Nothing => checkAny mode spine
        PMDef _ [] body <- pure gd.definition | _ => checkAny mode spine
        walkTree body (\leaf, tree => case tree of
          STerm _ rhs => do
            tm <- leafTerm leaf rhs
            checkSolution zero [] tm spine
          _ => checkAny mode spine)

      checkParamArgs : FinMode -> Nat -> NatSet -> List (Term vars) -> Core Bool
      checkParamArgs _ _ _ [] = pure False
      checkParamArgs m pos ppos (a :: as) =
        if NatSet.elem pos ppos
          then do r <- isRelevantInTypeWith m seen hb idx a; if r then pure True else checkParamArgs m (S pos) ppos as
          else checkParamArgs m (S pos) ppos as

      checkTyConArgs : Name -> List (Term vars) -> Core Bool
      checkTyConArgs fullN as =
        case classifyTyConName fullN of
          Just STFin => checkParamArgs FinAlways 0 (relPosForSpecial mode STFin) as
          Just stc   => checkParamArgs (upgradeForTyCon mode) 0 (specialTyConRelPos stc) as
          Nothing => do
            hoInst <- extractHoInst fullN hb as
            relPos <- discoverRelPos mode fullN hoInst
            checkParamArgs (upgradeForTyCon mode) 0 relPos as

      checkLeafTyCon : List (Term vars) -> Nat -> Nat -> Term vs -> Core (Maybe (LeafSig, Bool))
      checkLeafTyCon callArgs pmLen depth rhsTm =
        case unwindApp rhsTm of
          (Ref _ (TyCon _) tn, rhsArgs) => do
            fullT <- toFullNames tn
            let extra = drop pmLen callArgs
            case classifyTyConName fullT of
              Just stc => checkRelPosArgs fullT (relPosForSpecial mode stc) NatSet.empty rhsArgs extra
              Nothing => do
                hoPos <- hoParamPositions fullT
                let subArgs = map (\a => fromMaybe (Erased EmptyFC Placeholder) (subArg callArgs depth a)) rhsArgs
                hoInst <- extractAt hoPos hb subArgs
                relPos <- discoverRelPos mode fullT hoInst
                checkRelPosArgs fullT relPos hoPos rhsArgs extra
          _ => pure Nothing
        where
          checkPosList : Nat -> NatSet -> NatSet -> List (Term vs) -> Core (Maybe (List (Nat, List KeyNode), Bool))
          checkPosList _ _ _ [] = pure (Just ([], False))
          checkPosList p relPos keyPos (a :: as) =
            if not (NatSet.elem p keyPos)
              then checkPosList (S p) relPos keyPos as
              else case subArg callArgs depth a of
                     -- Depends on a case-bound variable: branches cannot be proved identical.
                     Nothing => pure Nothing
                     Just subTm => do
                       fullSub <- toFullNames subTm
                       r <- if NatSet.elem p relPos then isRelevantInTypeWith (upgradeForTyCon mode) seen hb idx subTm else pure False
                       Just (restKeys, restR) <- checkPosList (S p) relPos keyPos as | Nothing => pure Nothing
                       pure (Just ((p, termKey fullSub) :: restKeys, r || restR))

          checkRelPosArgs : Name -> NatSet -> NatSet -> List (Term vs) -> List (Term vars) -> Core (Maybe (LeafSig, Bool))
          checkRelPosArgs fullT relPos hoPos rhsArgs extra = do
            let keyPos = NatSet.union relPos hoPos
            Just (relKeys, r1) <- checkPosList 0 relPos keyPos rhsArgs | Nothing => pure Nothing
            r2 <- if r1 then pure True else checkAny (upgradeForTyCon mode) extra
            pure (Just (MkLeafSig fullT (length rhsArgs) relKeys, r2))

      walkCaseLeaves : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> List (Term vars) -> Nat -> Nat ->
                       CaseTree' t vs -> Core (Maybe (Maybe LeafSig, Bool))
      walkCaseLeaves leaf callArgs pmLen d (STerm _ rhs) = do
        rhsTm <- leafTerm leaf rhs
        Just (sig, r) <- checkLeafTyCon callArgs pmLen d rhsTm | Nothing => pure Nothing
        pure (Just (Just sig, r))
      walkCaseLeaves _ _ _ _ Unmatched  = pure (Just (Nothing, False))
      walkCaseLeaves _ _ _ _ Impossible = pure (Just (Nothing, False))
      walkCaseLeaves leaf callArgs pmLen d (Case _ _ _ alts) = goAlts alts Nothing False
        where
          goAlts : List (CaseAlt' t vs) -> Maybe LeafSig -> Bool -> Core (Maybe (Maybe LeafSig, Bool))
          goAlts [] mSig anyR = pure (Just (mSig, anyR))
          goAlts (alt :: rs) mSig anyR =
            withAltTree d alt (\d', sc => walkCaseLeaves leaf callArgs pmLen d' sc) >>= \case
              Nothing => pure Nothing
              Just (Nothing, r) => goAlts rs mSig (anyR || r)
              Just (Just sig, r) => case mSig of
                Nothing => goAlts rs (Just sig) (anyR || r)
                Just s0 => if s0 == sig then goAlts rs mSig (anyR || r) else pure Nothing

      checkFuncRel : Name -> List (Term vars) -> Core Bool
      checkFuncRel fullN callArgs = do
        defs <- get Ctxt
        case !(lookupCtxtExact fullN defs.gamma) of
          Just gd => case gd.definition of
            PMDef _ pmArgs body =>
              if length callArgs < length pmArgs then checkAny mode callArgs
              else walkTree body (\leaf, tree => case tree of
                STerm _ rhs => do
                  rhsTm <- leafTerm leaf rhs
                  let fallbackUsed =
                        let used = freeIndicesTerm 0 rhsTm
                        in checkAny mode (mapMaybe (\i => getAt i callArgs) used ++ drop (length pmArgs) callArgs)
                  if elem fullN seen
                    then fallbackUsed
                    else case substEnvFor pmArgs callArgs of
                      Just (sz, sub, extra) =>
                        let rhsScoped : Term pmArgs = replace {p = Term} (appendNilRightNeutral pmArgs) rhsTm
                        in isRelevantInTypeWith mode (fullN :: seen) hb idx
                             (foldl (App EmptyFC) (substs sz sub (Core.Name.Scoped.embed rhsScoped)) extra)
                      Nothing => fallbackUsed
                _ =>
                  if elem fullN seen
                    then checkAny mode callArgs
                    else do
                      res <- walkCaseLeaves leaf callArgs (length pmArgs) 0 tree
                      case res of
                        Just (Just _, r) => pure r
                        _ => do
                          isTy <- returnsType gd.type
                          relPos <- scanFnTreeRel (fullN :: seen) isTy (length pmArgs) leaf 0 tree NatSet.empty
                          checkFnArgs 0 (length pmArgs) relPos callArgs)
            _ => checkAny mode callArgs
          Nothing => checkAny mode callArgs
        where
          checkFnArgs : Nat -> Nat -> NatSet -> List (Term vars) -> Core Bool
          checkFnArgs _ _ _ [] = pure False
          checkFnArgs p pmLen relPos (a :: as) =
            if p >= pmLen || NatSet.elem p relPos
              then do r <- isRelevantInTypeWith mode seen hb idx a; if r then pure True else checkFnArgs (S p) pmLen relPos as
              else checkFnArgs (S p) pmLen relPos as

  scanFnTreeRel : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  {auto rb : Ref RelBatch Dependencies} ->
                  {0 t : Scoped} -> {0 vs : Scope} ->
                  List Name -> Bool -> Nat -> Leaves t -> Nat -> CaseTree' t vs -> NatSet -> Core NatSet
  scanFnTreeRel seen isTy pmLen leaf d (STerm _ rhs) acc = do
    rhsTm <- leafTerm leaf rhs
    let free = freeIndicesSet 0 rhsTm
    checkParams 0 free rhsTm acc
    where
      checkParams : Nat -> NatSet -> Term (vs ++ []) -> NatSet -> Core NatSet
      checkParams p free tm a =
        if p >= pmLen then pure a
        else if NatSet.elem p a || not (NatSet.elem (d + p) free)
          then checkParams (S p) free tm a
          else do
            rel <- if isTy then isRelevantInTypeWith FinAlways seen [] (d + p) tm else pure True
            checkParams (S p) free tm (if rel then NatSet.insert p a else a)
  scanFnTreeRel seen isTy pmLen leaf d (Case idx _ _ alts) acc =
    let acc0 = if idx >= d && minus idx d < pmLen then NatSet.insert (minus idx d) acc else acc in
    goAlts alts acc0
    where
      goAlts : List (CaseAlt' t vs) -> NatSet -> Core NatSet
      goAlts [] a = pure a
      goAlts (alt :: rs) a = withAltTree d alt (\d', sc => scanFnTreeRel seen isTy pmLen leaf d' sc a) >>= goAlts rs
  scanFnTreeRel _ _ _ _ _ _ acc = pure acc

  checkPair : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
              {auto rb : Ref RelBatch Dependencies} ->
              FinMode -> List Name -> List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool -> Core Bool
  checkPair mode seen hb idx t k = if !(isRelevantInTypeWith mode seen hb idx t) then pure True else k

  withAltTree : {0 t : Scoped} -> {0 vs : Scope} -> Nat -> CaseAlt' t vs ->
                ({0 ws : Scope} -> Nat -> CaseTree' t ws -> r) -> r
  withAltTree d (ConCase _ _ cargs sc) k = k (d + length cargs) sc
  withAltTree d (DelayCase _ _ sc)     k = k (S (S d)) sc
  withAltTree d (ConstCase _ sc)       k = k d sc
  withAltTree d (DefaultCase sc)       k = k d sc

runRelBatchFixpoint : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      {auto rb : Ref RelBatch Dependencies} -> Core ()
runRelBatchFixpoint = do
  batch <- get RelBatch
  let Just ((key, work), rest) = SortedMap.pop batch.pending | Nothing => pure ()
  put RelBatch ({ pending := rest } batch)
  st <- get LSt
  ignore $ scanEntry key work (fromMaybe NatSet.empty (lookup key st.relParamMap))
  runRelBatchFixpoint

settle : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
         {auto rb : Ref RelBatch Dependencies} -> Core a -> Core a
settle query = do
  result <- query
  batch <- get RelBatch
  case SortedMap.pop batch.pending of
    Nothing => pure result
    Just _ => runRelBatchFixpoint >> settle query

public export
relevantParamPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Name -> List (Nat, ClosedTerm) -> Core NatSet
relevantParamPos fullN instArgs = do
  rb <- newRef RelBatch freshBatch
  settle (discoverRelPos FinField fullN instArgs)

public export
isRelevantInType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Nat -> Term vars -> Core Bool
isRelevantInType idx tm = do
  rb <- newRef RelBatch freshBatch
  settle (isRelevantInTypeWith FinSpine [] [] idx tm)

public export
fnRelevantParamPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Name -> Core (Maybe (Nat, NatSet))
fnRelevantParamPos fullN = cachedNameMap (.fnRelParamMap) (\f, s => { fnRelParamMap $= f } s) fullN $ do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
  PMDef _ pmArgs body <- pure gd.definition | _ => pure Nothing
  if not !(returnsType gd.type) || isNil pmArgs then pure Nothing else do
    rb <- newRef RelBatch freshBatch
    relPos <- settle $ walkTree body (\leaf, tree => scanFnTreeRel [fullN] True (length pmArgs) leaf 0 tree NatSet.empty)
    pure (Just (length pmArgs, relPos))

settleExistential : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    ClosedTerm -> Core Bool
settleExistential tm = do
  rb <- newRef RelBatch freshBatch
  settle $ do
    ev <- newRef ExVisited empty
    maybe (pure False) (runStep []) !(fieldStep tm)

tyConCanBeExistential : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        Name -> Core Bool
tyConCanBeExistential fullN =
  if isJust (classifyTyConName fullN) then pure False
  else cachedNameMap (.mayExistentialMap) (\f, s => { mayExistentialMap $= f } s) fullN $ do
    defs <- get Ctxt
    Just tdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure False
    TCon ar _ _ fl _ (Just _) _ <- pure tdef.definition | _ => pure False
    if fl.external then pure False
      else settleExistential (foldl (App EmptyFC) (Ref EmptyFC (TyCon ar) fullN) (replicate ar (Erased EmptyFC Placeholder)))

mutual
  hasExistentialTerm : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                       ClosedTerm -> Core Bool
  hasExistentialTerm rawTy = do
    ty <- normaliseHead rawTy
    case ty of
      TDelayed _ _ inner => hasExistentialTerm inner
      Erased _ (Dotted inner) => hasExistentialTerm inner
      _ => case unwindApp ty of
        (Ref _ (TyCon _) tn, args) => toFullNames tn >>= \fullN => hasExistentialField fullN args
        _ => pure False

  ||| True when `fullN args` has an inhabited constructor that carries an erased
  ||| existential binder relevant in a stored runtime field (directly or transitively).
  ||| Such types cannot have a single monomorphic runtime layout and are specialized statically.
  public export
  hasExistentialField : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        Name -> List ClosedTerm -> Core Bool
  hasExistentialField fullN args =
    if isJust (classifyTyConName fullN)
      then pure False
      else do
        maySelf <- tyConCanBeExistential fullN
        if not maySelf && not !(anyM hasExistentialTerm args)
          then pure False
          else do
            normArgs <- traverse normaliseHead args
            let key = (fullN, map termKey normArgs)
            st <- get LSt
            case lookup key st.existentialMap of
              Just cached => pure cached
              Nothing => do
                let app = foldl (App EmptyFC) (Ref EmptyFC (TyCon (length normArgs)) fullN) normArgs
                res <- settleExistential app
                update LSt { existentialMap $= insert key res }
                pure res
