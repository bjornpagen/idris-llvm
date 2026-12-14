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
import Libraries.Data.NatSet

%default covering

relCacheKey : Name -> List (Nat, ClosedTerm) -> RelevanceKey
relCacheKey fullN instArgs = (fullN, map (\(i, t) => (i, termKey t)) instArgs)

-- Keep the pending erasures at the scope in which we found each Pi.
-- Substitution cannot change a Pi or universe head. A reducible head
-- still sees exactly the preceding binders replaced by placeholders.
data PiHead : Type where
  NonPi : PiHead
  Arrow : {0 vs : Scope} -> {0 x : Name} ->
          SizeOf vs -> SubstEnv vs [] -> Term vs -> Term (x :: vs) -> PiHead

piHead : {auto c : Ref Ctxt Defs} -> SizeOf vs -> SubstEnv vs [] -> Term vs -> Core PiHead
piHead sz env (Bind _ _ (Pi _ _ _ dom) sc) = pure (Arrow sz env dom sc)
piHead _ _ (TType {}) = pure NonPi
piHead sz env t = do
  Bind _ _ (Pi _ _ _ dom) sc <- normaliseTypeTerm (substs sz env (Core.Name.Scoped.embed t))
    | _ => pure NonPi
  pure (Arrow zero [] dom sc)

||| Positions in a TyCon's Pi telescope whose domain is itself a function.
hoParamPositions : {auto c : Ref Ctxt Defs} -> Name -> Core NatSet
hoParamPositions fullN = do
  defs <- get Ctxt
  Just tdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure NatSet.empty
  scan 0 zero [] tdef.type
  where
    scan : Nat -> SizeOf vs -> SubstEnv vs [] -> Term vs -> Core NatSet
    scan i sz env rawTy = do
      Arrow n sub dom sc <- piHead sz env rawTy | NonPi => pure NatSet.empty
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
extractHoInst : {auto c : Ref Ctxt Defs} -> Name -> List (Nat, ClosedTerm) -> List (Term vars) ->
                Core (List (Nat, ClosedTerm))
extractHoInst fullN hoBinds args = extractAt !(hoParamPositions fullN) hoBinds args

public export
extractHoInstClosed : {auto c : Ref Ctxt Defs} -> Name -> List ClosedTerm -> Core (List (Nat, ClosedTerm))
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

-- The first visit follows source order and publishes an empty lower
-- bound before descending. Only a reader of an improved bound needs to
-- scan again. A pending key denotes one scan regardless of fan-in.
RelWork : Type
RelWork = (List (Nat, ClosedTerm), List Name)

record Dependencies where
  constructor Watching
  reader : Maybe (RelevanceKey, RelWork)
  readers : SortedMap RelevanceKey (SortedMap RelevanceKey RelWork)
  pending : SortedMap RelevanceKey RelWork

freshBatch : Dependencies
freshBatch = Watching Nothing empty empty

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

mutual
  discoverRelPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   {auto rb : Ref RelBatch Dependencies} ->
                   Name -> List (Nat, ClosedTerm) -> Core NatSet
  discoverRelPos fullN instArgs = do
    st <- get LSt
    let key = relCacheKey fullN instArgs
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
    next <- scanCtorsRel instArgs dcons prev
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

  scanCtorsRel : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 {auto rb : Ref RelBatch Dependencies} ->
                 List (Nat, ClosedTerm) -> List Name -> NatSet -> Core NatSet
  scanCtorsRel _ [] acc = pure acc
  scanCtorsRel instArgs (cn :: cns) acc = do
    defs <- get Ctxt
    fullC <- toFullNames cn
    Just cdef <- lookupCtxtExact fullC defs.gamma | Nothing => scanCtorsRel instArgs cns acc
    cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
    let (depth, retArgs) = peelCtorRet 0 cTy
    let barePairs = bareBinderPairs 0 depth retArgs
    let allPairs  = barePairs ++ idxBinderPairs (map snd barePairs) 0 depth retArgs
    acc' <- walkCtorBinders barePairs allPairs 0 cTy acc
    scanCtorsRel instArgs cns acc'
    where
      peelCtorRet : {0 vs : Scope} -> Nat -> Term vs -> (Nat, List (Maybe Nat, List Nat))
      peelCtorRet d (Bind _ _ (Pi {}) sc) = peelCtorRet (S d) sc
      peelCtorRet d tm =
        (d, map (\a => (case a of Local _ _ dbIdx _ => Just dbIdx; _ => Nothing,
                        freeIndicesTerm 0 a)) (snd (unwindApp tm)))

      bareBinderPairs : Nat -> Nat -> List (Maybe Nat, List Nat) -> List (Nat, Nat)
      bareBinderPairs _ _ [] = []
      bareBinderPairs argIdx depth ((mDb, _) :: rs) =
        let rest = bareBinderPairs (S argIdx) depth rs in
        maybe rest (\bp => (argIdx, bp) :: rest) (mDb >>= binderPos depth)

      idxBinderPairs : List Nat -> Nat -> Nat -> List (Maybe Nat, List Nat) -> List (Nat, Nat)
      idxBinderPairs _ _ _ [] = []
      idxBinderPairs bareB argIdx depth ((Just _, _) :: rs) = idxBinderPairs bareB (S argIdx) depth rs
      idxBinderPairs bareB argIdx depth ((Nothing, dbs) :: rs) =
        let here = mapMaybe (\dbIdx =>
              do bp <- binderPos depth dbIdx
                 if elem bp bareB then Nothing else Just (argIdx, bp)) dbs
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
                         {auto rb : Ref RelBatch Dependencies} ->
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
  isRelevantInTypeWith hb idx tm@(App {}) = relevantHead hb idx tm
  isRelevantInTypeWith hb idx tm@(Meta {}) = relevantHead hb idx tm
  isRelevantInTypeWith _ _ _ = pure False

  relevantHead : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 {auto rb : Ref RelBatch Dependencies} ->
                 List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool
  relevantHead hb idx tm =
    let (h, args) = unwindApp tm in
    case h of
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
              (a0 :: rest) => do r0 <- isRelevantInTypeWith [] 0 body
                                 checkAny (if r0 then a0 :: rest else rest)
              [] => pure False
            _ => checkAny args
          Nothing => checkAny args
      Ref _ Func fn => do
        fullN <- toFullNames fn
        if isBuiltinEq fullN
          then pure False
          else checkFuncRel fullN args
      _ => checkPair hb idx h (checkAny args)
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

      checkAny : List (Term vars) -> Core Bool
      checkAny []        = pure False
      checkAny (a :: as) = do r <- isRelevantInTypeWith hb idx a; if r then pure True else checkAny as

      -- A solved meta is a closed lambda over its lexical environment.
      -- Instantiate that telescope once, then inspect the actual result.
      -- The captured arguments alone do not imply type dependence.
      checkSolution : SizeOf vs -> SubstEnv vs vars -> Term vs -> List (Term vars) -> Core Bool
      checkSolution sz sub (Bind _ _ (Lam {}) body) (a :: rest) =
        checkSolution (suc sz) (a :: sub) body rest
      checkSolution sz sub rhs extra =
        isRelevantInTypeWith hb idx
          (foldl (App EmptyFC) (substs sz sub (Core.Name.Scoped.embed rhs)) extra)

      checkMeta : Int -> List (Term vars) -> Core Bool
      checkMeta i spine = do
        defs <- get Ctxt
        Just gd <- lookupCtxtExact (Resolved i) defs.gamma | Nothing => checkAny spine
        PMDef _ [] body <- pure gd.definition | _ => checkAny spine
        walkTree body (\leaf, tree => case tree of
          STerm _ rhs => do
            tm <- leafTerm leaf rhs
            checkSolution zero [] tm spine
          _ => checkAny spine)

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

      checkLeafTyCon : List (Term vars) -> Nat -> Nat -> Term vs -> Core (Maybe (LeafSig, Bool))
      checkLeafTyCon callArgs pmLen depth rhsTm =
        case unwindApp rhsTm of
          (Ref _ (TyCon _) tn, rhsArgs) => do
            fullT <- toFullNames tn
            let extra = drop pmLen callArgs
            case classifyTyConName fullT of
              Just stc => checkRelPosArgs fullT (specialTyConRelPos stc) NatSet.empty rhsArgs extra
              Nothing => do
                hoPos <- hoParamPositions fullT
                let subArgs = map (\a => fromMaybe (Erased EmptyFC Placeholder) (subArg callArgs depth a)) rhsArgs
                hoInst <- extractAt hoPos hb subArgs
                relPos <- discoverRelPos fullT hoInst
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
                       r <- if NatSet.elem p relPos then isRelevantInTypeWith hb idx subTm else pure False
                       Just (restKeys, restR) <- checkPosList (S p) relPos keyPos as | Nothing => pure Nothing
                       pure (Just ((p, termKey fullSub) :: restKeys, r || restR))

          checkRelPosArgs : Name -> NatSet -> NatSet -> List (Term vs) -> List (Term vars) -> Core (Maybe (LeafSig, Bool))
          checkRelPosArgs fullT relPos hoPos rhsArgs extra = do
            let keyPos = NatSet.union relPos hoPos
            Just (relKeys, r1) <- checkPosList 0 relPos keyPos rhsArgs | Nothing => pure Nothing
            r2 <- if r1 then pure True else checkAny extra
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
          goAlts (alt :: rs) mSig anyR = do
            res <- case alt of
                     ConCase _ _ cargs sc => walkCaseLeaves leaf callArgs pmLen (d + length cargs) sc
                     DelayCase _ _ sc     => walkCaseLeaves leaf callArgs pmLen (S (S d)) sc
                     ConstCase _ sc       => walkCaseLeaves leaf callArgs pmLen d sc
                     DefaultCase sc       => walkCaseLeaves leaf callArgs pmLen d sc
            case res of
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
              if length callArgs < length pmArgs then checkAny callArgs
              else walkTree body (\leaf, tree => case tree of
                STerm _ rhs => do
                  rhsTm <- leafTerm leaf rhs
                  let fallbackUsed =
                        let used = freeIndicesTerm 0 rhsTm
                        in checkAny (mapMaybe (\i => getAt i callArgs) used ++ drop (length pmArgs) callArgs)
                  case unwindApp rhsTm of
                    (Ref _ (TyCon _) tn, rhsArgs) => do
                      fullT <- toFullNames tn
                      case traverse (subArg callArgs 0) rhsArgs of
                        Just instArgs => checkTyConArgs fullT (instArgs ++ drop (length pmArgs) callArgs)
                        Nothing       => fallbackUsed
                    _ => fallbackUsed
                _ => do
                  res <- walkCaseLeaves leaf callArgs (length pmArgs) 0 tree
                  case res of
                    Just (Just _, r) => pure r
                    _                => checkAny callArgs)
            _ => checkAny callArgs
          Nothing => checkAny callArgs

  checkPair : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
              {auto rb : Ref RelBatch Dependencies} ->
              List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool -> Core Bool
  checkPair hb idx t k = do
    r1 <- isRelevantInTypeWith hb idx t
    if r1 then pure True else k

runRelBatchFixpoint : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      {auto rb : Ref RelBatch Dependencies} -> Core ()
runRelBatchFixpoint = do
  batch <- get RelBatch
  let Just ((key, work), rest) = SortedMap.pop batch.pending | Nothing => pure ()
  put RelBatch ({ pending := rest } batch)
  st <- get LSt
  ignore $ scanEntry key work (fromMaybe NatSet.empty (lookup key st.relParamMap))
  runRelBatchFixpoint

public export
relevantParamPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Name -> List (Nat, ClosedTerm) -> Core NatSet
relevantParamPos fullN instArgs = do
  st <- get LSt
  let key = relCacheKey fullN instArgs
  case lookup key st.relParamMap of
    Just cached => pure cached
    Nothing => do
      rb <- newRef RelBatch freshBatch
      initial <- startRelPos key fullN instArgs
      runRelBatchFixpoint
      st' <- get LSt
      pure (fromMaybe initial (lookup key st'.relParamMap))

public export
isRelevantInType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Nat -> Term vars -> Core Bool
isRelevantInType idx tm = do
  rb <- newRef RelBatch freshBatch
  settle
  where
    settle : {auto rb : Ref RelBatch Dependencies} -> Core Bool
    settle = do
      result <- isRelevantInTypeWith [] idx tm
      batch <- get RelBatch
      case SortedMap.pop batch.pending of
        Nothing => pure result
        Just _ => runRelBatchFixpoint >> settle
