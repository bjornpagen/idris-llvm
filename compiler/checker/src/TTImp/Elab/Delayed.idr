-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Delayed

import Core.Case.CaseTree
import Core.Env
import Core.Meta.Store
import Core.Normalise
import Core.Unify
import Core.Value

import TTImp.Elab.Check

import Libraries.Data.IntMap

%default covering

-- Captures the scope-local frame of the single shared `Ref EST EState` at the
-- moment `delayElab` enqueues the delayed retry (0 overhead on non-delayed code!).
-- During retry:
--   1) Installs `snap` onto `EST` while keeping accumulated `saveHoles`/`marks`/`lhsPatVars`.
--   2) On success: restores the outer caller's scope-local frame onto `EST`
--      while preserving any `saveHoles`/`marks`/`lhsPatVars` recorded during `elab`
--      (and returns a full `put EST estBefore` undo action in case a later retry aborts).
--   3) On failure: restores `estBefore` completely.
retrying : {vars : _} -> {auto u : Ref UST UState} -> {auto e : Ref EST EState} ->
           ScopeSnap -> NoSolveGuard -> FC -> Env Term vars -> Term vars ->
           (Ref DLY DelayedElabs -> Glued vars -> Core (Term vars, Glued vars)) ->
           DelayedElab
retrying snap nos fc env ty elab = MkDelayedElab $ \queue, publish => do
  estBefore <- get EST
  let callerSnap = captureScopeSnap estBefore
  put EST (installScopeSnap snap estBefore)
  withNoSolveGuard nos $
    catch (do (tm, _) <- elab queue (gnf env ty)
              let (closedTm, amb) = mkConstantCount fc env tm
              publish amb closedTm
              estAfter <- get EST
              -- If `retrying` ran at the same scope depth (`curDepth` unchanged),
              -- keep linear-use / unbound updates; otherwise restore outer frame!
              let merged = if callerSnap.snapCurDepth == snap.snapCurDepth
                             then estAfter
                             else installScopeSnap callerSnap estAfter
              put EST merged
              pure (put EST estBefore))
          (\err => put EST estBefore *> throw err)

export
delayElab : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {auto e : Ref EST EState} ->
            FC -> RigCount -> Env Term vars ->
            (expected : Maybe (Glued vars)) ->
            (pri : DelayReason) ->
            (Ref DLY DelayedElabs -> Glued vars -> Core (Term vars, Glued vars)) ->
            Core (Term vars, Glued vars)
delayElab fc rig env exp pri elab = do
  nos <- captureNoSolve
  snap <- captureScopeSnap <$> get EST
  nm <- genName (known Kdelayed)
  expected <- mkExpected exp
  ty <- getTerm expected
  (ci, dtm) <- newDelayed fc rig env nm ty
  defs <- get Ctxt
  update DLY ((pri, ci, localHints defs, retrying snap nos fc env ty elab) ::)
  pure (dtm, expected)
  where
    mkExpected : Maybe (Glued vars) -> Core (Glued vars)
    mkExpected (Just ty) = pure ty
    mkExpected Nothing = do
      nm <- genName (known KdelayTy)
      u <- uniVar
      ty <- metaVar fc erased env nm (TType fc u)
      pure (gnf env ty)

export
delayOnFailure : {vars : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 {auto dl : Ref DLY DelayedElabs} ->
                 {auto e : Ref EST EState} ->
                 FC -> RigCount -> Env Term vars ->
                 (expected : Glued vars) ->
                 (Error -> Bool) ->
                 (pri : DelayReason) ->
                 (Ref DLY DelayedElabs -> Bool -> Glued vars -> Core (Term vars, Glued vars)) ->
                 Core (Term vars, Glued vars)
delayOnFailure fc rig env expected pred pri elab =
  recover [dl, e] (elab dl False expected) $ \err =>
    if pred err
      then delayElab fc rig env (Just expected) pri (\q => elab q True)
      else throw err

export
ambiguous : Error -> Bool
ambiguous err = case innermost err of
  AmbiguousElab {} => True
  AmbiguousName {} => True
  _ => False

export
misusesLinear : Error -> Bool
misusesLinear (LinearMisuse _ _ r _) = isLinear r
misusesLinear (AllFailed alts) = any (misusesLinear . snd) alts
misusesLinear (InType _ _ err) = misusesLinear err
misusesLinear (InCon _ err) = misusesLinear err
misusesLinear (InLHS _ _ err) = misusesLinear err
misusesLinear (InRHS _ _ err) = misusesLinear err
misusesLinear _ = False

public export
data DelayView = ThroughDelays | StopAtDelays

mutual
  -- Peels `VGlue` via `whnfView` (W3.4a/b) before head apartness comparison.
  export
  mismatchNF : {auto c : Ref Ctxt Defs} ->
               {vars : _} ->
               DelayView -> Defs -> Env Term vars -> NF vars -> NF vars -> Core Bool
  mismatchNF view defs env lRaw rRaw = do
    l <- liftNbE (whnfView defs env lRaw)
    r <- liftNbE (whnfView defs env rRaw)
    mismatchForced view defs env l r

  mismatchForced : {auto c : Ref Ctxt Defs} ->
                   {vars : _} ->
                   DelayView -> Defs -> Env Term vars -> NF vars -> NF vars -> Core Bool
  mismatchForced _ defs env (NTCon _ xn _ xargs) (NTCon _ yn _ yargs) =
    if xn /= yn then pure True
    else anyM (mismatch defs env) (zipWith (curry (mapHom snd)) xargs yargs)
  mismatchForced _ defs env (NDCon _ _ xt _ xargs) (NDCon _ _ yt _ yargs) =
    if xt /= yt then pure True
    else anyM (mismatch defs env) (zipWith (curry (mapHom snd)) xargs yargs)
  mismatchForced _ _ _ (NPrimVal _ xc) (NPrimVal _ yc) = pure (xc /= yc)
  mismatchForced ThroughDelays defs env (NDelayed _ _ x) (NDelayed _ _ y) =
    mismatchNF ThroughDelays defs env x y
  mismatchForced ThroughDelays defs env (NDelay _ _ _ x) (NDelay _ _ _ y) =
    mismatchNF ThroughDelays defs env !(evalClosure defs x) !(evalClosure defs y)
  mismatchForced _ _ _ (NPrimVal {}) (NDCon {}) = pure True
  mismatchForced _ _ _ (NDCon {}) (NPrimVal {}) = pure True
  mismatchForced _ _ _ (NPrimVal {}) (NBind {}) = pure True
  mismatchForced _ _ _ (NBind {}) (NPrimVal {}) = pure True
  mismatchForced _ _ _ (NPrimVal {}) (NTCon {}) = pure True
  mismatchForced _ _ _ (NTCon {}) (NPrimVal {}) = pure True
  mismatchForced _ _ _ (NPrimVal {}) (NType {}) = pure True
  mismatchForced _ _ _ (NType {}) (NPrimVal {}) = pure True
  mismatchForced _ _ _ (NTCon {}) (NBind {}) = pure True
  mismatchForced _ _ _ (NBind {}) (NTCon {}) = pure True
  mismatchForced _ _ _ (NTCon {}) (NType {}) = pure True
  mismatchForced _ _ _ (NType {}) (NTCon {}) = pure True
  mismatchForced _ _ _ (NBind {}) (NType {}) = pure True
  mismatchForced _ _ _ (NType {}) (NBind {}) = pure True
  mismatchForced _ _ _ _ _ = pure False

  mismatch : {auto c : Ref Ctxt Defs} ->
             {vars : _} ->
             Defs -> Env Term vars -> (Closure vars, Closure vars) -> Core Bool
  mismatch defs env (x, y) = case (fieldView x, fieldView y) of
    (HeldField i, HeldField j) => pure (i /= j)
    _ => mismatchNF ThroughDelays defs env !(evalClosure defs x) !(evalClosure defs y)

retryCannotFix : {auto c : Ref Ctxt Defs} ->
                 {vars : _} ->
                 Defs -> Env Term vars -> NF vars -> NF vars -> Core Bool
retryCannotFix defs env xRaw yRaw = do
  x <- liftNbE (whnfView defs env xRaw)
  y <- liftNbE (whnfView defs env yRaw)
  case (x, y) of
    (NTCon {}, NTCon {}) => mismatchForced StopAtDelays defs env x y
    _ => if isValue x && isValue y then mismatchForced StopAtDelays defs env x y else pure False
  where
    isValue : NF vars -> Bool
    isValue (NDCon {}) = True
    isValue (NPrimVal {}) = True
    isValue _ = False

recoverable : {auto c : Ref Ctxt Defs} -> Error -> Core Bool
recoverable (CantConvert _ gam env l r) = do
  defs <- get Ctxt
  let defs' = { gamma := gam } defs
  not <$> retryCannotFix defs' env !(nf defs' env l) !(nf defs' env r)
recoverable (CantSolveEq _ gam env l r) = do
  defs <- get Ctxt
  let defs' = { gamma := gam } defs
  not <$> retryCannotFix defs' env !(nf defs' env l) !(nf defs' env r)
recoverable (UndefinedName {}) = pure False
recoverable (LinearMisuse {}) = pure False
recoverable (GrowingSearch {}) = pure False
recoverable (InType _ _ err) = recoverable err
recoverable (InCon _ err) = recoverable err
recoverable (InLHS _ _ err) = recoverable err
recoverable (InRHS _ _ err) = recoverable err
recoverable (WhenUnifying _ _ _ _ _ err) = recoverable err
recoverable _ = pure True

export
needsType : Error -> Bool
needsType (CaseCompile _ _ UnknownType) = True
needsType (ValidCase _ _ (Right err)) = needsType err
needsType _ = False

record Failed where
  constructor MkFailed
  solvedThen  : Int
  noSolveThen : List Int
  failure     : Error

Failures : Type
Failures = IntMap Failed

knownFailure : Failures -> Int -> Int -> List Int -> Maybe Failed
knownFailure fs i now nos = do
  f <- lookup i fs
  if solvedThen f == now && noSolveThen f == nos then Just f else Nothing

undoAll : List (Core ()) -> Core ()
undoAll [] = pure ()
undoAll (u :: us) = u *> undoAll us

-- W3.1a: O(1) `lookupMeta mid` check for `MetaDelayed` + `Unsolved _`
-- (replaces `lookupDefExact (Resolved i) (gamma defs)`!).
isOpenDelayedMeta : {auto c : Ref Ctxt Defs} -> MetaId -> Core Bool
isOpenDelayedMeta mid = do
  Just entry <- lookupMeta mid | Nothing => pure False
  pure (isUnsolvedMeta entry && case entry.kind of { MetaDelayed => True; _ => False })

retryDelayed' : {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {auto dl : Ref DLY DelayedElabs} ->
                (keep : Error -> Core Bool) ->
                (progress : Bool) ->
                Failures ->
                List (Core ()) ->
                DelayedElabs ->
                DelayedElabs ->
                Core (Bool, Failures, List (Core ()), DelayedElabs)
retryDelayed' _ p fs undos acc [] = pure (p, fs, undos, reverse acc)
retryDelayed' keep p fs undos acc (d@(_, i, hints, elab) :: ds) = do
  True <- isOpenDelayedMeta i
    | False => retryDelayed' keep p fs undos acc ds
  ust <- get UST
  let before = solvedCount ust
      nosNow = noSolveKeys ust
  case knownFailure fs i before nosNow of
    Just f => failed f
    Nothing => do
      Right (nested, undoEst) <- attempt [dl] resolve
        | Left err => failed (MkFailed before nosNow err)
      retryDelayed' keep True (delete i fs) (undoEst :: undos) acc (reverse nested ++ ds)
  where
    saysLittle : Error -> Bool
    saysLittle (GenericMsg {}) = True
    saysLittle err = needsType err

    failed : Failed -> Core (Bool, Failures, List (Core ()), DelayedElabs)
    failed f =
      if !(keep (failure f))
        then retryDelayed' keep p (insert i f fs) undos (d :: acc) ds
        else if not (saysLittle (failure f))
        then undoAll undos *> throw (failure f)
        else recover [dl]
               (do (_, _, probeUndos, _) <- retryDelayed' keep p fs [] [] ds
                   undoAll probeUndos
                   undoAll undos
                   throw (failure f))
               (\err' => do undoAll undos
                            throw (if saysLittle err' then failure f else err'))

    resolve : Core (DelayedElabs, Core ())
    resolve = do
      put DLY (the DelayedElabs [])
      oldHints <- localHints <$> get Ctxt
      update Ctxt { localHints := hints }
      undoEst <- catch (runDelayedElab elab $ \amb, tm => do
                          update Ctxt { localHints := oldHints }
                          True <- publishDelayedSolution (getLoc tm) i amb tm
                            | False => throw (GenericMsg (getLoc tm) "Rejected delayed hole solution")
                          pure ())
                       (\err => update Ctxt { localHints := oldHints } *> throw err)
      pure (!(get DLY), undoEst)

export
retryDelayed : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               UnifyInfo -> DelayedElabs ->
               Core ()
retryDelayed _ [] = pure ()
retryDelayed mode ds = go IntMap.empty ds
  where
    go : Failures -> DelayedElabs -> Core ()
    go fs pending = do
      ust <- get UST
      unless (IntMap.isEmpty (constraints ust)) $
        solveConstraints mode Normal
      (p, fs', _, left) <- recover [dl] (retryDelayed' recoverable False fs [] [] pending) throw
      if p
        then go fs' left
        else ignore $ recover [dl] (retryDelayed' (const (pure False)) False fs' [] [] left) throw

export
runDelays : {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {default (const (pure False)) keep : Error -> Core Bool} ->
            (DelayReason -> Bool) -> Core a -> Core a
runDelays pri elab = do
  olddelayed <- get DLY
  put DLY (the DelayedElabs [])
  tm <- catch elab (\err => put DLY olddelayed *> throw err)
  cur <- get DLY
  if isNil cur
    then put DLY olddelayed *> pure tm
    else do
      let (now, later) = partition (pri . fst) cur
      put DLY (the DelayedElabs [])
      waiting <- if isNil now
                   then pure []
                   else do (_, _, _, w) <- recover [dl]
                             (retryDelayed' keep False IntMap.empty [] [] (reverse now))
                             (\err => put DLY olddelayed *> throw err)
                           pure w
      put DLY (reverse waiting ++ later ++ olddelayed)
      pure tm
