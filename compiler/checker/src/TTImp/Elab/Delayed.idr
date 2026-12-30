-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab.Delayed

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Unify
import Core.Value

import TTImp.Elab.Check

import Libraries.Data.IntMap
import Libraries.Data.NameMap

%default covering

-- Build the retry outside the scope of the queue it will enter. Even a
-- pattern match in the callback can close over the enclosing locals.
-- A failed publish restores EST here. A successful one returns the same
-- undo action to the pass in case a later item fails.
retrying : {vars : _} -> {auto u : Ref UST UState} -> {auto e : Ref EST (EState vars)} ->
           NoSolveGuard -> FC -> Env Term vars -> Term vars ->
           (Ref DLY DelayedElabs -> Glued vars -> Core (Term vars, Glued vars)) ->
           DelayedElab
retrying nos fc env ty elab = MkDelayedElab $ \queue, publish => do
  est <- get EST
  withNoSolveGuard nos $
    catch (do (tm, _) <- elab queue (gnf env ty)
              let (closedTm, amb) = mkConstantCount fc env tm
              publish amb closedTm
              pure (put EST est))
          (\err => put EST est *> throw err)

-- Make a hole and elaborate it later, at the type the hole is given: the
-- expected type, or, where there is none, a hole for it. The elaborator is
-- given the cell of delayed elaborators and that type, as delayOnFailure's
-- retry is, its term evaluated again, since we might know more by then.
-- Elaborated at a type of its own instead, a case block would be
-- abstracted over its own scrutinee, which no clause can solve, and nothing
-- would relate it to the hole's, which the term the hole stands in has
-- meanwhile fixed.
export
delayElab : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {auto e : Ref EST (EState vars)} ->
            FC -> RigCount -> Env Term vars ->
            (expected : Maybe (Glued vars)) ->
            (pri : DelayReason) ->
            (Ref DLY DelayedElabs -> Glued vars -> Core (Term vars, Glued vars)) ->
            Core (Term vars, Glued vars)
delayElab {vars} fc rig env exp pri elab
    = do nos <- captureNoSolve
         nm <- genName (known Kdelayed)
         expected <- mkExpected exp
         ty <- getTerm expected
         (ci, dtm) <- newDelayed fc rig env nm ty
         logGlueNF "elab.delay" 5 ("Postponing elaborator " ++ show nm ++
                      " for") env expected
         defs <- get Ctxt
         update DLY ((pri, ci, localHints defs, retrying nos fc env ty elab) :: )
         pure (dtm, expected)
  where
    mkExpected : Maybe (Glued vars) -> Core (Glued vars)
    mkExpected (Just ty) = pure ty
    mkExpected Nothing
        = do nm <- genName (known KdelayTy)
             u <- uniVar
             ty <- metaVar fc erased env nm (TType fc u)
             pure (gnf env ty)

-- Try the given elaborator; if it fails, and the error matches the
-- predicate, make a hole and try it again later when more holes might
-- have been resolved.
-- The elaborator is given the cell of delayed elaborators and the expected
-- type, rather than capturing either (see DelayedElab): the first time the
-- type as the caller has it, and when it is retried the type's term
-- evaluated again, since we might know more by then. A glued type holds
-- the computations that make its term and its normal form, and the closure
-- the retry is stored as holds no computation, only the term.
export
delayOnFailure : {vars : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 {auto dl : Ref DLY DelayedElabs} ->
                 {auto e : Ref EST (EState vars)} ->
                 FC -> RigCount -> Env Term vars ->
                 (expected : Glued vars) ->
                 (Error -> Bool) ->
                 (pri : DelayReason) ->
                 (Ref DLY DelayedElabs -> Bool -> Glued vars -> Core (Term vars, Glued vars)) ->
                 Core (Term vars, Glued vars)
delayOnFailure fc rig env expected pred pri elab
    = recover [dl, e] (elab dl False expected) $ \err =>
        if pred err
           then do log "elab.delay" 10 ("Due to an error at " ++ show (getErrorLoc err))
                   delayElab fc rig env (Just expected) pri (\dl => elab dl True)
           else throw err

export
ambiguous : Error -> Bool
ambiguous err = case innermost err of
  AmbiguousElab {} => True
  AmbiguousName {} => True
  _ => False

||| Whether an elaboration failed because a linear binder was used at a
||| multiplicity it does not have, so that checking the term again at
||| multiplicity one may succeed. A name with several candidates fails when
||| all of them do, and checking again at one tries every candidate again,
||| so that failure is such a failure when any candidate's is.
export
misusesLinear : Error -> Bool
misusesLinear (LinearMisuse _ _ r _) = isLinear r
misusesLinear (AllFailed alts) = candidates alts
  where
    candidates : List (Maybe Name, Error) -> Bool
    candidates [] = False
    candidates ((_, err) :: rest) = misusesLinear err || candidates rest
misusesLinear (InType _ _ err) = misusesLinear err
misusesLinear (InCon _ err) = misusesLinear err
misusesLinear (InLHS _ _ err) = misusesLinear err
misusesLinear (InRHS _ _ err) = misusesLinear err
misusesLinear _ = False

||| How far apartness looks at the heads of two terms: through delays, as
||| for fields under a shared constructor, or stopping at them, as for the
||| two sides of an `impossible` clause's error, since the clause is
||| accepted only for a conflict outside any `Lazy`.
public export
data DelayView = ThroughDelays | StopAtDelays

mutual
  ||| Whether two terms can never be made equal: their heads, or the heads
  ||| of the fields under a constructor both share, are apart.
  export
  mismatchNF : {auto c : Ref Ctxt Defs} ->
               {vars : _} ->
               DelayView -> Defs -> NF vars -> NF vars -> Core Bool
  mismatchNF _ defs (NTCon _ xn _ xargs) (NTCon _ yn _ yargs)
      = if xn /= yn
           then pure True
           else anyM (mismatch defs) (zipWith (curry $ mapHom snd) xargs yargs)
  mismatchNF _ defs (NDCon _ _ xt _ xargs) (NDCon _ _ yt _ yargs)
      = if xt /= yt
           then pure True
           else anyM (mismatch defs) (zipWith (curry $ mapHom snd) xargs yargs)
  mismatchNF _ defs (NPrimVal _ xc) (NPrimVal _ yc) = pure (xc /= yc)
  mismatchNF ThroughDelays defs (NDelayed _ _ x) (NDelayed _ _ y) = mismatchNF ThroughDelays defs x y
  mismatchNF ThroughDelays defs (NDelay _ _ _ x) (NDelay _ _ _ y)
      = mismatchNF ThroughDelays defs !(evalClosure defs x) !(evalClosure defs y)

  -- NPrimVal is apart from NDCon, NTCon, NBind, and NType
  mismatchNF _ defs (NPrimVal {}) (NDCon {}) = pure True
  mismatchNF _ defs (NDCon {}) (NPrimVal {}) = pure True
  mismatchNF _ defs (NPrimVal {}) (NBind {}) = pure True
  mismatchNF _ defs (NBind {}) (NPrimVal {}) = pure True
  mismatchNF _ defs (NPrimVal {}) (NTCon {}) = pure True
  mismatchNF _ defs (NTCon {}) (NPrimVal {}) = pure True
  mismatchNF _ defs (NPrimVal {}) (NType {}) = pure True
  mismatchNF _ defs (NType {}) (NPrimVal {}) = pure True

  -- NTCon is apart from NBind, and NType
  mismatchNF _ defs (NTCon {}) (NBind {}) = pure True
  mismatchNF _ defs (NBind {}) (NTCon {}) = pure True
  mismatchNF _ defs (NTCon {}) (NType {}) = pure True
  mismatchNF _ defs (NType {}) (NTCon {}) = pure True

  -- NBind is apart from NType
  mismatchNF _ defs (NBind {}) (NType {}) = pure True
  mismatchNF _ defs (NType {}) (NBind {}) = pure True

  mismatchNF _ _ _ _ = pure False

  mismatch : {auto c : Ref Ctxt Defs} ->
             {vars : _} ->
             Defs -> (Closure vars, Closure vars) -> Core Bool
  -- Two held counts mismatch exactly where the counts differ
  -- (`FieldView`); any other two fields are taken apart.
  mismatch defs (x, y) = case (fieldView x, fieldView y) of
    (HeldField i, HeldField j) => pure (i /= j)
    _ => mismatchNF ThroughDelays defs !(evalClosure defs x) !(evalClosure defs y)

||| Whether no hole solved later can fix a conversion error, so it is not
||| retried: another question than apartness (`mismatchNF`), answered at
||| the heads only by clashing constructors or constants.
retryCannotFix : {auto c : Ref Ctxt Defs} ->
                 {vars : _} ->
                 Defs -> NF vars -> NF vars -> Core Bool
retryCannotFix defs x@(NTCon {}) y@(NTCon {}) = mismatchNF StopAtDelays defs x y
retryCannotFix defs x y
    = if isValue x && isValue y then mismatchNF StopAtDelays defs x y else pure False
  where
    isValue : NF vars -> Bool
    isValue (NDCon {}) = True
    isValue (NPrimVal {}) = True
    isValue _ = False

-- Errors that might be recoverable later if we try again. Generally -
-- ambiguity errors, type inference errors
recoverable : {auto c : Ref Ctxt Defs} ->
              Error -> Core Bool
recoverable (CantConvert _ gam env l r)
   = do defs <- get Ctxt
        let defs = { gamma := gam } defs
        pure $ not !(retryCannotFix defs !(nf defs env l) !(nf defs env r))
recoverable (CantSolveEq _ gam env l r)
   = do defs <- get Ctxt
        let defs = { gamma := gam } defs
        pure $ not !(retryCannotFix defs !(nf defs env l) !(nf defs env r))
recoverable (UndefinedName {}) = pure False
recoverable (LinearMisuse {}) = pure False
recoverable (GrowingSearch {}) = pure False
recoverable (InType _ _ err) = recoverable err
recoverable (InCon _ err) = recoverable err
recoverable (InLHS _ _ err) = recoverable err
recoverable (InRHS _ _ err) = recoverable err
recoverable (WhenUnifying _ _ _ _ _ err) = recoverable err
recoverable _ = pure True

||| Whether an elaboration failed because a type to match on is not known,
||| so that checking what is around it may settle the type.
export
needsType : Error -> Bool
needsType (CaseCompile _ _ UnknownType) = True
needsType (ValidCase _ _ (Right err)) = needsType err
needsType _ = False

-- What a pass learnt of a delayed elaborator that failed recoverably: the
-- unification state's solvedCount when its failing attempt began, and its
-- error.
record Failed where
  constructor MkFailed
  solvedThen : Int
  noSolveThen : List Int
  failure : Error

-- The delayed elaborators that failed recoverably, by their holes.
Failures : Type
Failures = IntMap Failed

-- How a delayed elaborator's attempt would end, where that is known without
-- running it: an attempt that begins at the same solvedCount and noSolve
-- guard set as its failing attempt began with has had no hole or guess solved
-- and no unknown made invertible or guard changed since, so it fails the same
-- way. Each delayed elaborator may retry delayed elaborators of its own, so
-- running such a failure again at every level of a nest, once in each pass,
-- costs time exponential in the nesting before the same error is reported.
-- Any progress since, by another elaborator or by solving constraints between
-- passes, runs it again.
knownFailure : Failures -> Int -> Int -> List Int -> Maybe Failed
knownFailure fs i now nos
    = do f <- lookup i fs
         if solvedThen f == now && noSolveThen f == nos
            then Just f
            else Nothing

undoAll : List (Core ()) -> Core ()
undoAll [] = pure ()
undoAll (u :: us) = u *> undoAll us

-- Try all the delayed elaborators. If there's a failure, we want to
-- show the ambiguity errors first (since that's the likely cause)
-- Return all the ones that need trying again, the EST undo actions for those
-- that succeeded (LIFO), and what was learnt of those that failed recoverably.
-- Where it throws, what it solved before stays, so every caller runs it in a
-- trial: a refused program's local function would otherwise be reported on
-- beside the error.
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
retryDelayed' keep p fs undos acc [] = pure (p, fs, undos, reverse acc)
retryDelayed' keep p fs undos acc (d@(_, i, hints, elab) :: ds)
    = do defs <- get Ctxt
         Just Delayed <- lookupDefExact (Resolved i) (gamma defs)
              | _ => retryDelayed' keep p fs undos acc ds
         ust <- get UST
         let before = solvedCount ust
         let nosNow = noSolveKeys ust
         let Nothing = knownFailure fs i before nosNow
              | Just f =>
                 do logC "elab.retry" 5 $ do pure $ "Not retrying unchanged delayed hole " ++ show !(getFullName (Resolved i))
                    failed f
         Right (nested, undoEst) <- attempt [dl] resolve
              | Left err => failed (MkFailed before nosNow err)
         retryDelayed' keep True (delete i fs) (undoEst :: undos) acc (reverse nested ++ ds)
  where
    saysLittle : Error -> Bool
    saysLittle (GenericMsg {}) = True
    saysLittle err = needsType err

    -- A failure `keep` accepts is kept, with what was unsolved when its
    -- attempt began, for a later pass to try again. Any other is reported,
    -- or, where it says little, a more helpful one a later elaborator gives.
    failed : Failed -> Core (Bool, Failures, List (Core ()), DelayedElabs)
    failed f
        = do logC "elab" 5 $ do pure $ "Error in " ++ show !(getFullName (Resolved i))
                                       ++ " at " ++ show (getErrorLoc (failure f))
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

    -- Fills the hole and gives the elaborators delayed inside together with
    -- the EST undo action. Publication runs inside `retrying` so captured
    -- guards remain active during obligation discharge and EST is rolled back
    -- if publication fails.
    resolve : Core (DelayedElabs, Core ())
    resolve
        = do logC "elab.retry" 5 $ do pure $ "Retrying delayed hole " ++ show !(getFullName (Resolved i))
             put DLY (the DelayedElabs [])
             oldHints <- localHints <$> get Ctxt
             update Ctxt { localHints := hints }
             undoEst <- catch (runDelayedElab elab $ \amb, tm => do
                                 update Ctxt { localHints := oldHints }
                                 True <- publishDelayedSolution (getLoc tm) i amb tm
                                   | False => throw (GenericMsg (getLoc tm) "Rejected delayed hole solution")
                                 logTerm "elab.update" 5 ("Resolved delayed hole " ++ show i) tm
                                 logTermNF "elab.update" 5 ("Resolved delayed hole NF " ++ show i) Env.empty tm)
                              (\err => update Ctxt { localHints := oldHints } *> throw err)
             pure (!(get DLY), undoEst)

export
retryDelayed : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               UnifyInfo -> DelayedElabs ->
               Core ()
retryDelayed mode ds = go IntMap.empty ds
  where
    go : Failures -> DelayedElabs -> Core ()
    go fs ds
        = do solveConstraints mode Normal -- maybe we can resolve some interfaces now
             (p, fs, _, ds) <- recover [dl] (retryDelayed' recoverable False fs [] [] ds) throw -- try everything again
             if p
                then go fs ds -- progress, go around again
                else ignore $ recover [dl] (retryDelayed' (const (pure False)) False fs [] [] ds) throw -- fail on all errors

-- Run an elaborator, then the delayed elaborators arising from it that
-- have the given priority. The others stay delayed, for whatever retries
-- the delayed elaborators around this one (an ambiguous name in a let's
-- value, delayed until its type is known, while the value's case blocks
-- run here). Each attempt starts the cell afresh, so they are kept aside
-- and put back after the retry, as the ones from before this elaborator
-- are: a delayed elaborator dropped never runs, and its hole is left
-- unsolved. One whose failure `keep` accepts stays delayed with them.
export
runDelays : {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {default (const (pure False)) keep : Error -> Core Bool} ->
            (DelayReason -> Bool) -> Core a -> Core a
runDelays pri elab
    = do olddelayed <- get DLY
         put DLY (the DelayedElabs [])
         tm <- catch elab (\err => put DLY olddelayed *> throw err)
         (now, later) <- partition hasPri <$> get DLY
         put DLY (the DelayedElabs [])
         log "elab.delay" 2 $ "Rerunning delayed in elaborator"
         (_, _, _, waiting) <- recover [dl]
           (retryDelayed' keep False IntMap.empty [] [] (reverse now))
           (\err => put DLY olddelayed *> throw err)
         put DLY (reverse waiting ++ later ++ olddelayed)
         pure tm
  where
    hasPri : (DelayReason, d) -> Bool
    hasPri (n, _) = pri n
