-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab.RunElab

import Core.Env
import Core.Normalise
import Core.Reflect
import Core.Unify
import Core.Value
import Idris.REPL.Opts
import Idris.Syntax
import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.Reflect
import TTImp.TTImp
import TTImp.TTImp.Functor
import TTImp.Unelab

-- A continuation computes the next action, so the syntax of the macro
-- does not bound the length of its execution.
%default covering

reflectionNS : Namespace
reflectionNS = nsOf [known KLanguage, known KReflection]

-- Subset refusals (`Unsupported`, `ProgramRefused`) are compiler boundaries,
-- not elaboration failures: catching one in `Try` would take the fallback
-- branch for a construct upstream Idris 2 accepts, contradicting upstream
-- semantics.
total
refusal : Error -> Maybe Error
refusal e@(Unsupported {}) = Just e
refusal e@ProgramRefused = Just e
refusal (Fatal err) = refusal err
refusal (WhenUnifying _ _ _ _ _ err) = refusal err
refusal (InType _ _ err) = refusal err
refusal (InCon _ err) = refusal err
refusal (InLHS _ _ err) = refusal err
refusal (InRHS _ _ err) = refusal err
refusal (AllFailed errs) = firstRefusal errs
  where
    firstRefusal : List (Maybe Name, Error) -> Maybe Error
    firstRefusal [] = Nothing
    firstRefusal ((_, err) :: rest) = case refusal err of
      Just r => Just r
      Nothing => firstRefusal rest
refusal _ = Nothing

-- Only the pure fragment of Language.Reflection.Elab runs here. Check
-- elaborates in the caller's scope, with its own temporary bindings, and
-- Try runs its first branch inside a transactional `recover [dl, s]` so a
-- failing trial leaves no staged definitions, holes, guesses, constraints,
-- delayed elaborators, or syntax edits behind.
elabScript : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto o : Ref ROpts REPLOpts} ->
             RigCount -> FC -> NestedNames vars -> Env Term vars -> NF vars ->
             Core (NF vars)
elabScript rig fc nest env (NDCon _ n _ _ args) = do
  full@(NS ns op) <- toFullNames n
    | other => throw (Unsupported fc (RefusedElab other))
  let True = ns == reflectionNS
    | False => throw (Unsupported fc (RefusedElab full))
  action full (knownRoot op) (map snd args)
  where
    result : Reflect a => a -> Core (NF vars)
    result x = do
      defs <- get Ctxt
      nfOpts withAll defs env !(reflect fc defs False env x)

    run : Closure vars -> Core (NF vars)
    run act = do
      defs <- get Ctxt
      elabScript rig fc nest env !(evalClosure defs act)

    action : Name -> Maybe Known -> List (Closure vars) -> Core (NF vars)
    action _ (Just KElabPure) [_, value] = do
      defs <- get Ctxt
      evalClosureCleared defs value
    action _ (Just KElabMap) [_, _, fn, act] = do
      val <- run act
      defs <- get Ctxt
      arg <- quote defs env val
      applyArg defs withHoles env !(evalClosure defs fn) arg
    action _ (Just KElabAp) [_, _, fn, act] = do
      f <- run fn
      val <- run act
      defs <- get Ctxt
      arg <- quote defs env val
      applyArg defs withHoles env f arg
    action _ (Just KElabBind) [_, _, act, k] = do
      val <- run act
      defs <- get Ctxt
      arg <- quote defs env val
      next <- applyArg defs withAll env !(evalClosure defs k) arg
      elabScript rig fc nest env next
    action _ (Just KElabFail) [_, loc, msg] = do
      defs <- get Ctxt
      message <- reify defs !(evalClosure defs msg)
      whereAt <- reify defs !(evalClosure defs loc)
      throw (GenericMsg (case whereAt of EmptyFC => fc; x => x) message)
    action _ (Just KElabTry) [_, first, second] =
      recover [dl, s]
        (do constart <- getNextEntry
            res <- run first
            -- Force constraints and proof searches introduced during the first
            -- branch to settle before committing, so a delayed failure rolls
            -- back cleanly and runs the fallback instead of succeeding early.
            solveConstraintsAfter constart inTerm LastChance
            pure res)
        (\err => case refusal err of
                   Just r => throw r
                   Nothing => run second)
    action _ (Just KElabGetFC) [] = result fc
    action _ (Just KElabCheck) [ty, tm] = do
      defs <- get Ctxt
      expected <- evalClosure defs ty
      syntax <- reify defs !(evalClosure defs tm)
      idx <- resolveName (knownUN KElabScript)
      e <- newRef EST (initEStateSub idx env Refl)
      (checked, _) <- runDelays (const True) $
          check rig (initElabInfo InExpr) nest env syntax (Just (glueBack defs env expected))
      nfCleared !(get Ctxt) env checked
    action _ (Just KElabQuote) [_, tm] = do
      defs <- get Ctxt
      value <- evalClosure defs tm
      defs <- get Ctxt
      raw <- unelabUniqueBinders env !(quoteCleared defs env value)
      result (map rawName raw)
    action op _ _ = throw (Unsupported fc (RefusedElab op))
elabScript _ fc _ _ _ = throw (GenericMsg fc "Elaborator script did not reduce to an action")

export
checkRunElab : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto e : Ref EST (EState vars)} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               RigCount -> ElabInfo -> NestedNames vars -> Env Term vars ->
               FC -> RawImp -> Maybe (Glued vars) -> Core (Term vars, Glued vars)
checkRunElab rig info nest env fc script exp = do
  expected <- maybe (pure Nothing) atHead exp >>= maybe unknown pure
  elabTy <- appCon fc !(get Ctxt) (NS reflectionNS (knownUN KElab)) [expected]
  (tm, _) <- runDelays (const True) $
      check rig info nest env script (Just (gnf env elabTy))
  solveConstraints inTerm Normal
  act <- nfOpts withAll !(get Ctxt) env tm
  value <- elabScript rig fc nest env act
  term <- quoteCleared !(get Ctxt) env value
  checkExp rig info env fc term (gnf env expected) exp
  where
    unknown : Core (Term vars)
    unknown = metaVar fc erased env !(genName (known KScriptTy)) (TType fc !(uniVar fc))

    -- A delay of unknown reason stays at the head of what is expected: in
    -- the script's type an unknown could be solved to a type around it.
    atHead : Glued vars -> Core (Maybe (Term vars))
    atHead ty = case !(getNF ty) of
      NDelayed _ LUnknown _ => pure Nothing
      _ => Just <$> getTerm ty
