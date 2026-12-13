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

-- Only the pure fragment of Language.Reflection.Elab runs here. Check
-- elaborates in the caller's scope, with its own temporary bindings.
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
  action !(get Ctxt) full (knownRoot op) (map snd args)
  where
    result : Reflect a => a -> Core (NF vars)
    result x = do
      defs <- get Ctxt
      nfOpts withAll defs env !(reflect fc defs False env x)

    run : Defs -> Closure vars -> Core (NF vars)
    run defs act = elabScript rig fc nest env !(evalClosure defs act)

    action : Defs -> Name -> Maybe Known -> List (Closure vars) -> Core (NF vars)
    action defs _ (Just KElabPure) [_, value] = evalClosure (clearDefs defs) value
    action defs _ (Just KElabMap) [_, _, fn, act] = do
      arg <- quote defs env !(run defs act)
      applyArg defs withHoles env !(evalClosure defs fn) arg
    action defs _ (Just KElabAp) [_, _, fn, act] = do
      f <- run defs fn
      arg <- quote defs env !(run defs act)
      applyArg defs withHoles env f arg
    action defs _ (Just KElabBind) [_, _, act, k] = do
      arg <- quote defs env !(run defs act)
      next <- applyArg defs withAll env !(evalClosure defs k) arg
      elabScript rig fc nest env next
    action defs _ (Just KElabFail) [_, loc, msg] = do
      message <- reify defs !(evalClosure defs msg)
      whereAt <- reify defs !(evalClosure defs loc)
      throw (GenericMsg (case whereAt of EmptyFC => fc; x => x) message)
    action defs _ (Just KElabGetFC) [] = result fc
    action defs _ (Just KElabCheck) [ty, tm] = do
      expected <- evalClosure defs ty
      syntax <- reify defs !(evalClosure defs tm)
      idx <- resolveName (knownUN KElabScript)
      e <- newRef EST (initEStateSub idx env Refl)
      (checked, _) <- runDelays (const True) $
          check rig (initElabInfo InExpr) nest env syntax (Just (glueBack defs env expected))
      nf (clearDefs defs) env checked
    action defs _ (Just KElabQuote) [_, tm] = do
      value <- evalClosure defs tm
      defs <- get Ctxt
      raw <- unelabUniqueBinders env !(quote (clearDefs defs) env value)
      result (map rawName raw)
    action _ op _ _ = throw (Unsupported fc (RefusedElab op))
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
  expected <- case exp of
    Just ty => getTerm ty
    Nothing => do
      name <- genName (known KScriptTy)
      metaVar fc erased env name (TType fc !(uniVar fc))
  elabTy <- appCon fc !(get Ctxt) (NS reflectionNS (knownUN KElab)) [expected]
  (tm, _) <- runDelays (const True) $
      check rig info nest env script (Just (gnf env elabTy))
  solveConstraints inTerm Normal
  act <- nfOpts withAll !(get Ctxt) env tm
  value <- elabScript rig fc nest env act
  term <- quote (clearDefs !(get Ctxt)) env value
  pure (term, gnf env expected)
