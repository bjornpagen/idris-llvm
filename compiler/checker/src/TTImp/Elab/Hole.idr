-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Hole

import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Unify
import Core.Value

import TTImp.Elab.Check
import TTImp.TTImp

import Libraries.Data.WithDefault

%default covering

export
checkHole : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto e : Ref EST EState} ->
            RigCount -> ElabInfo ->
            NestedNames vars -> Env Term vars ->
            FC -> UserName -> Maybe (Glued vars) ->
            Core (Term vars, Glued vars)
checkHole rig _ _ env fc n_in expected = do
  nm <- inCurrentNS (UN n_in)
  defs <- get Ctxt
  Nothing <- lookupCtxtExact nm (gamma defs)
    | _ => throw (AlreadyDefined fc nm)
  -- Abstract even the lets. Only the type of a written goal can
  -- be inferred, never the term that must inhabit it.
  let env' = letToLam env
  ty <- case expected of
          Just g => getTerm g
          Nothing => do
            nmty <- genName !(intern ("type_of_" ++ show n_in))
            metaVar fc erased env' nmty (TType fc !uniVar)
  (_, metaval) <- newMeta fc rig env' nm ty MetaGoal True
  -- The goal is declared at once: what follows may refer to it, and no other
  -- definition may take its name.
  ignore $ addDef nm (newDef fc nm rig Scope.empty (abstractEnvTypePruned fc env' ty) (specified Public) Hole)
  saveHole nm
  pure (metaval, fromMaybe (gnf env ty) expected)
