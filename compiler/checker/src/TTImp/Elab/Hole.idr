-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Hole

import Core.Env
import Core.Meta.Store
import Core.Normalise
import Core.Unify
import Core.Value

import TTImp.Elab.Check
import TTImp.TTImp

%default covering

-- W3.1a + #522 Catch #4: check BOTH `defs.gamma` AND `defs.metas.goals`
-- (`lookupGoal`) so duplicate written `?foo` goals still throw `AlreadyDefined`!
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
  Nothing <- coreLift (lookupGoal defs.metas nm)
    | _ => throw (AlreadyDefined fc nm)
  let env' = letToLam env
  ty <- case expected of
          Just g => getTerm g
          Nothing => do
            nmty <- genName !(intern ("type_of_" ++ show n_in))
            metaVar fc erased env' nmty (TType fc !uniVar)
  (_, metaval) <- newMeta fc rig env' nm ty MetaGoal True
  saveHole nm
  pure (metaval, fromMaybe (gnf env ty) expected)
