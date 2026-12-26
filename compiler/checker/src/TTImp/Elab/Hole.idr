-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab.Hole

import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Unify
import Core.Value

import TTImp.Elab.Check
import TTImp.TTImp

%default covering

export
checkHole : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto e : Ref EST (EState vars)} ->
            RigCount -> ElabInfo ->
            NestedNames vars -> Env Term vars ->
            FC -> UserName -> Maybe (Glued vars) ->
            Core (Term vars, Glued vars)
checkHole rig elabinfo nest env fc n_in expected
    = do nm <- inCurrentNS (UN n_in)
         defs <- get Ctxt
         Nothing <- lookupCtxtExact nm (gamma defs)
             | _ => do log "elab.hole" 1 $ show nm ++ " already defined"
                       throw (AlreadyDefined fc nm)
         -- Abstract even the lets. Only the type of a written goal can
         -- be inferred, never the term that must inhabit it.
         let env' = letToLam env
         ty <- case expected of
                 Just g => getTerm g
                 Nothing => do nmty <- genName !(intern ("type_of_" ++ show n_in))
                               metaVar fc erased env' nmty (TType fc !(uniVar fc))
         (_, metaval) <- newMeta fc rig env' nm ty (Hole (length env') WrittenGoal) True
         saveHole nm
         pure (metaval, fromMaybe (gnf env ty) expected)
