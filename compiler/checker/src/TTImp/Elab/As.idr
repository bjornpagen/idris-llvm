-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab.As

import Core.Env
import Core.Unify

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.ImplicitBind
import TTImp.TTImp

%default covering

-- Only one side can be usable if it's linear! Normally we'd assume this
-- to be the new variable (UseRight), but in generated case blocks it's
-- better if it's the pattern (UseLeft). The pattern's multiplicity, then
-- the name's.
sideRigs : UseSide -> RigCount -> (RigCount, RigCount)
sideRigs UseLeft rig = if isLinear rig then (linear, erased) else (rig, rig)
sideRigs UseRight rig = if isLinear rig then (erased, linear) else (rig, rig)

export
checkAs : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          {auto dl : Ref DLY DelayedElabs} ->
          {auto e : Ref EST (EState vars)} ->
          {auto s : Ref Syn SyntaxInfo} ->
          {auto o : Ref ROpts REPLOpts} ->
          RigCount -> ElabInfo ->
          NestedNames vars -> Env Term vars ->
          FC -> (nameFC : FC) -> UseSide -> Name -> RawImp -> Maybe (Glued vars) ->
          Core (Term vars, Glued vars)
checkAs rig elabinfo nest env fc nameFC side n_in pat topexp
    = do let InLHS _ = elabMode elabinfo
             | _ => do log "elab.as" 2 $ "Bad @-pattern " ++ show pat
                       throw (GenericMsg fc "@-patterns only allowed in pattern clauses")
         est <- get EST
         let n = PV n_in (defining est)
         noteLHSPatVar (elabMode elabinfo) n_in
         notePatVar n
         let Nothing = lookup n (boundNames est)
             | Just _ => throw (NonLinearPattern fc n_in)
         let (rigPat, rigAs) = sideRigs side rig
         (pattm, patty) <- check rigPat elabinfo nest env pat topexp
         (tm, exp, bty, _) <- mkPatternHole nameFC rig n env (implicitMode elabinfo) topexp
         log "elab.as" 5 $ "Added as pattern name " ++ show (n, (rigAs, tm, exp, bty))
         update EST { boundNames $= ((n, AsBinding rigAs Explicit tm exp pattm) ::),
                      toBind $= ((n, AsBinding rigAs Explicit tm bty pattm) ::) }
         (ntm, _) <- checkExp rig elabinfo env nameFC tm (gnf env exp) (Just patty)
         pure (As fc side ntm pattm, patty)
