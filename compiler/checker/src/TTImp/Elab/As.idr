-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.As

import Core.Context
import Core.Env
import Core.Unify

import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.ImplicitBind
import TTImp.TTImp

%default covering

-- It's usually better if the usable portion of a linear @-pattern is taken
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
          {auto e : Ref EST EState} ->
          {auto s : Ref Syn SyntaxInfo} ->
          RigCount -> ElabInfo ->
          NestedNames vars -> Env Term vars ->
          FC -> (nameFC : FC) -> UseSide -> Name -> RawImp -> Maybe (Glued vars) ->
          Core (Term vars, Glued vars)
checkAs rig elabinfo nest env fc nameFC side n_in pat topexp = do
  let InLHS _ = elabMode elabinfo
        | _ => throw (GenericMsg fc "@-patterns only allowed in pattern clauses")
  est <- get EST
  let n = PV n_in est.defining
  noteLHSPatVar (elabMode elabinfo) n_in
  let Nothing = lookup n est.boundNames
        | Just _ => throw (NonLinearPattern fc n_in)
  let (rigPat, rigAs) = sideRigs side rig
  (pattm, patty) <- check rigPat elabinfo nest env pat topexp
  (mid, tm, exp, bty, _) <- mkPatternHole nameFC rigAs n env (implicitMode elabinfo) topexp
  update EST { boundNames $= ((n, mkImplBinding env (AsBinding mid rigAs Explicit tm exp pattm)) ::)
             , toBind $= ((n, mkImplBinding env (AsBinding mid rigAs Explicit tm bty pattm)) ::) }
  (ntm, _) <- checkExp rigAs elabinfo env nameFC tm (gnf env exp) (Just patty)
  pure (As fc side ntm pattm, patty)
