-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.As

import Core.Env
import Core.Unify

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.ImplicitBind
import TTImp.TTImp

%default covering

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
          {auto o : Ref ROpts REPLOpts} ->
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
      infoClean = clearContHint elabinfo
  (pattm, patty) <- check rigPat infoClean nest env pat topexp
  (mid, tm, exp, bty, _) <- mkPatternHole nameFC rigAs n env (implicitMode infoClean) topexp
  update EST { boundNames $= ((n, mkImplBinding env (AsBinding mid rigAs Explicit tm exp pattm)) ::)
             , toBind $= ((n, mkImplBinding env (AsBinding mid rigAs Explicit tm bty pattm)) ::) }
  (ntm, _) <- checkExp rigAs infoClean env nameFC tm (gnf env exp) (Just patty)
  pure (As fc side ntm pattm, patty)
