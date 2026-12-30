-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Lazy

import Core.Env
import Core.Normalise
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import Libraries.Data.IntMap

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.TTImp

%default covering

export
checkDelayed : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto e : Ref EST EState} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               RigCount -> ElabInfo ->
               NestedNames vars -> Env Term vars ->
               FC -> LazyReason -> RawImp -> Maybe (Glued vars) ->
               Core (Term vars, Glued vars)
checkDelayed rig elabinfo nest env fc r tm exp = do
  let infoClean = clearContHint elabinfo
  u <- uniVar
  (tm', _) <- check rig infoClean nest env tm (Just (gType fc u))
  checkExp rig infoClean env fc (TDelayed fc r tm') (gType fc u) exp

export
checkDelayAt : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto e : Ref EST EState} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               RigCount -> ElabInfo ->
               NestedNames vars -> Env Term vars ->
               FC -> Delaying -> RawImp -> (under : NF vars) ->
               Core (Term vars, Glued vars)
checkDelayAt rig elabinfo nest env fc d tm under = do
  (tm', gty) <- check rig (clearContHint elabinfo) nest env tm (Just (glueBack env under))
  ty <- getTerm gty
  pure (TDelay fc d ty tm', gnf env (TDelayed fc d.reason ty))

checkDelayDelayed : {vars : _} ->
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    {auto dl : Ref DLY DelayedElabs} ->
                    {auto e : Ref EST EState} ->
                    {auto s : Ref Syn SyntaxInfo} ->
                    {auto o : Ref ROpts REPLOpts} ->
                    RigCount -> ElabInfo ->
                    NestedNames vars -> Env Term vars ->
                    FC -> RawImp -> (expected : Glued vars) ->
                    Core (Term vars, Glued vars)
checkDelayDelayed rig elabinfo nest env fc tm expected = do
  defs <- get Ctxt
  expNF <- liftNbE (whnfView defs env !(getNF expected))
  case expNF of
    NDelayed _ r under => checkDelayAt rig elabinfo nest env fc (MkDelaying r InSource) tm under
    _ => throw (GenericMsg fc "Can't infer delay type")

export
checkDelay : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto o : Ref ROpts REPLOpts} ->
             RigCount -> ElabInfo ->
             NestedNames vars -> Env Term vars ->
             FC -> RawImp -> Maybe (Glued vars) ->
             Core (Term vars, Glued vars)
checkDelay rig elabinfo nest env fc tm mexpected = do
  expected <- maybe (do nm <- genName (known KdelayTy)
                        u <- uniVar
                        ty <- metaVar fc erased env nm (TType fc u)
                        pure (gnf env ty))
                    pure mexpected
  let solvemode = if onLHS (elabMode elabinfo) then inLHS else inTerm
  ust0 <- get UST
  unless (IntMap.isEmpty (constraints ust0)) $ solveConstraints solvemode Normal
  delayOnFailure fc rig env expected delayError LazyDelay
    (\dl, _, exp => checkDelayDelayed {dl} rig elabinfo nest env fc tm exp)
  where
    delayError : Error -> Bool
    delayError (GenericMsg loc "Can't infer delay type") = loc == fc
    delayError _ = False

export
checkForce : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto o : Ref ROpts REPLOpts} ->
             RigCount -> ElabInfo ->
             NestedNames vars -> Env Term vars ->
             FC -> RawImp -> Maybe (Glued vars) ->
             Core (Term vars, Glued vars)
checkForce rig elabinfo nest env fc tm exp = do
  let infoClean = clearContHint elabinfo
  expf <- traverseOpt (\gty => glueBack env . NDelayed fc LUnknown <$> getNF gty) exp
  let expected = case tm of { IVar {} => Nothing; _ => expf }
  (tm', gty) <- check rig infoClean nest env tm expected
  defs <- get Ctxt
  gtyNF <- liftNbE (whnfView defs env !(getNF gty))
  case (tm', gtyNF) of
    (TDelay _ (MkDelaying LUnknown ByElaborator) _ _, _) =>
      throw (GenericMsg fc "Forcing a non-delayed type")
    (_, NDelayed _ r expnf) =>
      checkExp rig infoClean env fc (TForce fc r tm') (glueBack env expnf) exp
    _ => throw (GenericMsg fc "Forcing a non-delayed type")
