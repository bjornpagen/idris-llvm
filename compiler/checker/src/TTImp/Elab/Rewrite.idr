-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Rewrite

import Core.Env
import Core.Normalise
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.TTImp

import Libraries.Data.List.SizeOf

%default covering

findRewriteLemma : {auto c : Ref Ctxt Defs} -> FC -> (rulety : Term vars) -> Core Name
findRewriteLemma loc _ = case !getRewrite of
  Nothing => throw (GenericMsg loc "No rewrite lemma defined")
  Just n => pure n

getRewriteTerms : {vars : _} ->
                  {auto c : Ref Ctxt Defs} ->
                  FC -> Defs -> Env Term vars -> NF vars -> Error ->
                  Core (NF vars, NF vars, NF vars)
getRewriteTerms _ defs env tyRaw err = do
  ty <- liftNbE (whnfView defs env tyRaw)
  case ty of
    NTCon _ eq _ args =>
      if !(isEqualTy eq)
        then case reverse (map snd args) of
               (rhs :: lhs :: _ :: lhsty :: _) =>
                 pure (!(evalClosure defs lhs), !(evalClosure defs rhs), !(evalClosure defs lhsty))
               _ => throw err
        else throw err
    _ => throw err

rewriteErr : Error -> Bool
rewriteErr err = case innermost err of
  NotRewriteRule {} => True
  RewriteNoChange {} => True
  _ => False

record Lemma vars where
  constructor MkLemma
  name   : Name
  pred   : Term vars
  predTy : Term vars

elabRewrite : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> Env Term vars ->
              (expected : Term vars) ->
              (rulety : Term vars) ->
              Core (Lemma vars)
elabRewrite loc env expected rulety = do
  defs <- get Ctxt
  parg <- genVarName (known Krwarg)
  tynf <- nf defs env rulety
  (lt, _, lty) <- getRewriteTerms loc defs env tynf (NotRewriteRule loc env rulety)
  lemn <- findRewriteLemma loc rulety
  expnf <- nf defs env expected
  rwexp_sc <- replace defs env lt (Ref loc Bound parg) expnf
  ltyTm <- quoteType defs env lty
  let pred = Bind loc parg (Lam loc top Explicit ltyTm)
               (refsToLocals (Add parg parg None) rwexp_sc)
      predty = Bind loc parg (Pi loc top Explicit ltyTm) (TType loc (MN (known Ktop) 0))
  when !(convert defs env rwexp_sc expected) $
    throw (RewriteNoChange loc env rulety expected)
  pure (MkLemma lemn pred predty)

checkRewriteDelayed : {vars : _} ->
                      {auto c : Ref Ctxt Defs} ->
                      {auto u : Ref UST UState} ->
                      {auto dl : Ref DLY DelayedElabs} ->
                      {auto e : Ref EST EState} ->
                      {auto s : Ref Syn SyntaxInfo} ->
                      {auto o : Ref ROpts REPLOpts} ->
                      RigCount -> ElabInfo ->
                      NestedNames vars -> Env Term vars ->
                      FC -> RawImp -> RawImp ->
                      (delayed : Bool) -> (expected : Glued vars) ->
                      Core (Term vars, Glued vars)
checkRewriteDelayed rigc elabinfo nest env ifc rule tm _ expected = do
  let vfc = virtualiseFC ifc
      infoClean = clearContHint elabinfo
  constart <- getNextMetaCtxt
  (rulev, grulet) <- check erased infoClean nest env rule Nothing
  solveConstraintsAfter constart inTerm Normal
  rulet <- getTerm grulet
  expTy <- getTerm expected
  lemma <- elabRewrite vfc env expTy rulet
  rname <- genVarName (known K_)
  pname <- genVarName (known K_)
  let pbind = Let vfc erased lemma.pred lemma.predTy
      rbind = Let vfc erased (weaken rulev) (weaken rulet)
      env'  = rbind :: pbind :: env
      offset = mkSizeOf [rname, pname]
      nest' = if isNil (names nest) then MkNested [] else weakenNs offset nest
  -- Zero-churn nested `inScope`: 0 `newRef EST` allocations, 0 closure wrappers.
  expScope <- weakenGlued offset env' expected
  (rwtm, _) <-
    inScope vfc (pbind :: env) $
      inScope vfc env' $
        check rigc infoClean nest' env'
          (apply (IVar vfc lemma.name) [IVar vfc pname, IVar vfc rname, tm])
          (Just expScope)
  pure (Bind vfc pname pbind (Bind vfc rname rbind rwtm), gnf env expTy)

export
checkRewrite : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto e : Ref EST EState} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               RigCount -> ElabInfo ->
               NestedNames vars -> Env Term vars ->
               FC -> RawImp -> RawImp -> Maybe (Glued vars) ->
               Core (Term vars, Glued vars)
checkRewrite _ _ _ _ fc _ _ Nothing =
  throw (GenericMsg fc "Can't infer a type for rewrite")
checkRewrite rigc elabinfo nest env ifc rule tm (Just expected) =
  delayOnFailure ifc rigc env expected rewriteErr Rewrite $ \dl, delayed, exp =>
    checkRewriteDelayed {dl} rigc elabinfo nest env ifc rule tm delayed exp
