-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Rewrite

import Core.Context
import Core.Env
import Core.Normalise
import Core.Unify
import Core.Value

import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.TTImp

import Libraries.Data.List.SizeOf

%default covering

-- The lemma a rewrite applies is always the default one.
findRewriteLemma : {auto c : Ref Ctxt Defs} -> FC -> Core Name
findRewriteLemma loc = case !getRewrite of
  Nothing => throw (GenericMsg loc "No rewrite lemma defined")
  Just n => pure n

getRewriteTerms : {vars : _} ->
                  {auto c : Ref Ctxt Defs} ->
                  Defs -> NF vars -> Error ->
                  Core (NF vars, NF vars)
getRewriteTerms defs (NTCon _ eq _ args) err = do
  True <- isEqualTy eq | False => throw err
  let (_ :: lhs :: _ :: lhsty :: _) = reverse (map snd args)
        | _ => throw err
  pure (!(evalClosure defs lhs), !(evalClosure defs lhsty))
getRewriteTerms _ _ err = throw err

rewriteErr : Error -> Bool
rewriteErr err = case innermost err of
  NotRewriteRule {} => True
  RewriteNoChange {} => True
  _ => False

record Lemma vars where
  constructor MkLemma
  ||| The name of the rewriting lemma
  name   : Name
  ||| The predicate (\ v => lhs === rhs) to pass to it
  pred   : Term vars
  ||| The type ((v : ?) -> Type) of the predicate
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
  (lt, lty) <- getRewriteTerms defs tynf (NotRewriteRule loc env rulety)
  lemn <- findRewriteLemma loc
  -- Evaluated again, since a delay may have solved metavariables in it.
  expnf <- nf defs env expected
  rwexp_sc <- replace defs env lt (Ref loc Bound parg) expnf
  ltyTm <- quoteType defs env lty
  let pred = Bind loc parg (Lam loc top Explicit ltyTm)
               (refsToLocals (Add parg parg None) rwexp_sc)
      predty = Bind loc parg (Pi loc top Explicit ltyTm) (TType loc (MN (known Ktop) 0))
  -- A rewrite that leaves the expected type as it was did nothing.
  when !(convert defs env rwexp_sc expected) $
    throw (RewriteNoChange loc env rulety expected)
  pure (MkLemma lemn pred predty)

-- The elaborator of a rewrite, given the cell of delayed elaborators and
-- the expected type, which a retry evaluates again (see delayOnFailure). It
-- is a function of its own rather than the body of a lambda in
-- checkRewrite: a local definition is applied to everything its parent
-- binds, so one used in the lambda would capture checkRewrite's cell.
checkRewriteDelayed : {vars : _} ->
                      {auto c : Ref Ctxt Defs} ->
                      {auto u : Ref UST UState} ->
                      {auto dl : Ref DLY DelayedElabs} ->
                      {auto e : Ref EST EState} ->
                      {auto s : Ref Syn SyntaxInfo} ->
                      RigCount -> ElabInfo ->
                      NestedNames vars -> Env Term vars ->
                      FC -> RawImp -> RawImp ->
                      (expected : Glued vars) ->
                      Core (Term vars, Glued vars)
checkRewriteDelayed rigc elabinfo nest env ifc rule tm expected = do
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
  -- An application, rather than the term built by hand, puts the implicits of
  -- the lemma in the right place.
  (rwtm, _) <-
    inScope {n = pname} vfc (pbind :: env) $
      inScope {n = rname} vfc env' $
        check rigc infoClean (weakenNs offset nest) env'
          (apply (IVar vfc lemma.name) [IVar vfc pname, IVar vfc rname, tm])
          (Just (gnfTail Refl offset env' expTy))
  pure (Bind vfc pname pbind (Bind vfc rname rbind rwtm), gnf env expTy)

export
checkRewrite : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto e : Ref EST EState} ->
               {auto s : Ref Syn SyntaxInfo} ->
               RigCount -> ElabInfo ->
               NestedNames vars -> Env Term vars ->
               FC -> RawImp -> RawImp -> Maybe (Glued vars) ->
               Core (Term vars, Glued vars)
checkRewrite _ _ _ _ fc _ _ Nothing =
  throw (GenericMsg fc "Can't infer a type for rewrite")
checkRewrite rigc elabinfo nest env ifc rule tm (Just expected) =
  delayOnFailure ifc rigc env expected rewriteErr Rewrite $ \dl, _, exp =>
    checkRewriteDelayed {dl} rigc elabinfo nest env ifc rule tm exp
