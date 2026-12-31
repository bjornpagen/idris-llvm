-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Term

import Libraries.Data.UserNameMap

import Core.Context
import Core.Env
import Core.Normalise
import Core.UnifyState
import Core.Value

import Idris.Syntax

import TTImp.Elab.Ambiguity
import TTImp.Elab.App
import TTImp.Elab.As
import TTImp.Elab.Binders
import TTImp.Elab.Case
import TTImp.Elab.Check
import TTImp.Elab.Dot
import TTImp.Elab.Hole
import TTImp.Elab.ImplicitBind
import TTImp.Elab.Lazy
import TTImp.Elab.Local
import TTImp.Elab.Quote
import TTImp.Elab.RunElab
import TTImp.Elab.Record
import TTImp.Elab.Rewrite
import TTImp.TTImp

%default covering

-- If the expected type has an implicit pi, elaborate with leading
-- implicit lambdas if they aren't there already.
insertImpLam : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {vars : _} ->
               Env Term vars ->
               (term : RawImp) -> (expected : Maybe (Glued vars)) ->
               Core RawImp
insertImpLam env tm (Just ty) = do
  Just result <- written ty | Nothing => bindLamNF !(getNF ty)
  pure result
  where
    -- The supplied lambda can discharge only a Pi of its own kind.
    missing : RawImp -> FC -> PiInfo t -> Maybe (PiInfo RawImp)
    missing _ _ Explicit = Nothing
    missing (ILam _ _ Implicit _ _ _) _ Implicit = Nothing
    missing (ILam _ _ AutoImplicit _ _ _) _ AutoImplicit = Nothing
    missing (ILam _ _ (DefImplicit _) _ _ _) _ (DefImplicit _) = Nothing
    missing _ _ Implicit = Just Implicit
    missing _ _ AutoImplicit = Just AutoImplicit
    missing _ fc (DefImplicit _) = Just (DefImplicit (Implicit fc False))

    wrap : FC -> RigCount -> PiInfo RawImp -> Name -> RawImp -> RawImp
    wrap fc q info n body = ILam fc q info (Just n) (Implicit fc False) body

    bindLamTerm : {0 vs : Scope} -> Term vs -> Core (Maybe RawImp)
    bindLamTerm (Bind fc n (Pi _ q p _) sc) = do
      let Just info = missing tm fc p | Nothing => pure (Just tm)
      n' <- genVarName !(rootIdent n)
      Just sc' <- bindLamTerm sc | Nothing => pure Nothing
      pure (Just (wrap fc q info n' sc'))
    bindLamTerm exp = case getFn exp of
      Ref _ Func _ => pure Nothing -- might still be implicit
      TForce {}    => pure Nothing
      Meta {}      => pure Nothing -- might be solved
      Bind _ _ (Lam {}) _ => pure Nothing
      Bind _ _ (Let {}) _ => pure Nothing
      _ => pure (Just tm)

    bindLamNF : NF vars -> Core RawImp
    bindLamNF (NBind fc n (Pi _ q p _) sc) = do
      let Just info = missing tm fc p | Nothing => pure tm
      n' <- genVarName !(rootIdent n)
      sctm <- applyScope !(get Ctxt) sc (toClosure defaultOpts env (Ref fc Bound n'))
      pure (wrap fc q info n' !(bindLamNF sctm))
    bindLamNF _ = pure tm

    -- The head and Pi binders are unchanged by a scope shift. An applied
    -- closed Pi would open as a let, which needs the original glued value.
    written : Glued vars -> Core (Maybe RawImp)
    written (GlueTerm _ _ raw) = bindLamTerm raw
    written (GlueClosed _ (_ :: _) (Bind _ _ (Pi {}) _)) = pure Nothing
    written (GlueClosed _ _ t) = bindLamTerm t
    written (GlueType {}) = pure (Just tm)
    written (GlueErased {}) = pure (Just tm)
    written (GlueNF {}) = pure Nothing
    written (GlueClosure {}) = pure Nothing
insertImpLam _ tm Nothing = pure tm

-- The hole a wildcard stands as: a fresh unknown of the expected type, or,
-- where none is expected, of a fresh type. Its name, the hole and its type,
-- as a term and glued.
wildcardHole : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               RigCount -> Env Term vars -> FC -> Maybe (Glued vars) ->
               Core (MetaId, Name, Term vars, Term vars, Glued vars)
wildcardHole rig env fc (Just gexpty) = do
  nm <- genName (known K_)
  expty <- getTerm gexpty
  (mid, metaval) <- metaVarWithId fc rig env nm expty
  pure (mid, nm, metaval, expty, gexpty)
wildcardHole rig env fc Nothing = do
  nmty <- genName (known Kimplicit_type)
  u <- uniVar
  ty <- metaVar fc erased env nmty (TType fc u)
  nm <- genName (known K_)
  (mid, metaval) <- metaVarWithId fc rig env nm ty
  pure (mid, nm, metaval, ty, gnf env ty)

-- A type as a search's goal, with no `let` of its own: what the search finds
-- goes under the goal's `let`s, into the program, and a hint's argument
-- cannot name their variables. A type written without one stays as written.
getGoal : {vars : _} -> {auto c : Ref Ctxt Defs} ->
          Env Term vars -> Glued vars -> Core (Term vars)
getGoal env ty = do
  let True = isFromTerm ty | False => cleared
  tm <- getTerm ty
  if opensLet tm then cleared else pure tm
  where
    cleared : Core (Term vars)
    cleared = quoteCleared !(get Ctxt) env !(getNF ty)

    opensLet : {0 vs : Scope} -> Term vs -> Bool
    opensLet (Bind _ _ (Let {}) _) = True
    opensLet (Bind _ _ (Pi {}) sc) = opensLet sc
    opensLet _ = False

checkTerm : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {auto e : Ref EST EState} ->
            {auto s : Ref Syn SyntaxInfo} ->
            RigCount -> ElabInfo ->
            NestedNames vars -> Env Term vars -> RawImp -> Maybe (Glued vars) ->
            Core (Term vars, Glued vars)
checkTerm rig elabinfo nest env (IVar fc n) exp =
  -- It may actually turn out to be an application, if the expected
  -- type is expecting an implicit argument, so check it as an
  -- application with no arguments
  checkApp rig elabinfo nest env fc (IVar fc n) [] [] [] exp
checkTerm rig elabinfo nest env (IPi fc r p Nothing argTy retTy) exp = do
  n <- genVarName $ case p of
         Explicit       => known Karg
         Implicit       => known KimpArg
         AutoImplicit   => known KconArg
         DefImplicit _  => known KdefArg
  checkPi rig elabinfo nest env fc r p n argTy retTy exp
checkTerm rig elabinfo nest env (IPi fc r p (Just (UN Underscore)) argTy retTy) exp =
  checkTerm rig elabinfo nest env (IPi fc r p Nothing argTy retTy) exp
checkTerm rig elabinfo nest env (IPi fc r p (Just n) argTy retTy) exp =
  checkPi rig elabinfo nest env fc r p n argTy retTy exp
checkTerm rig elabinfo nest env (ILam fc r p (Just n) argTy scope) exp =
  checkLambda rig elabinfo nest env fc r p n argTy scope exp
checkTerm rig elabinfo nest env (ILam fc r p Nothing argTy scope) exp = do
  n <- genVarName (known K_)
  checkLambda rig elabinfo nest env fc r p n argTy scope exp
checkTerm rig elabinfo nest env (ILet fc lhsFC r n nTy nVal scope) exp =
  checkLet rig elabinfo nest env fc lhsFC r n nTy nVal scope exp
checkTerm rig elabinfo nest env (ICase fc opts scr scrty alts) exp =
  checkCase rig elabinfo nest env fc opts scr scrty alts exp
checkTerm rig elabinfo nest env (ILocal fc nested scope) exp =
  checkLocal rig elabinfo nest env fc nested scope exp
checkTerm rig elabinfo nest env (ICaseLocal fc uname iname args scope) exp =
  checkCaseLocal rig elabinfo nest env fc uname iname args scope exp
checkTerm rig elabinfo nest env (IUpdate fc upds rec) exp =
  checkUpdate rig elabinfo nest env fc upds rec exp
checkTerm rig elabinfo nest env (IApp fc fn arg) exp =
  checkApp rig elabinfo nest env fc fn [arg] [] [] exp
checkTerm rig elabinfo nest env (IAutoApp fc fn arg) exp =
  checkApp rig elabinfo nest env fc fn [] [arg] [] exp
checkTerm _ _ _ _ (IWithApp fc _ _) _ =
  throw (GenericMsg fc "with application not implemented yet")
checkTerm rig elabinfo nest env (INamedApp fc fn nm arg) exp =
  checkApp rig elabinfo nest env fc fn [] [] [(nm, arg)] exp
checkTerm rig _ nest env (ISearch fc) (Just gexpty) = do
  est <- get EST
  nm <- genName (known Ksearch)
  expty <- getGoal env gexpty
  sval <- searchVar fc rig (Resolved est.defining) env nest nm expty
  pure (sval, gexpty)
checkTerm rig _ nest env (ISearch fc) Nothing = do
  est <- get EST
  nmty <- genName (known KsearchTy)
  u <- uniVar
  ty <- metaVar fc erased env nmty (TType fc u)
  nm <- genName (known Ksearch)
  sval <- searchVar fc rig (Resolved est.defining) env nest nm ty
  pure (sval, gnf env ty)
checkTerm rig elabinfo nest env (IAlternative fc uniq alts) exp =
  checkAlternative rig elabinfo nest env fc uniq alts exp
checkTerm rig elabinfo nest env (ITypeOrValue fc ovl) exp =
  checkTypeOrValue rig elabinfo nest env fc ovl exp
checkTerm rig elabinfo nest env (IRewrite fc rule tm) exp =
  checkRewrite rig elabinfo nest env fc rule tm exp
checkTerm rig elabinfo nest env (ICoerced _ tm) exp =
  checkTerm rig elabinfo nest env tm exp
checkTerm rig elabinfo nest env (IBindHere fc binder sc) exp =
  checkBindHere rig elabinfo nest env fc binder sc exp
checkTerm rig elabinfo nest env (IBindVar fc n) exp =
  checkBindVar rig elabinfo nest env fc n exp
checkTerm rig elabinfo nest env (IAs fc nameFC side n_in tm) exp =
  checkAs rig elabinfo nest env fc nameFC side n_in tm exp
checkTerm rig elabinfo nest env (IMustUnify fc reason tm) exp =
  checkDot rig (clearContHint elabinfo) nest env fc reason tm exp
checkTerm rig elabinfo nest env (IDelayed fc r tm) exp =
  checkDelayed rig elabinfo nest env fc r tm exp
checkTerm rig elabinfo nest env (IDelay fc tm) exp =
  checkDelay rig elabinfo nest env fc tm exp
checkTerm rig elabinfo nest env (IForce fc tm) exp =
  checkForce rig elabinfo nest env fc tm exp
checkTerm rig elabinfo nest env (IQuote fc tm) exp =
  checkQuote rig (clearContHint elabinfo) nest env fc tm exp
checkTerm rig elabinfo nest env (IRunElab fc tm) exp =
  checkRunElab rig elabinfo nest env fc tm exp
checkTerm rig elabinfo nest env (IQuoteName fc n) exp =
  checkQuoteName rig (clearContHint elabinfo) nest env fc n exp
checkTerm rig elabinfo nest env (IQuoteDecl fc ds) exp =
  checkQuoteDecl rig (clearContHint elabinfo) nest env fc ds exp
checkTerm _ _ _ _ (IUnquote fc _) _ =
  throw (GenericMsg fc "Can't escape outside a quoted term")
checkTerm rig elabinfo _ env (IPrimVal fc c) exp =
  checkExp rig elabinfo env fc (PrimVal fc c) (gnf env (primValType fc c)) exp
checkTerm rig elabinfo _ env (IType fc) exp = do
  u <- uniVar
  checkExp rig elabinfo env fc (TType fc u) (gType fc u) exp
checkTerm rig elabinfo nest env (IHole fc str) exp =
  checkHole rig (clearContHint elabinfo) nest env fc (Basic str) exp
checkTerm rig elabinfo nest env (IUnifyLog _ _ tm) exp =
  check rig elabinfo nest env tm exp
checkTerm rig elabinfo _ env (Implicit fc b) exp = do
  (mid, nm, metaval, ty, gty) <- wildcardHole rig env fc exp
  -- A wildcard that asks to be bound if unsolved, named by an
  -- as-pattern or not, is two things: a name for whatever it matches,
  -- bound if unification leaves it unsolved, as an explicitly given
  -- argument; and an argument left to unification, as an implicit a
  -- pattern leaves out is.
  when (b && allowsBindIfUnsolved elabinfo) $ do
    update EST (leftToUnification (elabMode elabinfo) nm)
    addBindIfUnsolved mid nm fc rig Explicit env metaval ty
  pure (metaval, gty)
checkTerm rig elabinfo nest env (IWithUnambigNames fc ns rhs) exp = do
  est <- get EST
  rns <- resolveNames fc ns
  put EST ({ unambiguousNames := mergeLeft rns est.unambiguousNames } est)
  result <- check rig elabinfo nest env rhs exp
  update EST { unambiguousNames := est.unambiguousNames }
  pure result
  where
    resolveNames : FC -> List (FC, Name) -> Core (UserNameMap (Name, Int, GlobalDef))
    resolveNames _ [] = pure empty
    resolveNames loc ((nfc, n) :: rest) = case userNameRoot n of
      -- The parser writes a user's name here; a name that is no user's
      -- is refused.
      Nothing => throw (GenericMsg nfc ("A name made unambiguous by `with` is a name written by a user, which " ++ show n ++ " is not"))
      Just nRoot => do
        -- this will always be a global name
        -- so we lookup only among the globals
        ctxt <- get Ctxt
        rns <- lookupCtxtName n (gamma ctxt)
        case rns of
          [rn] => insert nRoot rn <$> resolveNames loc rest
          many => ambiguousName loc n (map fst many)

-- Declared in TTImp.Elab.Check
-- If we've just inserted an implicit coercion (in practice, that's either
-- a force or delay) then check the term with any further insertions
TTImp.Elab.Check.check rigc elabinfo nest env (ICoerced _ tm) exp =
  checkImp rigc elabinfo nest env tm exp
-- Don't add implicits/coercions on local blocks or record updates
TTImp.Elab.Check.check rigc elabinfo nest env tm@(ILet {}) exp =
  checkImp rigc elabinfo nest env tm exp
TTImp.Elab.Check.check rigc elabinfo nest env tm@(ILocal {}) exp =
  checkImp rigc elabinfo nest env tm exp
TTImp.Elab.Check.check rigc elabinfo nest env tm@(IUpdate {}) exp =
  checkImp rigc elabinfo nest env tm exp
TTImp.Elab.Check.check rigc elabinfo nest env tm_in exp = do
  tm <- expandAmbigName (elabMode elabinfo) nest env tm_in [] tm_in exp
  case elabMode elabinfo of
    -- Don't expand implicit lambda on lhs
    InLHS _ => checkImp rigc elabinfo nest env tm exp
    _ => do
      tm' <- insertImpLam env tm exp
      checkImp rigc elabinfo nest env tm' exp

-- As above, but doesn't add any implicit lambdas, forces, delays, etc
TTImp.Elab.Check.checkImp rigc elabinfo nest env tm exp = do
  res <- checkTerm rigc elabinfo nest env tm exp
  -- LHS arguments can't infer their own type - they need to be inferred
  -- from some other argument. This is to prevent arguments being not
  -- polymorphic enough. So, here, add the constraint to be checked later.
  -- Its own type is evaluated only where the expected one is unknown.
  when (onLHS (elabMode elabinfo)) $ do
    let Just expty = exp | Nothing => pure ()
    x@(NApp _ (NMeta {}) _) <- getNF expty | _ => pure ()
    y <- getNF (snd res)
    update UST { polyConstraints $= (MkPolyConstraint (getFC tm) env (fst res) x y ::) }
  pure res
