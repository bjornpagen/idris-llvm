-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab.App

import Core.Case.CaseTree
import Core.Env
import Core.GetType
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.Elab.Dot
import TTImp.TTImp

import Data.DPair
import Data.List
import Data.Maybe

import Libraries.Data.List.Extra
import Libraries.Data.NatSet
import Libraries.Data.VarSet
import Libraries.Data.WithDefault

%default covering

checkVisibleNS : {auto c : Ref Ctxt Defs} ->
                 FC -> Name -> Visibility -> Core ()
checkVisibleNS fc (NS ns x) vis
    = if !(isVisible ns)
         then if visibleInAny (!getNS :: !getNestedNS) (NS ns x) vis
                 then pure ()
                 else throw $ InvisibleName fc (NS ns x) Nothing
         else throw $ InvisibleName fc (NS ns x) (Just ns)
checkVisibleNS _ _ _ = pure ()

-- Get the type of a variable, assuming we haven't found it in the nested
-- names. Look in the Env first, then the global context.
getNameType : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto e : Ref EST (EState vars)} ->
              ElabMode ->
              RigCount -> Env Term vars ->
              FC -> Name ->
              Core (Term vars, Glued vars)
getNameType elabMode rigc env fc x
    = case defined x env of
           Just (MkIsDefined rigb lv) =>
              do rigSafe rigb rigc
                 let binder = getBinder lv env
                 let bty = binderType binder
                 when (isLinear rigb) $ update EST { linearUsed $= VarSet.insert (MkVar lv) }
                 pure (Local fc (Just (isLet binder)) _ lv, gnf env bty)
           Nothing =>
              do defs <- get Ctxt
                 [(pname, i, def)] <- lookupCtxtName x (gamma defs)
                      | ns => ambiguousName fc x (map fst ns)
                 checkVisibleNS fc (fullname def) (collapseDefault $ visibility def)
                 when (not $ onLHS elabMode) $
                   checkDeprecation fc def
                 rigSafe (multiplicity def) rigc
                 let nt = getDefNameType def
                 pure (Ref fc nt (Resolved i), gnfClosed env def.type)
  where
    rigSafe : RigCount -> RigCount -> Core ()
    rigSafe lhs rhs = when (lhs < rhs) $
                        do throw (LinearMisuse fc !(getFullName x) lhs rhs)

    checkDeprecation : FC -> GlobalDef -> Core ()
    checkDeprecation fc gdef =
      do when (Deprecate `elem` gdef.flags) $
           recordWarning $
             Deprecated fc
               "\{show gdef.fullname} is deprecated and will be removed in a future version."
               (Just (fc, gdef.fullname))

-- Get the type of a variable, looking it up in the nested names first.
getVarType : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto e : Ref EST (EState vars)} ->
             ElabMode ->
             RigCount -> NestedNames vars -> Env Term vars ->
             FC -> Name ->
             Core (Term vars, Glued vars)
getVarType elabMode rigc nest env fc x
    = case lookup x (names nest) of
           Nothing => getNameType elabMode rigc env fc x
           Just (nestn, _, tmf) =>
              do defs <- get Ctxt
                 let n' = fromMaybe x nestn
                 case !(lookupCtxtExact n' (gamma defs)) of
                      Nothing => throw (UndefinedName fc n')
                      Just ndef =>
                         let nt = getDefNameType ndef
                             tm = tmf fc nt in
                             do let ty = ndef.type
                                let gty = gnfClosedWith env (getArgs tm) ty
                                checkVisibleNS fc (fullname ndef) (collapseDefault $ visibility ndef)
                                logGlue "elab" 5 ("Type of " ++ show n') gty
                                logTerm "elab" 5 ("Expands to") tm
                                pure (tm, gty)

export
findNamed : Name -> List (Name, a) -> Maybe ((Name, a), List (Name, a))
findNamed n = findAndDeleteBy $ (== n) . fst

export
findBindAllExpPattern : List (Name, a) -> Maybe a
findBindAllExpPattern = lookup (UN Underscore)

isImplicitAs : RawImp -> Bool
isImplicitAs (IAs _ _ UseLeft _ (Implicit {})) = True
isImplicitAs _ = False

isBindAllExpPattern : Name -> Bool
isBindAllExpPattern (UN Underscore) = True
isBindAllExpPattern _ = False

-- Defer elaborating anything which will be easier given a known target
-- type (ambiguity, cases, etc)
needsDelayExpr : {auto c : Ref Ctxt Defs} ->
                 (knownRet : Bool) -> RawImp ->
                 Core Bool
needsDelayExpr False _ = pure False
needsDelayExpr True (IVar fc n)
    = do defs <- get Ctxt
         pure $ case !(lookupCtxtName n (gamma defs)) of
                     (_ :: _ :: _) => True
                     _ => False
needsDelayExpr True (IApp _ f _) = needsDelayExpr True f
needsDelayExpr True (IAutoApp _ f _) = needsDelayExpr True f
needsDelayExpr True (INamedApp _ f _ _) = needsDelayExpr True f
needsDelayExpr True (ILam {}) = pure True
needsDelayExpr True (ICase {}) = pure True
needsDelayExpr True (ILocal {}) = pure True
needsDelayExpr True (IUpdate {}) = pure True
needsDelayExpr True (IAlternative {}) = pure True
needsDelayExpr True (ITypeOrValue {}) = pure True
needsDelayExpr True (ISearch {}) = pure True
needsDelayExpr True (IRewrite {}) = pure True
needsDelayExpr True _ = pure False

-- On the LHS, for any concrete thing, we need to make sure we know
-- its type before we proceed so that we can reject it if the type turns
-- out to be polymorphic
needsDelayLHS : RawImp -> Bool
needsDelayLHS (IVar {}) = True
needsDelayLHS (IApp _ f _) = needsDelayLHS f
needsDelayLHS (IAutoApp _ f _) = needsDelayLHS f
needsDelayLHS (INamedApp _ f _ _) = needsDelayLHS f
needsDelayLHS (IAlternative {}) = True
needsDelayLHS (ITypeOrValue {}) = True
needsDelayLHS (IAs _ _ _ _ t) = needsDelayLHS t
needsDelayLHS (ISearch {}) = True
needsDelayLHS (IPrimVal {}) = True
needsDelayLHS (IType _) = True
needsDelayLHS (IWithUnambigNames _ _ t) = needsDelayLHS t
needsDelayLHS _ = False

needsDelay : {auto c : Ref Ctxt Defs} ->
             ElabMode ->
             (knownRet : Bool) -> RawImp ->
             Core Bool
needsDelay (InLHS _) _ tm = pure (needsDelayLHS tm)
needsDelay _ kr tm = needsDelayExpr kr tm

checkValidPattern : {vars : Scope} ->
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    {auto e : Ref EST (EState vars)} ->
                    ElabMode -> RigCount -> Env Term vars -> FC ->
                    (Term vars, Glued vars) ->
                    Core (Term vars, Glued vars)
checkValidPattern (InLHS _) rig env fc (tm, ty)
    = do log "elab.app.lhs" 50 $ "Checking that " ++ show tm ++ " is a valid pattern"
         case tm of
              Bind _ _ (Lam {}) _ => registerDot rig env fc NotConstructor tm ty
              _ => pure (tm, ty)
checkValidPattern _ _ _ _ res = pure res

-- Erased witness that a `PiInfo` is implicit (`Explicit` is unrepresentable
-- in helpers indexed by `ImplicitPi`).
data ImplicitPi : PiInfo t -> Type where
  IsImp  : ImplicitPi Implicit
  IsAuto : ImplicitPi AutoImplicit
  IsDef  : ImplicitPi (DefImplicit aval)

-- Outcome at an implicit Pi binder when no arguments remain and an expected
-- type is present.
data ImplicitMatch = PlicityMatched | TryPreciseInf | SynthesizeImplicit

-- On the LHS and in transforms, omitted auto and default implicits become
-- implicit pattern metavariables rather than searching or using defaults.
metavarImp : ElabMode -> Bool
metavarImp (InLHS _) = True
metavarImp InTransform = True
metavarImp _ = False

-- Decide whether the expected type's leading Pi plicity lines up with the
-- implicit Pi binder, or whether `preciseInf` speculative fallback applies
-- (plain `Implicit` only).
matchExpectedImplicit : {vars : Scope} -> {auto c : Ref Ctxt Defs} ->
                        Defs -> Env Term vars -> Bool ->
                        (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                        NF vars -> Core ImplicitMatch
matchExpectedImplicit _ _ _ Implicit _ (NBind _ _ (Pi _ _ Implicit _) _)
    = pure PlicityMatched
matchExpectedImplicit _ _ precise Implicit _ _
    = pure (if precise then TryPreciseInf else SynthesizeImplicit)
matchExpectedImplicit _ _ _ AutoImplicit _ (NBind _ _ (Pi _ _ AutoImplicit _) _)
    = pure PlicityMatched
matchExpectedImplicit _ _ _ AutoImplicit _ _
    = pure SynthesizeImplicit
matchExpectedImplicit defs env _ (DefImplicit aval) _ (NBind _ _ (Pi _ _ (DefImplicit aval') _) _)
    = pure (if !(convert defs env aval aval') then PlicityMatched else SynthesizeImplicit)
matchExpectedImplicit _ _ _ (DefImplicit _) _ _
    = pure SynthesizeImplicit

mkImplicitMeta : {vars : Scope} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 {auto e : Ref EST (EState vars)} ->
                 ElabInfo -> Env Term vars -> FC -> Defs ->
                 PiInfo (Term vars) -> RigCount -> Term vars -> Name -> Closure vars ->
                 Core (Term vars)
mkImplicitMeta elabinfo env fc defs info argRig tm x aty
    = do nm <- genMVName x
         metaty <- quoteType defs env aty
         metaval <- metaVar fc argRig env nm metaty
         let left = update EST $
                      leftToUnification (elabMode elabinfo) nm .
                        addBindIfUnsolved nm (getLoc (getFn tm)) argRig info env metaval metaty
         case info of
              Implicit => when (bindingVars elabinfo) left
              _ => left
         pure metaval

-- Synthesize the argument term for an omitted implicit Pi binder.
mkImplicitArg : {vars : Scope} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {auto e : Ref EST (EState vars)} ->
                ElabInfo -> NestedNames vars -> Env Term vars ->
                FC -> Defs ->
                (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                RigCount -> Term vars -> Name -> Closure vars ->
                Core (Term vars)
mkImplicitArg elabinfo _ env fc defs Implicit _ argRig tm x aty
    = mkImplicitMeta elabinfo env fc defs Implicit argRig tm x aty
mkImplicitArg elabinfo nest env fc defs AutoImplicit _ argRig tm x aty
    -- on the LHS, just treat it as an implicit pattern variable.
    -- on the RHS, add a searchable hole
    = if metavarImp (elabMode elabinfo)
         then mkImplicitMeta elabinfo env fc defs AutoImplicit argRig tm x aty
         else do nm <- genMVName x
                 -- Normalise fully, but only if it's cheap enough.
                 -- We have to get the normal form eventually anyway, but
                 -- it might be too early to do it now if something is
                 -- blocking it and we're not yet ready to search.
                 metaty <- case !(quoteWithin 10 defs env aty) of
                                WithinDepth metaty => pure metaty
                                TooDeep => quoteCleared defs env aty
                 est <- get EST
                 searchVar fc argRig (Resolved (defining est)) env nest nm metaty
mkImplicitArg elabinfo _ env fc defs (DefImplicit arg) _ argRig tm x aty
    -- on the LHS, just treat it as an implicit pattern variable.
    -- on the RHS, use the default
    = if metavarImp (elabMode elabinfo)
         then mkImplicitMeta elabinfo env fc defs AutoImplicit argRig tm x aty
         else quoteCleared defs env arg

-- Complete an application once no explicit arguments remain.
-- Only non-user implicit `as` bindings added by the compiler are allowed
-- here; any user-supplied leftover is an error.
finishApp : {vars : Scope} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            RigCount -> ElabInfo -> Env Term vars -> FC -> Maybe (Glued vars) ->
            Term vars -> NF vars ->
            List RawImp -> List (Name, RawImp) ->
            Core (Term vars, Glued vars)
finishApp rig elabinfo env fc expty tm ty autoargs namedargs
    = do defs <- get Ctxt
         if all isImplicitAs (autoargs ++ map snd (filter (not . isBindAllExpPattern . fst) namedargs))
            then checkExp rig elabinfo env fc tm (glueBack defs env ty) expty
            else throw (InvalidArgs fc env (map (const (knownUN KAutoMark)) autoargs ++ map fst namedargs) tm)

-- An application whose argument was checked after the rest of it: the
-- argument is the solution of the hole that stood for it.
settleArg : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            RigCount -> ElabInfo -> Env Term vars -> FC -> (idx : Int) -> (metaval, argv : Term vars) ->
            (Term vars, Glued vars) -> Core (Term vars, Glued vars)
settleArg rig elabinfo env fc idx metaval argv (tm, gty)
    = do defs <- get Ctxt
         -- If we're on the LHS, reinstantiate it with 'argv' because it
         -- *may* have as patterns in it and we need to retain them.
         -- (As patterns are a bit of a hack but I don't yet see a
         -- better way that leads to good code...)
         logTerm "elab" 10 ("Solving " ++ show metaval ++ " with") argv
         ok <- solveIfUndefined env metaval argv
         -- If there's a constraint, make a constant, but otherwise
         -- just return the term as expected
         tm <- if not ok
                  then do res <- convert fc elabinfo env
                                             (gnf env metaval)
                                             (gnf env argv)
                          let Nothing = constraints res
                              | Just cs =>
                                      do tmty <- getTerm gty
                                         newConstant fc rig env tm tmty cs
                          ignore $ updateSolution env metaval argv
                          pure tm
                  else pure tm
         when (onLHS $ elabMode elabinfo) $
             -- reset hole and redo it with the unexpanded definition
             do updateDef (Resolved idx) (const (Just (Hole 0 (holeInit False))))
                ignore $ solveIfUndefined env metaval argv
         -- Mark for reduction when we finish elaborating
         updateDef (Resolved idx)
              (\def => case def of
                    (PMDef pminfo args body) =>
                       Just (PMDef ({alwaysReduce := True} pminfo) args body)
                    _ => Nothing
                    )
         removeHole idx
         pure (tm, gty)

parameters {vars : Scope}
           {auto c : Ref Ctxt Defs}
           {auto u : Ref UST UState}
           {auto dl : Ref DLY DelayedElabs}
           {auto e : Ref EST (EState vars)}
           {auto s : Ref Syn SyntaxInfo}
           {auto o : Ref ROpts REPLOpts}
           (rig : RigCount)
           (elabinfo : ElabInfo)
           (nest : NestedNames vars)
           (env : Env Term vars)
           (fc : FC)
           (expty : Maybe (Glued vars))
  mutual
    makeImplicit : (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                   RigCount -> (fntm : Term vars) ->
                   Name -> Closure vars -> ScopeClosure vars ->
                   (expargs : List RawImp) ->
                   (autoargs : List RawImp) ->
                   (namedargs : List (Name, RawImp)) ->
                   (knownret : Bool) ->
                   Core (Term vars, Glued vars)
    makeImplicit pinfo prf argRig tm x aty sc expargs autoargs namedargs kr
        = do defs <- get Ctxt
             argtm <- mkImplicitArg elabinfo nest env fc defs pinfo prf argRig tm x aty
             fnty <- applyScope defs sc (toClosure defaultOpts env argtm)
             checkAppWith (App fc tm argtm) fnty expargs autoargs namedargs kr

    -- Handle an implicit Pi binder (`Implicit`, `AutoImplicit`, or `DefImplicit`).
    -- If no arguments remain and an expected type is present, stop when plicities
    -- line up; otherwise consume a matching named argument or synthesize the implicit.
    checkImplicitApp : (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                       RigCount -> (fntm : Term vars) -> (fnty : NF vars) ->
                       Name -> Closure vars -> ScopeClosure vars ->
                       (expargs : List RawImp) ->
                       (autoargs : List RawImp) ->
                       (namedargs : List (Name, RawImp)) ->
                       (knownret : Bool) ->
                       Core (Term vars, Glued vars)
    checkImplicitApp pinfo prf argRig tm ty x aty sc [] [] [] kr
        = case expty of
               Just expty_in =>
                 do exptyNF <- getNF expty_in
                    defs <- get Ctxt
                    case !(matchExpectedImplicit defs env (preciseInf elabinfo) pinfo prf exptyNF) of
                         PlicityMatched =>
                           checkExp rig elabinfo env fc tm (glueBack defs env ty) expty
                         TryPreciseInf =>
                           -- in 'preciseInf' mode blunder on anyway, and hope
                           -- that we can resolve the implicits
                           recover [dl, e]
                             (checkExp rig elabinfo env fc tm (glueBack defs env ty) expty)
                             (\_ => makeImplicit pinfo prf argRig tm x aty sc [] [] [] kr)
                         SynthesizeImplicit =>
                           makeImplicit pinfo prf argRig tm x aty sc [] [] [] kr
               Nothing =>
                 makeImplicit pinfo prf argRig tm x aty sc [] [] [] kr
    checkImplicitApp pinfo prf argRig tm _ x aty sc expargs autoargs namedargs kr
        = case findNamed x namedargs of
               Just ((_, arg), namedargs') =>
                 checkRestApp argRig tm x aty sc arg expargs autoargs namedargs' kr
               Nothing =>
                 makeImplicit pinfo prf argRig tm x aty sc expargs autoargs namedargs kr

    -- Check the rest of an application given the argument type and the
    -- raw argument. We choose elaboration order depending on whether we know
    -- the return type now. If we know it, elaborate the rest of the
    -- application first and come back to it, because that might infer types
    -- for implicit arguments, which might in turn help with type-directed
    -- disambiguation when elaborating the argument.
    checkRestApp : RigCount -> (fntm : Term vars) -> Name ->
                   (aty : Closure vars) -> (sc : ScopeClosure vars) ->
                   (arg : RawImp) ->
                   (expargs : List RawImp) ->
                   (autoargs : List RawImp) ->
                   (namedargs : List (Name, RawImp)) ->
                   (knownret : Bool) ->
                   Core (Term vars, Glued vars)
    checkRestApp argRig tm x aty sc arg expargs autoargs namedargs knownret
       = do defs <- get Ctxt
            kr <- if knownret
                     then pure True
                     else do sc' <- applyScope defs sc (toClosure defaultOpts env (Erased fc Placeholder))
                             concrete defs env sc'
            -- In theory we can check the arguments in any order. But it turns
            -- out that it's sometimes better to do the rightmost arguments
            -- first to give ambiguity resolution more to work with. So
            -- we do that if the target type is unknown, or if we see that
            -- the raw term is otherwise worth delaying.
            if (isHoleApp !(evalClosure defs aty) && kr) || !(needsDelay (elabMode elabinfo) kr arg)
               then recover [dl, e]
                      (do defs <- get Ctxt
                          nm <- genMVName x
                          metaty <- quoteType defs env aty
                          (idx, metaval) <- argVar (getFC arg) argRig env nm metaty
                          let fntm = App fc tm metaval
                          logTerm "elab" 10 "...as" metaval
                          fnty <- applyScope defs sc (toClosure defaultOpts env metaval)
                          (tm, gty) <- checkAppWith fntm fnty expargs autoargs namedargs kr
                          defs <- get Ctxt
                          aty' <- nf defs env metaty
                          logNF "elab" 10 ("Now trying " ++ show nm ++ " " ++ show arg) env aty'

                          -- On the LHS, checking an argument can't resolve its own type,
                          -- it must be resolved from elsewhere. Otherwise we might match
                          -- on things which are too specific for their polymorphic type.
                          when (onLHS (elabMode elabinfo)) $
                             case aty' of
                                  NApp _ (NMeta _ i _) _ =>
                                       do Just gdef <- lookupCtxtExact (Resolved i) (gamma defs)
                                               | Nothing => pure ()
                                          when (isErased (multiplicity gdef)) $ addNoSolve i
                                  _ => pure ()
                          -- a `let` the value has put in is still in the type
                          let expected = case metaty of
                                              Bind _ _ (Let {}) _ => glueClosure defs env (toClosure defaultOpts env metaty)
                                              _ => glueBack defs env aty'
                          res <- check argRig ({ topLevel := False } elabinfo) nest env arg (Just expected)
                          when (onLHS (elabMode elabinfo)) $
                             case aty' of
                                  NApp _ (NMeta _ i _) _ => removeNoSolve i
                                  _ => pure ()

                          (argv, argt) <- checkValidPattern (elabMode elabinfo) rig env fc res

                          settleArg rig elabinfo env fc idx metaval argv (tm, gty))
                    -- if the type isn't resolved, we might encounter an
                    -- implicit that we can't use yet because we don't know
                    -- about it. In that case, revert to LtoR
                      (\err => case err of
                                    InvalidArgs {} => checkLtoR kr arg
                                    _ => throw err)
               else checkLtoR kr arg
      where
        checkLtoR : Bool -> -- return type is known
                    RawImp -> -- argument currently being checked
                    Core (Term vars, Glued vars)
        checkLtoR kr arg
          = do defs <- get Ctxt
               logNF "elab" 10 ("Full function type") env
                        (NBind fc x (Pi fc argRig Explicit aty) sc)
               logC "elab" 10
                       (do ety <- maybe (pure Nothing)
                                       (\t => pure (Just !(toFullNames !(getTerm t))))
                                       expty
                           pure ("Overall expected type: " ++ show ety))
               res <- check argRig ({ topLevel := False } elabinfo)
                                     nest env arg (Just (glueClosure defs env aty))
               (argv, argt) <- checkValidPattern (elabMode elabinfo) rig env fc res

               logGlueNF "elab" 10 "Got arg type" env argt
               defs <- get Ctxt
               let fntm = App fc tm argv
               fnty <- applyScope defs sc (toClosure defaultOpts env argv)
               checkAppWith fntm fnty expargs autoargs namedargs kr

    -- Check an application of 'fntm', with type 'fnty' to the given list
    -- of explicit and implicit arguments.
    -- Returns the checked term and its (weakly) normalised type
    checkAppWith' : (fntm : Term vars) -> (fnty : NF vars) ->
                    (expargs : List RawImp) ->
                    (autoargs : List RawImp) ->
                    (namedargs : List (Name, RawImp)) ->
                    (knownret : Bool) -> -- Do we know what the return type is yet?
                                 -- if we do, we might be able to use it to work
                                 -- out the types of arguments before elaborating them
                    Core (Term vars, Glued vars)
     -- Explicit Pi, we use provided unnamed explicit argument
    checkAppWith' tm (NBind tfc x (Pi _ rigb Explicit aty) sc)
                  (arg :: expargs') autoargs namedargs kr
       = checkRestApp (rigMult rig rigb) tm x aty sc arg expargs' autoargs namedargs kr
    -- Explicit Pi, no unnamed explicit argument left: try named, bind-all, or finish
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb Explicit aty) sc)
                  [] autoargs namedargs kr
       = case findNamed x namedargs of
              -- We found a compatible named argument
              Just ((_, arg), namedargs') =>
                checkRestApp (rigMult rig rigb) tm x aty sc arg [] autoargs namedargs' kr
              Nothing =>
                case findBindAllExpPattern namedargs of
                     Just arg => -- Bind-all-explicit pattern is present - implicitly bind
                       checkRestApp (rigMult rig rigb) tm x aty sc arg [] autoargs namedargs kr
                     Nothing =>
                       finishApp rig elabinfo env fc expty tm ty autoargs namedargs
    -- Function type is delayed:
    --   RHS: force the term
    --   LHS: strip off delay but only for explicit functions and disallow any further patterns
    checkAppWith' tm (NDelayed dfc r ty@(NBind _ _ (Pi _ _ i _) sc))
                  expargs autoargs namedargs kr
        = if onLHS (elabMode elabinfo)
             then do when (isImplicit i) $ throw (LazyImplicitFunction fc)
                     unless (isNil expargs && isNil autoargs && isNil namedargs) $
                       throw (LazyPatternVar fc)
                     (tm, gfty) <- checkAppWith' tm ty expargs autoargs namedargs kr
                     fty <- getTerm gfty
                     pure (tm, gnf env (TDelayed dfc r fty))
             else checkAppWith' (TForce dfc r tm) ty expargs autoargs namedargs kr
    -- Check next unnamed auto implicit argument
    checkAppWith' tm (NBind tfc x (Pi _ rigb AutoImplicit aty) sc)
                  expargs (arg :: autoargs') namedargs kr
        = checkRestApp (rigMult rig rigb) tm x aty sc arg expargs autoargs' namedargs kr
    -- Check next implicit, auto (with no unnamed auto args), or default argument
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb Implicit aty) sc)
                  expargs autoargs namedargs kr
        = checkImplicitApp Implicit IsImp (rigMult rig rigb) tm ty x aty sc expargs autoargs namedargs kr
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb AutoImplicit aty) sc)
                  expargs [] namedargs kr
        = checkImplicitApp AutoImplicit IsAuto (rigMult rig rigb) tm ty x aty sc expargs [] namedargs kr
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb pinfo@(DefImplicit aval) aty) sc)
                  expargs autoargs namedargs kr
        = checkImplicitApp pinfo IsDef (rigMult rig rigb) tm ty x aty sc expargs autoargs namedargs kr
    -- Invent a function type if we have extra explicit arguments but type is further unknown
    checkAppWith' tm ty (arg :: expargs) autoargs namedargs kr
        = -- Invent a function type, and hope that we'll know enough to solve it
          -- later when we unify with expty
          do logNF "elab.with" 10 "Function type" env ty
             logTerm "elab.with" 10 "Function " tm
             argn <- genName (known KargTy)
             retn <- genName (known KretTy)
             ulvl <- uniVar fc
             argTy <- metaVar fc erased env argn (TType fc ulvl)
             let argTyG = gnf env argTy
             retTy <- metaVar -- {vars = argn :: vars}
                              fc erased env -- (Pi RigW Explicit argTy :: env)
                              retn (TType fc ulvl)
             (argv, argt) <- check rig elabinfo
                                   nest env arg (Just argTyG)
             let fntm = App fc tm argv
             defs <- get Ctxt
             fnty <- nf defs env retTy -- (Bind fc argn (Let RigW argv argTy) retTy)
             let expfnty = gnf env (Bind fc argn (Pi fc top Explicit argTy) (weaken retTy))
             logGlue "elab.with" 10 "Expected function type" expfnty
             whenJust expty (logGlue "elab.with" 10 "Expected result type")
             res <- checkAppWith' fntm fnty expargs autoargs namedargs kr
             cres <- Check.convert fc elabinfo env (glueBack defs env ty) expfnty
             let Nothing = constraints cres
                | Just cs =>
                        do cty <- getTerm expfnty
                           ctm <- newConstant fc rig env (fst res) cty cs
                           pure (ctm, gnf env retTy)
             pure res
    -- Only non-user implicit `as` bindings are allowed to be present as arguments at this stage
    checkAppWith' tm ty [] autoargs namedargs _
        = finishApp rig elabinfo env fc expty tm ty autoargs namedargs

    ||| Entrypoint for checkAppWith: run the elaboration first and, if we're
    ||| on the LHS and the result is an under-applied constructor then insist
    ||| that it ought to be forced by another pattern somewhere else in the LHS.
    checkAppWith : (fntm : Term vars) -> (fnty : NF vars) ->
                   (expargs : List RawImp) ->
                   (autoargs : List RawImp) ->
                   (namedargs : List (Name, RawImp)) ->
                   (knownret : Bool) ->
                   Core (Term vars, Glued vars)
    checkAppWith tm ty expargs autoargs namedargs knownret
      = do res <- checkAppWith' tm ty expargs autoargs namedargs knownret
           let Just _ = isLHS (elabMode elabinfo)
                 | Nothing => pure res
           let (Ref _ t _, args) = getFnArgs (fst res)
                 | _ => pure res
           let Just a = isCon t
                 | _ => pure res
           if a == length args
             then pure res
             else registerDot rig env fc UnderAppliedCon (fst res) (snd res)

-- Normalising holes can contract a beta redex before strict lowering
-- sees its actuals. Name the function with a typed let at live calls.
total
heldHead : FC -> Name -> (q : RigCount) -> (0 live : isErased q = False) ->
           Term vs -> Term vs -> Term vs
heldHead fc n q live fn ty = Bind fc n (Let fc q fn ty) (Local fc (Just True) 0 First)

-- Conversion can look through that let only along a spine of literal
-- arguments. Each step preserves the actual and its source location.
data LiteralStep : Name -> Term vs -> Term vs -> Type where
  Untouched : LiteralStep n t t
  HeadOnly : (0 same : (n == k) = True) ->
             LiteralStep n (Bind atBind k (Let bc q rhs ty) (Local lc b Z p)) rhs
  ConstantArg : LiteralStep n f g ->
                LiteralStep n (App atCall f (PrimVal atArg v)) (App atCall g (PrimVal atArg v))
  UniverseArg : LiteralStep n f g ->
                LiteralStep n (App atCall f (TType atArg u)) (App atCall g (TType atArg u))

total
literalSpine : (n : Name) -> (t : Term vs) -> Subset (Term vs) (LiteralStep n t)
literalSpine n (App fc f (PrimVal atArg v)) =
  let Element g kept = literalSpine n f in Element (App fc g (PrimVal atArg v)) (ConstantArg kept)
literalSpine n (App fc f (TType atArg u)) =
  let Element g kept = literalSpine n f in Element (App fc g (TType atArg u)) (UniverseArg kept)
literalSpine n (Bind fc k (Let bc q f ty) (Local lc b Z p)) with (n == k) proof same
  _ | True = Element f (HeadOnly same)
  _ | False = Element (Bind fc k (Let bc q f ty) (Local lc b Z p)) Untouched
literalSpine _ tm = Element tm Untouched

applicationHead : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                  ElabMode -> RigCount -> FC -> Term vs -> Glued vs ->
                  Core (Term vs, Term vs -> Term vs)
applicationHead InExpr q fc fn ty with (isErased q) proof erasedArg
  _ | True = pure (fn, id)
  _ | False = do
    name <- genName (known Karg)
    pure (heldHead fc name q erasedArg fn !(getTerm ty),
          \t => let Element r _ = literalSpine name t in r)
applicationHead _ _ _ fn _ = pure (fn, id)

export
checkApp : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           {auto dl : Ref DLY DelayedElabs} ->
           {auto e : Ref EST (EState vars)} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           RigCount -> ElabInfo ->
           NestedNames vars -> Env Term vars ->
           FC -> (fn : RawImp) ->
           (expargs : List RawImp) ->
           (autoargs : List RawImp) ->
           (namedargs : List (Name, RawImp)) ->
           Maybe (Glued vars) ->
           Core (Term vars, Glued vars)

-- The holes of the type a literal is checked at, and the literal's own for each.
data OwnHoles : Type where

-- A type whose holes are the literal's own, for what the literal's
-- conversion solves is no pattern the clause writes, and may not decide what
-- another pattern has. A pattern variable is solved by nothing, so it stands.
ownHoles : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
           {auto own : Ref OwnHoles (List (Int, Name, Int))} -> Term vars -> Core (Term vars)
ownHoles = mapTermM ownHole
  where
    isPV : Name -> Bool
    isPV (PV {}) = True
    isPV _ = False

    ownHole : {vs : _} -> Term vs -> Core (Term vs)
    ownHole hole@(Meta fc _ i args)
        = do defs <- get Ctxt
             Just gdef <- lookupCtxtExact (Resolved i) (gamma defs)
                  | Nothing => pure hole
             let (Hole {}, False) = (definition gdef, isPV (fullname gdef))
                  | _ => pure hole
             Nothing <- lookup i <$> get OwnHoles
                  | Just (nm, idx) => pure (Meta fc nm idx args)
             nm <- genMVName (dropNS (fullname gdef))
             (idx, _) <- newMeta fc (multiplicity gdef) Env.empty nm (type gdef) (definition gdef) (noCycles gdef)
             update OwnHoles ((i, nm, idx) ::)
             pure (Meta fc nm idx args)
    ownHole tm = pure tm

-- The literal's holes that its conversion left open stand for the clause's.
joinHoles : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> FC -> List (Int, Name, Int) -> Core ()
joinHoles fc = traverse_ $ \(i, _, idx) =>
    do n <- getFullName (Resolved i)
       updateDef (Resolved idx) $ \case
         Hole {} => Just (PMDef (MkPMDefInfo NotHole True) Scope.empty (LiveBody (STerm 0 (Meta fc n i [])) []))
         _ => Nothing
       removeHole idx

-- The pattern a literal's value is, checked as a clause that writes it out
-- is, with `_` in the places erased: no clause can name what stands there,
-- so its type says nothing of it. Nothing, if the value is neither a
-- constructor's nor a constant. A part that is neither may be one once the
-- other patterns are known (`waited`); then it is a dot, which they decide.
valuePattern : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
               {auto e : Ref EST (EState vars)} ->
               (waited : Bool) -> (undecided : Error) -> RigCount -> ElabInfo -> Env Term vars -> FC ->
               NF vars -> (expected : Glued vars) -> Core (Maybe (Term vars, Glued vars))
valuePattern waited undecided rig elabinfo env fc val exp
    = case val of
           NDelay _ _ _ v => valuePattern waited undecided rig elabinfo env fc !(evalClosure !(get Ctxt) v) exp
           NPrimVal {} => constant
           NType {} => constant
           NDCon _ n t a args =>
             do AsCount <- literalFormOf !(getNF exp)
                  | _ => constructor (DataCon t a) n a args
                defs <- get Ctxt
                Nothing <- literalCountIn defs !(quote defs env val)
                  | Just _ => constant
                constructor (DataCon t a) n a args
           NTCon _ n a args => constructor (TyCon a) n a args
           _ => pure Nothing
  where
    constant : Core (Maybe (Term vars, Glued vars))
    constant = do tm <- quote !(get Ctxt) env val
                  Just <$> checkExp rig elabinfo env fc tm !(getType env tm) (Just exp)

    applied : Term vars -> NF vars -> List (Closure vars) -> Core (Term vars, Glued vars)
    applied tm (NBind _ x (Pi _ r _ aty) sc) (arg :: args)
        = do defs <- get Ctxt
             let argRig = rigMult rig r
             let False = isErased argRig && maybe False (not . isErased) (isLHS (elabMode elabinfo))
                  | True => do p <- mkImplicitMeta elabinfo env fc defs Implicit argRig tm x aty
                               applied (App fc tm p) !(applyScope defs sc (toClosure defaultOpts env p)) args
             (idx, hole) <- argVar fc argRig env !(genMVName x) !(quoteType defs env aty)
             res <- applied (App fc tm hole) !(applyScope defs sc (toClosure defaultOpts env hole)) args
             defs <- get Ctxt
             let ty = glueClosure defs env aty
             v <- evalClosure defs arg
             Nothing <- valuePattern waited undecided argRig elabinfo env fc v ty
                  | Just (p, _) => settleArg rig elabinfo env fc idx hole p res
             unless waited $ throw undecided
             (p, _) <- registerDot argRig env fc NotConstructor !(quote defs env v) ty
             settleArg rig elabinfo env fc idx hole p res
    applied tm ty _ = checkExp rig elabinfo env fc tm (glueBack !(get Ctxt) env ty) (Just exp)

    constructor : NameType -> Name -> Nat -> List (FC, Closure vars) -> Core (Maybe (Term vars, Glued vars))
    constructor nt n a args
        = do defs <- get Ctxt
             Just ty <- lookupTyExact n (gamma defs)
                  | Nothing => throw (UndefinedName fc n)
             if a == length args
                then Just <$> applied (Ref fc nt n) !(nfClosed defs env ty) (map snd args)
                else pure Nothing

-- A literal on a left-hand side is the pattern its value is
-- (`valuePattern`), the value of its conversion, `call`, elaborated at a type
-- whose holes are its own. A value that needs what another pattern decides
-- (a `Fin`'s bound) is `undecided` until that is known.
literalPattern : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 {auto dl : Ref DLY DelayedElabs} -> {auto e : Ref EST (EState vars)} ->
                 {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} ->
                 RigCount -> ElabInfo -> NestedNames vars -> Env Term vars -> FC ->
                 (call : (RawImp, List RawImp, List (Name, RawImp))) -> Constant ->
                 (undecided : Error) -> (waited : Bool) -> Glued vars -> Core (Term vars, Glued vars)
literalPattern rig elabinfo nest env fc (fn, autoargs, namedargs) v undecided waited exp
    = do own <- newRef OwnHoles []
         start <- getNextEntry
         defs <- get Ctxt
         -- read off its value, where no `let` hides a hole
         ty <- normaliseHoles defs env !(quoteCleared defs env !(getNF exp))
         ty <- ownHoles (case ty of { TDelayed _ _ t => t; _ => ty })
         (tm, _) <- checkApp rig ({ elabMode := InExpr } elabinfo) nest env fc fn
                             [IPrimVal fc v] autoargs namedargs (Just (gnf env ty))
         solveConstraintsAfter start inLHS Normal
         val <- nfOpts ({ running := RunsSharedPrimitives } withAll) !(get Ctxt) env tm
         -- What the conversion solves of its own, it solves before its holes
         -- stand for the clause's.
         solveConstraintsAfter start inLHS Defaults
         joinHoles fc !(get OwnHoles)
         Just pat <- valuePattern waited undecided rig elabinfo env fc val exp
           | Nothing => throw $ case !(getNF exp) of
               NApp _ (NMeta {}) _ => if waited then GenericMsg fc "Can't match on the literal \{show v}: its type is not known from the clause" else undecided
               _ => undecided
         pure pat

checkApp rig elabinfo nest env fc (IApp fc' fn arg) expargs autoargs namedargs exp
   = checkApp rig elabinfo nest env fc' fn (arg :: expargs) autoargs namedargs exp
checkApp rig elabinfo nest env fc (IAutoApp fc' fn arg) expargs autoargs namedargs exp
   = checkApp rig elabinfo nest env fc' fn expargs (arg :: autoargs) namedargs exp
checkApp rig elabinfo nest env fc (INamedApp fc' fn nm arg) expargs autoargs namedargs exp
   = checkApp rig elabinfo nest env fc' fn expargs autoargs ((nm, arg) :: namedargs) exp
checkApp rig elabinfo nest env fc (IVar fc' n) expargs autoargs namedargs exp
   = do prims <- getPrimitiveNames
        Nothing <- patternLiteral prims
          | Just (v, exp) =>
              do let written = App fc (Ref fc' Func n) (PrimVal fc v)
                 let undecided = BadDotPattern fc env NotConstructor written written
                 delayOnFailure fc rig env exp isUndecided Ambiguity $ \dl, waited, exp =>
                   literalPattern {dl} rig elabinfo nest env fc (IVar fc' n, autoargs, namedargs) v undecided waited exp
        (ntm, nty_in) <- getVarType elabinfo.elabMode rig nest env fc' n
        nty <- getNF nty_in

        logC "elab" 10
                (do defs <- get Ctxt
                    fnty <- quote defs env nty
                    exptyt <- maybe (pure Nothing)
                                       (\t => do ety <- getTerm t
                                                 etynf <- normaliseHoles defs env ety
                                                 pure (Just !(toFullNames etynf)))
                                       exp
                    pure ("Checking application of " ++ show !(getFullName n) ++
                          " (" ++ show n ++ ")" ++
                          " to " ++ show expargs ++ "\n\tFunction type " ++
                          (show !(toFullNames fnty)) ++ "\n\tExpected app type "
                                ++ show exptyt))
        normalisePrims prims env
           !(checkAppWith rig elabinfo nest env fc exp ntm nty expargs autoargs namedargs False)
  where

    normalisePrims : {vs : _} ->
                     List Name -> Env Term vs ->
                     (Term vs, Glued vs) ->
                     Core (Term vs, Glued vs)
    normalisePrims prims env (tm, ty) = do
      result <- readLiteralAt (elabMode elabinfo) tm $
        fromMaybe tm <$> Normalise.normalisePrims isIPrimVal prims n expargs tm env
      pure (result, ty)

    patternLiteral : List Name -> Core (Maybe (Constant, Glued vars))
    patternLiteral prims = case (elabMode elabinfo, expargs, exp) of
      (InLHS _, [IPrimVal _ v], Just ty) =>
        pure (toMaybe (isPrimName prims !(getFullName n)) (v, ty))
      _ => pure Nothing

    isUndecided : Error -> Bool
    isUndecided (BadDotPattern {}) = True
    isUndecided _ = False

checkApp rig elabinfo nest env fc fn expargs autoargs namedargs exp
   = do (fntm, fnty_in) <- checkImp rig elabinfo nest env fn Nothing
        fnty <- getNF fnty_in
        (head, settle) <- applicationHead (elabMode elabinfo) rig fc fntm fnty_in
        (tm, ty) <- checkAppWith rig elabinfo nest env fc exp head fnty expargs autoargs namedargs False
        pure (settle tm, ty)
