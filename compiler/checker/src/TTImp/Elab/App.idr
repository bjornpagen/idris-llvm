-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab.App

import Core.Env
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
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
             Core (Term vars, Nat, Glued vars)
getVarType elabMode rigc nest env fc x
    = case lookup x (names nest) of
           Nothing => do (tm, ty) <- getNameType elabMode rigc env fc x
                         pure (tm, 0, ty)
           Just (nestn, argns, tmf) =>
              do defs <- get Ctxt
                 let arglen = length argns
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
                                log "elab" 5 $ "Arg length " ++ show arglen

                                pure (tm, arglen, gty)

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
                    ElabMode -> RigCount -> Env Term vars -> FC ->
                    (Term vars, Glued vars) ->
                    Core (Term vars, Glued vars)
checkValidPattern (InLHS _) rig env fc (tm, ty)
    = do log "elab.app.lhs" 50 $ "Checking that " ++ show tm ++ " is a valid pattern"
         case tm of
              Bind _ _ (Lam {}) _ => registerDot rig env fc NotConstructor tm ty
              _ => pure (tm, ty)
checkValidPattern _ _ _ _ res = pure res

dotErased : {vars : _} ->
            {auto c : Ref Ctxt Defs} -> (argty : Closure vars) ->
            Maybe Name -> Nat -> ElabMode -> RigCount -> RawImp -> Core RawImp
dotErased argty mn argpos (InLHS lrig) rig tm
    = if not (isErased lrig) && isErased rig
        then do
          -- if the argument type aty has a single constructor, there's no need
          -- to dot it
          defs <- get Ctxt
          nfargty <- evalClosure defs argty
          mconsCount <- countConstructors nfargty
          logNF "elab.app.dot" 50
            "Found \{show mconsCount} constructors for type"
            (mkEnv emptyFC vars)
            nfargty
          if mconsCount == Just 1 || mconsCount == Just 0
            then pure tm
            else
              -- if argpos is an erased position of 'n', leave it, otherwise dot if
              -- necessary
              do Just gdef <- maybe (pure Nothing) (\n => lookupCtxtExact n (gamma defs)) mn
                      | Nothing => pure (dotTerm tm)
                 if argpos `elem` safeErase gdef
                    then pure tm
                    else pure $ dotTerm tm
        else pure tm
  where
    ||| Count the constructors of a fully applied concrete datatype
    countConstructors : NF vars -> Core (Maybe Nat)
    countConstructors (NTCon _ tycName n args) =
      if length args == n
      then do defs <- get Ctxt
              Just gdef <- lookupCtxtExact tycName (gamma defs)
              | Nothing => pure Nothing
              let (TCon _ _ _ _ _ datacons _) = gdef.definition
              | _ => pure Nothing
              pure (length <$> datacons)
      else pure Nothing
    countConstructors _ = pure Nothing

    dotTerm : RawImp -> RawImp
    dotTerm tm
        = case tm of
               IMustUnify {} => tm
               IBindVar {} => tm
               Implicit {} => tm
               IAs _ _ _ _ (IBindVar {}) => tm
               IAs _ _ _ _ (Implicit {}) => tm
               IAs fc nameFC p t arg => IAs fc nameFC p t (IMustUnify fc ErasedArg tm)
               _ => IMustUnify (getFC tm) ErasedArg tm
dotErased _ _ _ _ _ tm = pure tm

-- Erased witness that a `PiInfo` is implicit (`Explicit` is unrepresentable
-- in helpers indexed by `ImplicitPi`).
data ImplicitPi : PiInfo t -> Type where
  IsImp  : ImplicitPi Implicit
  IsAuto : ImplicitPi AutoImplicit
  IsDef  : ImplicitPi (DefImplicit aval)

-- Which `EST` unsolved-binding policy applies when an omitted implicit
-- creates a fresh metavariable.
data ImplicitMetaKind = PlainMeta | AutoMeta | DefaultMeta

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
                 ImplicitMetaKind -> RigCount -> Term vars -> Name -> Closure vars ->
                 Core (Term vars)
mkImplicitMeta elabinfo env fc defs kind argRig tm x aty
    = do nm <- genMVName x
         metaty <- quoteCleared defs env aty
         metaval <- metaVar fc argRig env nm metaty
         case kind of
              PlainMeta =>
                when (bindingVars elabinfo) $ update EST $
                  leftToUnification (elabMode elabinfo) nm .
                    addBindIfUnsolved nm (getLoc (getFn tm)) argRig Implicit env metaval metaty
              AutoMeta =>
                update EST $
                  addBindIfUnsolved nm (getLoc (getFn tm)) argRig AutoImplicit env metaval metaty
              DefaultMeta =>
                update EST $
                  leftToUnification (elabMode elabinfo) nm .
                    addBindIfUnsolved nm (getLoc (getFn tm)) argRig AutoImplicit env metaval metaty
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
    = mkImplicitMeta elabinfo env fc defs PlainMeta argRig tm x aty
mkImplicitArg elabinfo nest env fc defs AutoImplicit _ argRig tm x aty
    -- on the LHS, just treat it as an implicit pattern variable.
    -- on the RHS, add a searchable hole
    = if metavarImp (elabMode elabinfo)
         then mkImplicitMeta elabinfo env fc defs AutoMeta argRig tm x aty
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
         then mkImplicitMeta elabinfo env fc defs DefaultMeta argRig tm x aty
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
           (fnName : Maybe Name)
           (expty : Maybe (Glued vars))
  mutual
    makeImplicit : (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                   RigCount -> (fntm : Term vars) ->
                   Name -> Closure vars -> ScopeClosure vars ->
                   (argpos : Nat) ->
                   (expargs : List RawImp) ->
                   (autoargs : List RawImp) ->
                   (namedargs : List (Name, RawImp)) ->
                   (knownret : Bool) ->
                   Core (Term vars, Glued vars)
    makeImplicit pinfo prf argRig tm x aty sc argpos expargs autoargs namedargs kr
        = do defs <- get Ctxt
             argtm <- mkImplicitArg elabinfo nest env fc defs pinfo prf argRig tm x aty
             fnty <- applyScope defs sc (toClosure defaultOpts env argtm)
             checkAppWith (App fc tm argtm) fnty (1 + argpos) expargs autoargs namedargs kr

    -- Handle an implicit Pi binder (`Implicit`, `AutoImplicit`, or `DefImplicit`).
    -- If no arguments remain and an expected type is present, stop when plicities
    -- line up; otherwise consume a matching named argument or synthesize the implicit.
    checkImplicitApp : (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                       RigCount -> (fntm : Term vars) -> (fnty : NF vars) ->
                       Name -> Closure vars -> ScopeClosure vars ->
                       (argpos : Nat) ->
                       (expargs : List RawImp) ->
                       (autoargs : List RawImp) ->
                       (namedargs : List (Name, RawImp)) ->
                       (knownret : Bool) ->
                       Core (Term vars, Glued vars)
    checkImplicitApp pinfo prf argRig tm ty x aty sc argpos [] [] [] kr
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
                             (\_ => makeImplicit pinfo prf argRig tm x aty sc argpos [] [] [] kr)
                         SynthesizeImplicit =>
                           makeImplicit pinfo prf argRig tm x aty sc argpos [] [] [] kr
               Nothing =>
                 makeImplicit pinfo prf argRig tm x aty sc argpos [] [] [] kr
    checkImplicitApp pinfo prf argRig tm _ x aty sc argpos expargs autoargs namedargs kr
        = case findNamed x namedargs of
               Just ((_, arg), namedargs') =>
                 checkRestApp argRig tm x aty sc argpos arg expargs autoargs namedargs' kr
               Nothing =>
                 makeImplicit pinfo prf argRig tm x aty sc argpos expargs autoargs namedargs kr

    -- Check the rest of an application given the argument type and the
    -- raw argument. We choose elaboration order depending on whether we know
    -- the return type now. If we know it, elaborate the rest of the
    -- application first and come back to it, because that might infer types
    -- for implicit arguments, which might in turn help with type-directed
    -- disambiguation when elaborating the argument.
    checkRestApp : RigCount -> (fntm : Term vars) -> Name ->
                   (aty : Closure vars) -> (sc : ScopeClosure vars) ->
                   (argpos : Nat) ->
                   (arg : RawImp) ->
                   (expargs : List RawImp) ->
                   (autoargs : List RawImp) ->
                   (namedargs : List (Name, RawImp)) ->
                   (knownret : Bool) ->
                   Core (Term vars, Glued vars)
    checkRestApp argRig tm x aty sc argpos arg_in expargs autoargs namedargs knownret
       = do defs <- get Ctxt
            arg <- dotErased aty fnName argpos (elabMode elabinfo) argRig arg_in
            kr <- if knownret
                     then pure True
                     else do sc' <- applyScope defs sc (toClosure defaultOpts env (Erased fc Placeholder))
                             concrete defs env sc'
            -- In theory we can check the arguments in any order. But it turns
            -- out that it's sometimes better to do the rightmost arguments
            -- first to give ambiguity resolution more to work with. So
            -- we do that if the target type is unknown, or if we see that
            -- the raw term is otherwise worth delaying.
            if (isHoleApp !(evalClosure defs aty) && kr) || !(needsDelay (elabMode elabinfo) kr arg_in)
               then recover [dl, e]
                      (do defs <- get Ctxt
                          nm <- genMVName x
                          metaty <- quoteCleared defs env aty
                          (idx, metaval) <- argVar (getFC arg) argRig env nm metaty
                          let fntm = App fc tm metaval
                          logTerm "elab" 10 "...as" metaval
                          fnty <- applyScope defs sc (toClosure defaultOpts env metaval)
                          (tm, gty) <- checkAppWith fntm fnty (1 + argpos) expargs autoargs namedargs kr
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
                          res <- check argRig ({ topLevel := False } elabinfo) nest env arg (Just $ glueBack defs env aty')
                          when (onLHS (elabMode elabinfo)) $
                             case aty' of
                                  NApp _ (NMeta _ i _) _ => removeNoSolve i
                                  _ => pure ()

                          (argv, argt) <- checkValidPattern (elabMode elabinfo) rig env fc res

                          defs <- get Ctxt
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
                          pure (tm, gty))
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
               checkAppWith fntm fnty (1 + argpos) expargs autoargs namedargs kr

    -- Check an application of 'fntm', with type 'fnty' to the given list
    -- of explicit and implicit arguments.
    -- Returns the checked term and its (weakly) normalised type
    checkAppWith' : (fntm : Term vars) -> (fnty : NF vars) ->
                    (argpos : Nat) ->
                         -- argument position, for checking if it's okay to
                         -- erase against 'fnName''s 'safeErase'
                    (expargs : List RawImp) ->
                    (autoargs : List RawImp) ->
                    (namedargs : List (Name, RawImp)) ->
                    (knownret : Bool) -> -- Do we know what the return type is yet?
                                 -- if we do, we might be able to use it to work
                                 -- out the types of arguments before elaborating them
                    Core (Term vars, Glued vars)
     -- Explicit Pi, we use provided unnamed explicit argument
    checkAppWith' tm (NBind tfc x (Pi _ rigb Explicit aty) sc)
                  argpos (arg :: expargs') autoargs namedargs kr
       = checkRestApp (rigMult rig rigb) tm x aty sc argpos arg expargs' autoargs namedargs kr
    -- Explicit Pi, no unnamed explicit argument left: try named, bind-all, or finish
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb Explicit aty) sc)
                  argpos [] autoargs namedargs kr
       = case findNamed x namedargs of
              -- We found a compatible named argument
              Just ((_, arg), namedargs') =>
                checkRestApp (rigMult rig rigb) tm x aty sc argpos arg [] autoargs namedargs' kr
              Nothing =>
                case findBindAllExpPattern namedargs of
                     Just arg => -- Bind-all-explicit pattern is present - implicitly bind
                       checkRestApp (rigMult rig rigb) tm x aty sc argpos arg [] autoargs namedargs kr
                     Nothing =>
                       finishApp rig elabinfo env fc expty tm ty autoargs namedargs
    -- Function type is delayed:
    --   RHS: force the term
    --   LHS: strip off delay but only for explicit functions and disallow any further patterns
    checkAppWith' tm (NDelayed dfc r ty@(NBind _ _ (Pi _ _ i _) sc))
                  argpos expargs autoargs namedargs kr
        = if onLHS (elabMode elabinfo)
             then do when (isImplicit i) $ throw (LazyImplicitFunction fc)
                     unless (isNil expargs && isNil autoargs && isNil namedargs) $
                       throw (LazyPatternVar fc)
                     (tm, gfty) <- checkAppWith' tm ty argpos expargs autoargs namedargs kr
                     fty <- getTerm gfty
                     pure (tm, gnf env (TDelayed dfc r fty))
             else checkAppWith' (TForce dfc r tm) ty argpos expargs autoargs namedargs kr
    -- Check next unnamed auto implicit argument
    checkAppWith' tm (NBind tfc x (Pi _ rigb AutoImplicit aty) sc)
                  argpos expargs (arg :: autoargs') namedargs kr
        = checkRestApp (rigMult rig rigb) tm x aty sc argpos arg expargs autoargs' namedargs kr
    -- Check next implicit, auto (with no unnamed auto args), or default argument
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb Implicit aty) sc)
                  argpos expargs autoargs namedargs kr
        = checkImplicitApp Implicit IsImp (rigMult rig rigb) tm ty x aty sc argpos expargs autoargs namedargs kr
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb AutoImplicit aty) sc)
                  argpos expargs [] namedargs kr
        = checkImplicitApp AutoImplicit IsAuto (rigMult rig rigb) tm ty x aty sc argpos expargs [] namedargs kr
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb pinfo@(DefImplicit aval) aty) sc)
                  argpos expargs autoargs namedargs kr
        = checkImplicitApp pinfo IsDef (rigMult rig rigb) tm ty x aty sc argpos expargs autoargs namedargs kr
    -- Invent a function type if we have extra explicit arguments but type is further unknown
    checkAppWith' tm ty argpos (arg :: expargs) autoargs namedargs kr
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
             res <- checkAppWith' fntm fnty (1 + argpos) expargs autoargs namedargs kr
             cres <- Check.convert fc elabinfo env (glueBack defs env ty) expfnty
             let Nothing = constraints cres
                | Just cs =>
                        do cty <- getTerm expfnty
                           ctm <- newConstant fc rig env (fst res) cty cs
                           pure (ctm, gnf env retTy)
             pure res
    -- Only non-user implicit `as` bindings are allowed to be present as arguments at this stage
    checkAppWith' tm ty _ [] autoargs namedargs _
        = finishApp rig elabinfo env fc expty tm ty autoargs namedargs

    ||| Entrypoint for checkAppWith: run the elaboration first and, if we're
    ||| on the LHS and the result is an under-applied constructor then insist
    ||| that it ought to be forced by another pattern somewhere else in the LHS.
    checkAppWith : (fntm : Term vars) -> (fnty : NF vars) ->
                   (argpos : Nat) ->
                   (expargs : List RawImp) ->
                   (autoargs : List RawImp) ->
                   (namedargs : List (Name, RawImp)) ->
                   (knownret : Bool) ->
                   Core (Term vars, Glued vars)
    checkAppWith tm ty argpos expargs autoargs namedargs knownret
      = do res <- checkAppWith' tm ty argpos expargs autoargs namedargs knownret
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
checkApp rig elabinfo nest env fc (IApp fc' fn arg) expargs autoargs namedargs exp
   = checkApp rig elabinfo nest env fc' fn (arg :: expargs) autoargs namedargs exp
checkApp rig elabinfo nest env fc (IAutoApp fc' fn arg) expargs autoargs namedargs exp
   = checkApp rig elabinfo nest env fc' fn expargs (arg :: autoargs) namedargs exp
checkApp rig elabinfo nest env fc (INamedApp fc' fn nm arg) expargs autoargs namedargs exp
   = checkApp rig elabinfo nest env fc' fn expargs autoargs ((nm, arg) :: namedargs) exp
checkApp rig elabinfo nest env fc (IVar fc' n) expargs autoargs namedargs exp
   = do (ntm, arglen, nty_in) <- getVarType elabinfo.elabMode rig nest env fc' n
        nty <- getNF nty_in
        prims <- getPrimitiveNames
        elabinfo <- updateElabInfo prims elabinfo.elabMode n expargs elabinfo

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
        let fn = mapNestedName nest n
        normalisePrims prims env
           !(checkAppWith rig elabinfo nest env fc (Just fn) exp ntm nty arglen expargs autoargs namedargs False)
  where

    normalisePrims : {vs : _} ->
                     List Name -> Env Term vs ->
                     (Term vs, Glued vs) ->
                     Core (Term vs, Glued vs)
    normalisePrims prims env (tm, ty) = do
      result <- readLiteralAt (elabMode elabinfo) tm $ \site =>
        fromMaybe tm <$> Normalise.normalisePrims site isIPrimVal prims n expargs tm env
      pure (result, ty)

    updateElabInfo : List Name -> ElabMode -> Name ->
                     List RawImp -> ElabInfo -> Core ElabInfo
    -- If it's a primitive function applied to a constant on the LHS, treat it
    -- as an expression because we'll normalise the function away and match on
    -- the result
    updateElabInfo prims (InLHS _) n [IPrimVal fc c] elabinfo =
        do if isPrimName prims !(getFullName n)
              then pure ({ elabMode := InExpr } elabinfo)
              else pure elabinfo
    updateElabInfo _ _ _ _ info = pure info

checkApp rig elabinfo nest env fc fn expargs autoargs namedargs exp
   = do (fntm, fnty_in) <- checkImp rig elabinfo nest env fn Nothing
        fnty <- getNF fnty_in
        (head, settle) <- applicationHead (elabMode elabinfo) rig fc fntm fnty_in
        (tm, ty) <- checkAppWith rig elabinfo nest env fc Nothing exp head fnty 0 expargs autoargs namedargs False
        pure (settle tm, ty)
