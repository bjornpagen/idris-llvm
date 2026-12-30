-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab.App

import Core.Case.CaseTree
import Core.Env
import Core.Normalise
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.Elab.Dot
import TTImp.TTImp

import Data.List
import Data.Maybe

import Libraries.Data.List.Extra
import Libraries.Data.VarSet

%default covering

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
           Just (MkBinderTail same shift b lv) =>
              do let rigb = multiplicity b
                 rigSafe rigb rigc
                 when (isLinear rigb && not (isErased rigc)) $ update EST { linearUsed $= VarSet.insert (MkVar lv) }
                 pure (Local fc (Just (isLet b)) _ lv, GlueTail same shift env (binderType b))
           Nothing =>
              do defs <- get Ctxt
                 [(pname, i, def)] <- lookupCtxtName x (gamma defs)
                      | ns => ambiguousName fc x (map fst ns)
                 whenJust !(checkVisibility defs fc def) throw
                 when (not $ onLHS elabMode) $
                   checkDeprecation fc def
                 rigSafe (multiplicity def) rigc
                 let nt = getDefNameType def
                 pure (Ref fc nt (Resolved i), GlueClosed env [] def.type)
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
           Just (nestn, app) =>
              do defs <- get Ctxt
                 let n' = fromMaybe x nestn
                 case !(lookupCtxtExact n' (gamma defs)) of
                      Nothing => throw (UndefinedName fc n')
                      Just ndef =>
                         let nt = getDefNameType ndef
                             tm = nestedTerm app fc nt in
                             do let ty = ndef.type
                                let gty = GlueClosed env (getArgs tm) ty
                                whenJust !(checkVisibility defs fc ndef) throw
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

-- What the walk along a function's type knows of the type's rest: nothing
-- yet; that its return type is known, and so every binder to come; or that,
-- besides, the arguments left do not fit it, so that the application is refused
-- and no argument need wait. The flag: an argument before waits for the rest.
data Rest = Unread | Known Bool | Unfit Bool

-- Defer elaborating anything which will be easier given a known target
-- type (ambiguity, cases, etc)
needsDelayExpr : {auto c : Ref Ctxt Defs} -> RawImp -> Core Bool
needsDelayExpr (IVar fc n)
    = do defs <- get Ctxt
         pure $ case !(lookupCtxtName n (gamma defs)) of
                     (_ :: _ :: _) => True
                     _ => False
needsDelayExpr (IApp _ f _) = needsDelayExpr f
needsDelayExpr (IAutoApp _ f _) = needsDelayExpr f
needsDelayExpr (INamedApp _ f _ _) = needsDelayExpr f
needsDelayExpr (ILam {}) = pure True
needsDelayExpr (ICase {}) = pure True
needsDelayExpr (ILocal {}) = pure True
needsDelayExpr (IUpdate {}) = pure True
needsDelayExpr (IAlternative {}) = pure True
needsDelayExpr (ITypeOrValue {}) = pure True
needsDelayExpr (ISearch {}) = pure True
needsDelayExpr (IRewrite {}) = pure True
needsDelayExpr _ = pure False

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

needsDelay : {auto c : Ref Ctxt Defs} -> ElabMode -> Rest -> RawImp -> Core Bool
needsDelay _ (Unfit _) _ = pure False
needsDelay (InLHS _) _ tm = pure (needsDelayLHS tm)
needsDelay _ (Known _) tm = needsDelayExpr tm
needsDelay _ Unread _ = pure False

-- Keep the application result unsolved until after its final argument:
-- solving it now would give a concrete overload priority over a polymorphic
-- one before checking their domains. Carry only its eventual rigid head.
continuation : {auto c : Ref Ctxt Defs} ->
               ElabMode -> Maybe (Glued vars) -> ScopeClosure vars -> NF vars ->
               Env Term vars -> Closure vars -> Core (Glued vars)
continuation InExpr (Just expected) (Evaluating _ _ _ _ body []) result@(NApp _ (NMeta {}) (_ :: _)) env ty = do
  let True = foldDependencies (\_, _ => id) (\i, free => free && i /= 0) 0 True body
        | False => pure (GlueClosure env ty)
  case expected of
    GlueResult head _ _ => pure (GlueContinuation head result env ty)
    _ => case !(getNF expected) of
           NTCon _ head _ _ => pure (GlueContinuation head result env ty)
           _ => pure (GlueClosure env ty)
continuation _ _ _ _ env ty = pure (GlueClosure env ty)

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
                 -- Use the single scope-indexed, sharing-preserving readback.
                 metaty <- quoteType defs env aty
                 est <- get EST
                 searchVar fc argRig (Resolved (defining est)) env nest nm metaty
mkImplicitArg elabinfo _ env fc defs (DefImplicit arg) _ argRig tm x aty
    -- on the LHS, just treat it as an implicit pattern variable.
    -- on the RHS, use the default
    = if metavarImp (elabMode elabinfo)
         then mkImplicitMeta elabinfo env fc defs AutoImplicit argRig tm x aty
         else quoteCleared defs env arg

-- Keep the checked syntax at its own slot. A later pattern may already
-- have fixed the hole through its index, using different implicit parts.
-- The constraint still compares against that original solution.
checkedArg : Int -> Term vars -> Term vars -> Term vars
checkedArg i value (App loc f arg@(Meta _ _ j _)) =
  if i == j then App loc f value else App loc (checkedArg i value f) arg
checkedArg i value (App loc f arg) = App loc (checkedArg i value f) arg
checkedArg _ _ tm = tm

-- A guess hides its body. Install the guard once, after the checked
-- arguments occupy their own positions, so a second delayed argument
-- cannot hide the first one's pattern behind an inferred index.
data Spine : Scoped where
  Applied : Term vars -> Glued vars -> Maybe Postponed -> Spine vars

ready : (Term vars, Glued vars) -> Spine vars
ready (tm, ty) = Applied tm ty Nothing

guardSpine : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             RigCount -> Env Term vars -> FC -> Spine vars -> Core (Term vars, Glued vars)
guardSpine rig env fc (Applied tm ty Nothing) = pure (tm, ty)
guardSpine rig env fc (Applied tm ty (Just cs)) = do
  guarded <- newConstant fc rig env tm !(getTerm ty) cs
  pure (guarded, ty)

-- An application whose argument was checked after the rest of it: the
-- argument is the solution of the hole that stood for it.
settleArg : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            ElabInfo -> Env Term vars -> FC -> (idx : Int) -> (metaval, argv : Term vars) ->
            Spine vars -> Core (Spine vars)
settleArg elabinfo env fc idx metaval argv spine@(Applied tm gty pending)
    = do logTerm "elab" 10 ("Solving " ++ show metaval ++ " with") argv
         ok <- solveIfUndefined env metaval argv
         let settled = case elabMode elabinfo of
               InType => Applied (checkedArg idx argv tm) gty pending
               _ => spine
         if ok
            then pure settled
            else do res <- convert fc elabinfo env
                                   (gnf env metaval)
                                   (gnf env argv)
                    case constraints res of
                         Just cs =>
                           do let checked = if onLHS (elabMode elabinfo) then checkedArg idx argv tm else tm
                              pure (Applied checked gty !(joinPostponed pending (Just cs)))
                         Nothing =>
                           do -- Retain checked argument structure (including LHS as-patterns)
                              -- through the single checked solution writer, and fail closed
                              -- if the target hole is still open after refusal.
                              revised <- updateSolution env metaval argv
                              when (not revised && !(isCurrentHole idx)) $
                                throw (CantConvert fc (gamma !(get Ctxt)) env metaval argv)
                              pure settled

data CheckingArg : Type where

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
  -- Complete an application once no explicit arguments remain.
  -- Only implicit `as` bindings the compiler added may be left. An error that
  -- names no argument goes to the one of this application that waits.
  finishApp : Term vars -> NF vars -> List RawImp -> List (Name, RawImp) -> Rest ->
              Core (Spine vars)
  finishApp tm ty autoargs namedargs rest
      = do defs <- get Ctxt
           let True = all isImplicitAs (autoargs ++ map snd (filter (not . isBindAllExpPattern . fst) namedargs))
                 | False => throw (InvalidArgs fc env (case rest of
                      { Known True => []; Unfit True => []; _ => map (const (knownUN KAutoMark)) autoargs ++ map fst namedargs }) tm)
           ready <$> checkExp rig elabinfo env fc tm (glueBack env ty) expty

  mutual
    -- Handle an implicit Pi binder (`Implicit`, `AutoImplicit`, or `DefImplicit`).
    -- If no arguments remain and an expected type is present, stop when plicities
    -- line up; otherwise consume a matching named argument or synthesize the implicit.
    checkImplicitApp : (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                       RigCount -> (fntm : Term vars) -> (fnty : NF vars) ->
                       Name -> Closure vars -> ScopeClosure vars ->
                       (expargs : List RawImp) ->
                       (autoargs : List RawImp) ->
                       (namedargs : List (Name, RawImp)) ->
                       Rest ->
                       Core (Spine vars)
    checkImplicitApp pinfo prf argRig tm ty x aty sc expargs autoargs namedargs rest
        = case (findNamed x namedargs, expargs, autoargs, namedargs, expty) of
               (Just ((_, arg), namedargs'), _) =>
                 checkRestApp argRig tm x aty sc arg expargs autoargs namedargs' rest
               (Nothing, [], [], [], Just expty_in) =>
                 do exptyNF <- getNF expty_in
                    defs <- get Ctxt
                    case !(matchExpectedImplicit defs env (preciseInf elabinfo) pinfo prf exptyNF) of
                         PlicityMatched => finishApp tm ty [] [] rest
                         -- in 'preciseInf' mode blunder on anyway, and hope
                         -- that we can resolve the implicits
                         TryPreciseInf => recover [dl, e] (finishApp tm ty [] [] rest) (\_ => synthesize)
                         SynthesizeImplicit => synthesize
               _ => synthesize
      where
        synthesize : Core (Spine vars)
        synthesize
            = do defs <- get Ctxt
                 argtm <- mkImplicitArg elabinfo nest env fc defs pinfo prf argRig tm x aty
                 fnty <- applyScope defs sc (toClosure defaultOpts env argtm)
                 checkAppWith (App fc tm argtm) fnty expargs autoargs namedargs rest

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
                   Rest ->
                   Core (Spine vars)
    checkRestApp argRig tm x aty sc arg expargs autoargs namedargs known
       = do defs <- get Ctxt
            let ordinary = GlueClosure env aty
            (rest, argument) <- case known of
              Unread => do sc' <- applyScope defs sc (toClosure defaultOpts env (Erased fc Placeholder))
                           False <- concrete defs env sc' | True => pure (Known False, ordinary)
                           let (ILam _ _ Explicit _ _ (IApp {}), [], [], []) = (arg, expargs, autoargs, namedargs)
                                 | _ => pure (Unread, ordinary)
                           pure (Unread, !(continuation (elabMode elabinfo) expty sc sc' env aty))
              _ => pure (known, ordinary)
            -- In theory we can check the arguments in any order. But it turns
            -- out that it's sometimes better to do the rightmost arguments
            -- first to give ambiguity resolution more to work with. So
            -- we do that if the target type is unknown, or if we see that
            -- the raw term is otherwise worth delaying.
            untyped <- case rest of
                            Known _ => isHoleApp <$> evalClosure defs aty
                            _ => pure False
            if untyped || !(needsDelay (elabMode elabinfo) rest arg)
               then do inArg <- newRef CheckingArg False
                       res <- attempt [dl, e] $ do
                          defs <- get Ctxt
                          nm <- genMVName x
                          metaty <- quoteType defs env aty
                          (idx, metaval) <- argVar (getFC arg) argRig env nm metaty
                          logTerm "elab" 10 "...as" metaval
                          fnty <- applyScope defs sc (toClosure defaultOpts env metaval)
                          whole <- checkAppWith (App fc tm metaval) fnty expargs autoargs namedargs (case rest of { Known _ => Known True; _ => rest })
                          defs <- get Ctxt
                          aty' <- nf defs env metaty
                          logNF "elab" 10 ("Now trying " ++ show nm) env aty'

                          -- On the LHS, checking an argument can't resolve its own type,
                          -- it must be resolved from elsewhere. Otherwise we might match
                          -- on things which are too specific for their polymorphic type.
                          noSolveArg <- case (onLHS (elabMode elabinfo), aty') of
                                             (True, NApp _ (NMeta _ i _) _) =>
                                               do Just gdef <- lookupCtxtExact (Resolved i) (gamma defs)
                                                       | Nothing => pure Nothing
                                                  pure (if isErased (multiplicity gdef) then Just i else Nothing)
                                             _ => pure Nothing
                          -- a `let` the value has put in is still in the type
                          let expected = case metaty of
                                              Bind _ _ (Let {}) _ => GlueClosure env (toClosure defaultOpts env metaty)
                                              _ => glueBack env aty'
                          -- No later walk of the rest mends a name misused inside
                          -- the argument, so that is no failure of this trial.
                          put CheckingArg {ref = inArg} True
                          let runCheck = check argRig ({ topLevel := False } elabinfo) nest env arg (Just expected)
                          res <- maybe runCheck (\i => withNoSolve i runCheck) noSolveArg
                          (argv, argt) <- checkValidPattern (elabMode elabinfo) argRig env fc res

                          settleArg elabinfo env fc idx metaval argv whole
                       case res of
                            Right spine => pure spine
                            -- if the type isn't resolved, we might encounter an
                            -- implicit that we can't use yet because we don't know
                            -- about it. In that case, use checkLtoR
                            Left err =>
                              if !(get CheckingArg {ref = inArg})
                                 then throw err
                                 else case (err, rest) of
                                           (InvalidArgs _ _ [] _, Known waits) => checkLtoR ordinary (Unfit waits)
                                           (InvalidArgs {}, _) => checkLtoR ordinary rest
                                           _ => throw err
               else checkLtoR argument rest
      where
        checkLtoR : Glued vars -> Rest -> Core (Spine vars)
        checkLtoR argument rest
          = do defs <- get Ctxt
               logNF "elab" 10 ("Full function type") env
                        (NBind fc x (Pi fc argRig Explicit aty) sc)
               logC "elab" 10
                       (do ety <- maybe (pure Nothing)
                                       (\t => pure (Just !(toFullNames !(getTerm t))))
                                       expty
                           pure ("Overall expected type: " ++ show ety))
               res <- check argRig ({ topLevel := False } elabinfo)
                                     nest env arg (Just argument)
               (argv, argt) <- checkValidPattern (elabMode elabinfo) argRig env fc res

               logGlueNF "elab" 10 "Got arg type" env argt
               defs <- get Ctxt
               let fntm = App fc tm argv
               fnty <- applyScope defs sc (toClosure defaultOpts env argv)
               checkAppWith fntm fnty expargs autoargs namedargs rest

    -- Check an application of 'fntm', with type 'fnty' to the given list
    -- of explicit and implicit arguments.
    -- Returns the checked term and its (weakly) normalised type. On the LHS, an
    -- under-applied constructor ought to be forced by another pattern: this is
    -- asked last, since what is asked outlives an application that then fails.
    checkAppWith, checkAppWith' : (fntm : Term vars) -> (fnty : NF vars) ->
                                  (expargs, autoargs : List RawImp) ->
                                  (namedargs : List (Name, RawImp)) -> Rest ->
                                  Core (Spine vars)
    checkAppWith tm ty expargs autoargs namedargs rest
       = do result@(Applied tm ty pending) <- checkAppWith' tm ty expargs autoargs namedargs rest
            let (True, Ref _ t _, args) = (onLHS (elabMode elabinfo), getFnArgs tm)
                  | _ => pure result
            if maybe True (== length args) (isCon t)
               then pure result
               else do pair <- guardSpine rig env fc result
                       ready <$> registerDot rig env fc UnderAppliedCon (fst pair) (snd pair)
     -- Explicit Pi, we use provided unnamed explicit argument
    checkAppWith' tm (NBind tfc x (Pi _ rigb Explicit aty) sc)
                  (arg :: expargs') autoargs namedargs rest
       = checkRestApp (rigMult rig rigb) tm x aty sc arg expargs' autoargs namedargs rest
    -- Explicit Pi, no unnamed explicit argument left: try named, bind-all, or finish
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb Explicit aty) sc)
                  [] autoargs namedargs rest
       = case (findNamed x namedargs, findBindAllExpPattern namedargs) of
              (Just ((_, arg), namedargs'), _) =>
                checkRestApp (rigMult rig rigb) tm x aty sc arg [] autoargs namedargs' rest
              (Nothing, Just arg) =>
                checkRestApp (rigMult rig rigb) tm x aty sc arg [] autoargs namedargs rest
              (Nothing, Nothing) => finishApp tm ty autoargs namedargs rest
    -- Function type is delayed:
    --   RHS: force the term
    --   LHS: strip off delay but only for explicit functions and disallow any further patterns
    checkAppWith' tm (NDelayed dfc r ty@(NBind _ _ (Pi _ _ i _) sc))
                  expargs autoargs namedargs rest
        = if onLHS (elabMode elabinfo)
             then do when (isImplicit i) $ throw (LazyImplicitFunction fc)
                     unless (isNil expargs && isNil autoargs && isNil namedargs) $
                       throw (LazyPatternVar fc)
                     Applied tm gfty pending <- checkAppWith' tm ty expargs autoargs namedargs rest
                     fty <- getTerm gfty
                     pure (Applied tm (gnf env (TDelayed dfc r fty)) pending)
             else checkAppWith' (TForce dfc r tm) ty expargs autoargs namedargs rest
    -- Check next unnamed auto implicit argument
    checkAppWith' tm (NBind tfc x (Pi _ rigb AutoImplicit aty) sc)
                  expargs (arg :: autoargs') namedargs rest
        = checkRestApp (rigMult rig rigb) tm x aty sc arg expargs autoargs' namedargs rest
    -- Check next implicit, auto (with no unnamed auto args), or default argument
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb Implicit aty) sc)
                  expargs autoargs namedargs rest
        = checkImplicitApp Implicit IsImp (rigMult rig rigb) tm ty x aty sc expargs autoargs namedargs rest
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb AutoImplicit aty) sc)
                  expargs [] namedargs rest
        = checkImplicitApp AutoImplicit IsAuto (rigMult rig rigb) tm ty x aty sc expargs [] namedargs rest
    checkAppWith' tm ty@(NBind tfc x (Pi _ rigb pinfo@(DefImplicit aval) aty) sc)
                  expargs autoargs namedargs rest
        = checkImplicitApp pinfo IsDef (rigMult rig rigb) tm ty x aty sc expargs autoargs namedargs rest
    -- Invent a function type if we have extra explicit arguments but type is further unknown
    checkAppWith' tm ty (arg :: expargs) autoargs namedargs rest
        = -- Invent a function type, and hope that we'll know enough to solve it
          -- later when we unify with expty
          do logNF "elab.with" 10 "Function type" env ty
             logTerm "elab.with" 10 "Function " tm
             argn <- genName (known KargTy)
             retn <- genName (known KretTy)
             ulvl <- uniVar
             argTy <- metaVar fc erased env argn (TType fc ulvl)
             let argTyG = gnf env argTy
             retTy <- metaVar fc erased env retn (TType fc ulvl)
             (argv, argt) <- check rig elabinfo
                                   nest env arg (Just argTyG)
             let fntm = App fc tm argv
             defs <- get Ctxt
             fnty <- nf defs env retTy -- (Bind fc argn (Let RigW argv argTy) retTy)
             let expfnty = gnf env (Bind fc argn (Pi fc top Explicit argTy) (weaken retTy))
             logGlue "elab.with" 10 "Expected function type" expfnty
             whenJust expty (logGlue "elab.with" 10 "Expected result type")
             res@(Applied body ty' pending) <- checkAppWith' fntm fnty expargs autoargs namedargs rest
             cres <- Check.convert fc elabinfo env (glueBack env ty) expfnty
             pure (Applied body ty' !(joinPostponed pending (constraints cres)))
    -- Only non-user implicit `as` bindings are allowed to be present as arguments at this stage
    checkAppWith' tm ty [] autoargs namedargs rest
        = finishApp tm ty autoargs namedargs rest

-- Normalising holes can contract a beta redex before strict lowering
-- sees its actuals. Name the function with a typed let at live calls.
total
heldHead : FC -> Name -> (q : RigCount) -> (0 live : isErased q = False) ->
           Term vs -> Term vs -> Term vs
heldHead fc n q live fn ty = Bind fc n (Let fc q fn ty) (Local fc (Just True) 0 First)

-- Conversion can look through that let only along a spine of literal
-- arguments, each kept with its source location.
total
literalSpine : Name -> Term vs -> Term vs
literalSpine n (App fc f a@(PrimVal {})) = App fc (literalSpine n f) a
literalSpine n (App fc f a@(TType {})) = App fc (literalSpine n f) a
literalSpine n tm@(Bind _ k (Let _ _ f _) (Local _ _ Z _)) = if n == k then f else tm
literalSpine _ tm = tm

applicationHead : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                  ElabMode -> RigCount -> FC -> Term vs -> Glued vs ->
                  Core (Term vs, Term vs -> Term vs)
applicationHead InExpr q fc fn ty with (isErased q) proof erasedArg
  _ | True = pure (fn, id)
  _ | False = do
    name <- genName (known Karg)
    pure (heldHead fc name q erasedArg fn !(getTerm ty), literalSpine name)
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
        = do Nothing <- lookup i <$> get OwnHoles
                  | Just (nm, idx) => pure (Meta fc nm idx args)
             Just gdef <- elaborationHole !(get Ctxt) (Resolved i) | Nothing => pure hole
             let False = isPV gdef.fullname | True => pure hole
             nm <- genMVName (dropNS (fullname gdef))
             (idx, _) <- newMeta fc (multiplicity gdef) Env.empty nm (type gdef) (definition gdef) (noCycles gdef)
             update OwnHoles ((i, nm, idx) ::)
             pure (Meta fc nm idx args)
    ownHole tm = pure tm

-- The literal's holes that its conversion left open stand for the clause's.
joinHoles : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> FC -> List (Int, Name, Int) -> Core ()
joinHoles fc = traverse_ $ \(i, _, idx) =>
    do n <- getFullName (Resolved i)
       ignore $ publishHoleAlias fc idx n i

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
                  let cty : Glued vars
                        = case val of
                               NPrimVal _ c => gnf env (primValType fc c)
                               NType _ _ => gType fc (MN (known Ktop) 0)
                               _ => exp
                  Just <$> checkExp rig elabinfo env fc tm cty (Just exp)

    applied : Term vars -> NF vars -> List (Closure vars) -> Core (Spine vars)
    applied tm (NBind _ x (Pi _ r _ aty) sc) (arg :: args)
        = do defs <- get Ctxt
             let argRig = rigMult rig r
             let False = isErased argRig && maybe False (not . isErased) (isLHS (elabMode elabinfo))
                  | True => do p <- mkImplicitMeta elabinfo env fc defs Implicit argRig tm x aty
                               applied (App fc tm p) !(applyScope defs sc (toClosure defaultOpts env p)) args
             (idx, hole) <- argVar fc argRig env !(genMVName x) !(quoteType defs env aty)
             res <- applied (App fc tm hole) !(applyScope defs sc (toClosure defaultOpts env hole)) args
             defs <- get Ctxt
             let ty = GlueClosure env aty
             v <- evalClosure defs arg
             Nothing <- valuePattern waited undecided argRig elabinfo env fc v ty
                  | Just (p, _) => settleArg elabinfo env fc idx hole p res
             unless waited $ throw undecided
             (p, _) <- registerDot argRig env fc NotConstructor !(quote defs env v) ty
             settleArg elabinfo env fc idx hole p res
    applied tm ty _ = ready <$> checkExp rig elabinfo env fc tm (glueBack env ty) (Just exp)

    constructor : NameType -> Name -> Nat -> List (FC, Closure vars) -> Core (Maybe (Term vars, Glued vars))
    constructor nt n a args
        = do defs <- get Ctxt
             Just ty <- lookupTyExact n (gamma defs)
                  | Nothing => throw (UndefinedName fc n)
             if a == length args
                then Just <$> guardSpine rig env fc !(applied (Ref fc nt n) !(nfClosed defs env ty) (map snd args))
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
   = do Nothing <- patternLiteral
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
                          "\n\tFunction type " ++
                          (show !(toFullNames fnty)) ++ "\n\tExpected app type "
                                ++ show exptyt))
        app <- checkAppWith rig elabinfo nest env fc exp ntm nty expargs autoargs namedargs Unread
        (tm, ty) <- guardSpine rig env fc app
        result <- readLiteralAt (elabMode elabinfo) tm $
          fromMaybe tm <$> normalisePrims isIPrimVal n expargs tm env
        pure (result, ty)
  where
    patternLiteral : Core (Maybe (Constant, Glued vars))
    patternLiteral = case (elabMode elabinfo, expargs, exp) of
      (InLHS _, [IPrimVal _ v], Just ty) =>
        pure (toMaybe (isPrimName !getPrimitiveNames !(getFullName n)) (v, ty))
      _ => pure Nothing

    isUndecided : Error -> Bool
    isUndecided (BadDotPattern {}) = True
    isUndecided _ = False

checkApp rig elabinfo nest env fc fn expargs autoargs namedargs exp
   = do (fntm, fnty_in) <- checkImp rig elabinfo nest env fn Nothing
        fnty <- getNF fnty_in
        (head, settle) <- applicationHead (elabMode elabinfo) rig fc fntm fnty_in
        app <- checkAppWith rig elabinfo nest env fc exp head fnty expargs autoargs namedargs Unread
        (tm, ty) <- guardSpine rig env fc app
        pure (settle tm, ty)
