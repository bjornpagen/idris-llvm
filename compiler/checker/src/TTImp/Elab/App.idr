-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.App

import Core.Case.CaseTree
import Core.Env
import Core.Meta.Store
import Core.Normalise
import Core.TT.Var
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
import Libraries.Data.NatSet

%default covering

-- Level-indexed `linearUsed` (`lvl = lengthInt env - 1 - ix`) + `gnfTail`
-- retiring `GlueTail` (0 `weakenNs` AST copy on local lookup!).
getNameType : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto e : Ref EST EState} ->
              ElabMode ->
              RigCount -> Env Term vars ->
              FC -> Name ->
              Core (Term vars, Glued vars)
getNameType elabMode rigc env fc x =
  case defined x env of
    Just (MkBinderTail same shift b v) => do
      let rigb = multiplicity b
      rigSafe rigb rigc
      when (isLinear rigb && not (isErased rigc)) $ do
        let lvl = lengthInt env - 1 - v.varIx.unIx
        update EST { linearUsed $= NatSet.insertInt lvl }
      pure (localOf fc (Just (isLet b)) v, gnfTail same shift env (binderType b))
    Nothing => do
      defs <- get Ctxt
      [(_, i, def)] <- lookupCtxtName x (gamma defs)
        | ns => ambiguousName fc x (map fst ns)
      whenJust (checkVisibility defs fc def) throw
      when (not (onLHS elabMode)) (checkDeprecation fc def)
      rigSafe (multiplicity def) rigc
      pure (Ref fc (getDefNameType def) (Resolved i), GlueClosed env [] def.type)
  where
    rigSafe : RigCount -> RigCount -> Core ()
    rigSafe lhs rhs = when (lhs < rhs) (throw (LinearMisuse fc !(getFullName x) lhs rhs))

    checkDeprecation : FC -> GlobalDef -> Core ()
    checkDeprecation lfc gdef =
      when (Deprecate `elem` gdef.flags) $
        recordWarning $
          Deprecated lfc
            "\{show gdef.fullname} is deprecated and will be removed in a future version."
            (Just (lfc, gdef.fullname))

getVarType : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto e : Ref EST EState} ->
             ElabMode ->
             RigCount -> NestedNames vars -> Env Term vars ->
             FC -> Name ->
             Core (Term vars, Glued vars)
getVarType elabMode rigc nest env fc x =
  if isNil (names nest)
    then getNameType elabMode rigc env fc x
    else case lookup x (names nest) of
           Nothing => getNameType elabMode rigc env fc x
           Just (nestn, app) => do
             defs <- get Ctxt
             let n' = fromMaybe x nestn
             Just ndef <- lookupCtxtExact n' (gamma defs)
               | Nothing => throw (UndefinedName fc n')
             let tm = nestedTerm app fc (getDefNameType ndef)
             whenJust (checkVisibility defs fc ndef) throw
             pure (tm, GlueClosed env (getArgs tm) ndef.type)

export
findNamed : Name -> List (Name, a) -> Maybe ((Name, a), List (Name, a))
findNamed n = findAndDeleteBy ((== n) . fst)

export
findBindAllExpPattern : List (Name, a) -> Maybe a
findBindAllExpPattern = lookup (UN Underscore)

isImplicitAs : RawImp -> Bool
isImplicitAs (IAs _ _ UseLeft _ (Implicit {})) = True
isImplicitAs _ = False

isBindAllExpPattern : Name -> Bool
isBindAllExpPattern (UN Underscore) = True
isBindAllExpPattern _ = False

data Rest = Unread | Known Bool | Unfit Bool

needsDelayExpr : {auto c : Ref Ctxt Defs} -> RawImp -> Core Bool
needsDelayExpr (IVar _ n) = do
  defs <- get Ctxt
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

-- Replaces `GlueContinuation`: returns `PendingCont head (vars ** resTm)` on `ElabInfo`
-- so `Glued` carries zero continuation constructors (`tests/elab-expected-overload-priority`).
continuationHint : {vars : _} -> {auto c : Ref Ctxt Defs} ->
                   ElabInfo -> Maybe (Glued vars) -> ScopeClosure vars -> NF vars ->
                   Env Term vars -> Core ContHint
continuationHint {vars} elabinfo (Just expected) (Evaluating _ _ _ _ body []) result@(NApp _ (NMeta {}) (_ :: _)) env =
  case elabinfo.elabMode of
    InExpr => do
      let True = foldDependencies (\_, _ => id) (\i, free => free && i /= 0) 0 True body
            | False => pure NoContHint
      defs <- get Ctxt
      mHead <- case elabinfo.contHint of
                 ActiveResult h => pure (Just h)
                 _ => do
                   expNF <- liftNbE (whnfView defs env !(getNF expected))
                   pure $ case expNF of
                            NTCon _ h _ _ => Just h
                            _ => Nothing
      case mHead of
        Nothing => pure NoContHint
        Just head => do
          resTm <- quoteType defs env result
          pure (PendingCont head (vars ** resTm))
    _ => pure NoContHint
continuationHint _ _ _ _ _ = pure NoContHint

checkValidPattern : {vars : Scope} ->
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    {auto e : Ref EST EState} ->
                    ElabMode -> RigCount -> Env Term vars -> FC ->
                    (Term vars, Glued vars) ->
                    Core (Term vars, Glued vars)
checkValidPattern (InLHS _) rig env fc (tm, ty) = case tm of
  Bind _ _ (Lam {}) _ => registerDot rig env fc NotConstructor tm ty
  _ => pure (tm, ty)
checkValidPattern _ _ _ _ res = pure res

data ImplicitPi : PiInfo t -> Type where
  IsImp  : ImplicitPi Implicit
  IsAuto : ImplicitPi AutoImplicit
  IsDef  : ImplicitPi (DefImplicit aval)

data ImplicitMatch = PlicityMatched | TryPreciseInf | SynthesizeImplicit

metavarImp : ElabMode -> Bool
metavarImp (InLHS _) = True
metavarImp InTransform = True
metavarImp _ = False

matchExpectedImplicit : {vars : Scope} -> {auto c : Ref Ctxt Defs} ->
                        Defs -> Env Term vars -> Bool ->
                        (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                        NF vars -> Core ImplicitMatch
matchExpectedImplicit _ _ _ Implicit _ (NBind _ _ (Pi _ _ Implicit _) _) = pure PlicityMatched
matchExpectedImplicit _ _ precise Implicit _ _ = pure (if precise then TryPreciseInf else SynthesizeImplicit)
matchExpectedImplicit _ _ _ AutoImplicit _ (NBind _ _ (Pi _ _ AutoImplicit _) _) = pure PlicityMatched
matchExpectedImplicit _ _ _ AutoImplicit _ _ = pure SynthesizeImplicit
matchExpectedImplicit defs env _ (DefImplicit aval) _ (NBind _ _ (Pi _ _ (DefImplicit aval') _) _) =
  pure (if !(convert defs env aval aval') then PlicityMatched else SynthesizeImplicit)
matchExpectedImplicit _ _ _ (DefImplicit _) _ _ = pure SynthesizeImplicit

-- Separates LHS `leftToUnification` (`marks`) from `addBindIfUnsolved`
-- (`allowsBindIfUnsolved` == `False` on every RHS, killing 100% of RHS leaks!).
mkImplicitMeta : {vars : Scope} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 {auto e : Ref EST EState} ->
                 ElabInfo -> Env Term vars -> FC -> Defs ->
                 PiInfo (Term vars) -> RigCount -> Term vars -> Name -> Closure vars ->
                 Core (Term vars)
mkImplicitMeta elabinfo env fc defs info argRig tm x aty = do
  nm <- genMVName x
  metaty <- quoteType defs env aty
  (mid, metaval) <- metaVarWithId fc argRig env nm metaty
  let markLHS = onLHS (elabMode elabinfo) && (case info of Implicit => bindingVars elabinfo; _ => True)
  when markLHS $
    update EST (leftToUnification (elabMode elabinfo) nm)
  when (allowsBindIfUnsolved elabinfo) $
    update EST (addBindIfUnsolved mid nm (getLoc (getFn tm)) argRig info env metaval metaty)
  pure metaval

mkImplicitArg : {vars : Scope} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {auto e : Ref EST EState} ->
                ElabInfo -> NestedNames vars -> Env Term vars ->
                FC -> Defs ->
                (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                RigCount -> Term vars -> Name -> Closure vars ->
                Core (Term vars)
mkImplicitArg elabinfo _ env fc defs Implicit _ argRig tm x aty =
  mkImplicitMeta elabinfo env fc defs Implicit argRig tm x aty
mkImplicitArg elabinfo nest env fc defs AutoImplicit _ argRig tm x aty =
  if metavarImp (elabMode elabinfo)
    then mkImplicitMeta elabinfo env fc defs AutoImplicit argRig tm x aty
    else do
      nm <- genMVName x
      metaty <- quoteType defs env aty
      est <- get EST
      searchVar fc argRig (Resolved est.defining) env nest nm metaty
mkImplicitArg elabinfo _ env fc defs (DefImplicit arg) _ argRig tm x aty =
  if metavarImp (elabMode elabinfo)
    then mkImplicitMeta elabinfo env fc defs AutoImplicit argRig tm x aty
    else quoteCleared defs env arg

checkedArg : Int -> Term vars -> Term vars -> Term vars
checkedArg i value (App loc f arg@(Meta _ _ j _)) =
  if i == j then App loc f value else App loc (checkedArg i value f) arg
checkedArg i value (App loc f arg) = App loc (checkedArg i value f) arg
checkedArg _ _ tm = tm

data Spine : Scoped where
  Applied : Term vars -> Glued vars -> Maybe Postponed -> Spine vars

ready : (Term vars, Glued vars) -> Spine vars
ready (tm, ty) = Applied tm ty Nothing

guardSpine : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             RigCount -> Env Term vars -> FC -> Spine vars -> Core (Term vars, Glued vars)
guardSpine _ _ _ (Applied tm ty Nothing) = pure (tm, ty)
guardSpine rig env fc (Applied tm ty (Just cs)) = do
  guarded <- newConstant fc rig env tm !(getTerm ty) cs
  pure (guarded, ty)

settleArg : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            ElabInfo -> Env Term vars -> FC -> (idx : MetaId) -> (metaval, argv : Term vars) ->
            Spine vars -> Core (Spine vars)
settleArg elabinfo env fc idx metaval argv spine@(Applied tm gty pending) = do
  ok <- solveIfUndefined env metaval argv
  let settled = case elabMode elabinfo of
                  InType => Applied (checkedArg idx argv tm) gty pending
                  _ => spine
  if ok
    then pure settled
    else do
      res <- convert fc (clearContHint elabinfo) env (gnf env metaval) (gnf env argv)
      case constraints res of
        Just cs => do
          let checked = if onLHS (elabMode elabinfo) then checkedArg idx argv tm else tm
          pure (Applied checked gty !(joinPostponed pending (Just cs)))
        Nothing => do
          revised <- updateSolution env metaval argv
          when (not revised && !(isCurrentHole idx)) $
            throw (CantConvert fc (gamma !(get Ctxt)) env metaval argv)
          pure settled

data CheckingArg : Type where

parameters {vars : Scope}
           {auto c : Ref Ctxt Defs}
           {auto u : Ref UST UState}
           {auto dl : Ref DLY DelayedElabs}
           {auto e : Ref EST EState}
           {auto s : Ref Syn SyntaxInfo}
           {auto o : Ref ROpts REPLOpts}
           (rig : RigCount)
           (elabinfo : ElabInfo)
           (nest : NestedNames vars)
           (env : Env Term vars)
           (fc : FC)
           (expty : Maybe (Glued vars))

  finishApp : Term vars -> NF vars -> List RawImp -> List (Name, RawImp) -> Rest ->
              Core (Spine vars)
  finishApp tm ty autoargs namedargs rest = do
    let True = all isImplicitAs (autoargs ++ map snd (filter (not . isBindAllExpPattern . fst) namedargs))
          | False => throw (InvalidArgs fc env (case rest of
               { Known True => []; Unfit True => []; _ => map (const (knownUN KAutoMark)) autoargs ++ map fst namedargs }) tm)
    ready <$> checkExp rig (clearContHint elabinfo) env fc tm (glueBack env ty) expty

  mutual
    checkImplicitApp : (pinfo : PiInfo (Closure vars)) -> (0 _ : ImplicitPi pinfo) ->
                       RigCount -> (fntm : Term vars) -> (fnty : NF vars) ->
                       Name -> Closure vars -> ScopeClosure vars ->
                       (expargs : List RawImp) ->
                       (autoargs : List RawImp) ->
                       (namedargs : List (Name, RawImp)) ->
                       Rest ->
                       Core (Spine vars)
    checkImplicitApp pinfo prf argRig tm ty x aty sc expargs autoargs namedargs rest =
      case (findNamed x namedargs, expargs, autoargs, namedargs, expty) of
        (Just ((_, arg), namedargs'), _) =>
          checkRestApp argRig tm x aty sc arg expargs autoargs namedargs' rest
        (Nothing, [], [], [], Just expty_in) => do
          defs <- get Ctxt
          exptyNF <- liftNbE (whnfView defs env !(getNF expty_in))
          case !(matchExpectedImplicit defs env (preciseInf elabinfo) pinfo prf exptyNF) of
            PlicityMatched => finishApp tm ty [] [] rest
            TryPreciseInf => recover [dl, e] (finishApp tm ty [] [] rest) (\_ => synthesize)
            SynthesizeImplicit => synthesize
        _ => synthesize
      where
        synthesize : Core (Spine vars)
        synthesize = do
          defs <- get Ctxt
          argtm <- mkImplicitArg elabinfo nest env fc defs pinfo prf argRig tm x aty
          fnty <- applyScope defs sc (toClosure defaultOpts env argtm)
          checkAppWith (App fc tm argtm) fnty expargs autoargs namedargs rest

    -- Skips useless out-of-order deferral (`newRef CheckingArg`, `attempt`,
    -- `quoteType`, `argVar`, `nf`, `settleArg`) when nothing remains after `arg`
    -- (`isNothing expty && null expargs && null autoargs && null namedargs`).
    checkRestApp : RigCount -> (fntm : Term vars) -> Name ->
                   (aty : Closure vars) -> (sc : ScopeClosure vars) ->
                   (arg : RawImp) ->
                   (expargs : List RawImp) ->
                   (autoargs : List RawImp) ->
                   (namedargs : List (Name, RawImp)) ->
                   Rest ->
                   Core (Spine vars)
    checkRestApp argRig tm x aty sc arg expargs autoargs namedargs known = do
      defs <- get Ctxt
      let ordinary = GlueClosure env aty
          hasAfter = isJust expty || not (isNil expargs && isNil autoargs && isNil namedargs)
      (rest, argHint) <- case known of
        Unread =>
          if not hasAfter
            then pure (Unread, NoContHint)
            else do
              sc' <- liftNbE (whnfView defs env !(applyScope defs sc (toClosure defaultOpts env (Erased fc Placeholder))))
              False <- concrete defs env sc' | True => pure (Known False, NoContHint)
              let (ILam _ _ Explicit _ _ (IApp {}), [], [], []) = (arg, expargs, autoargs, namedargs)
                    | _ => pure (Unread, NoContHint)
              pure (Unread, !(continuationHint elabinfo expty sc sc' env))
        _ => pure (known, NoContHint)
      let argInfo = { topLevel := False, contHint := argHint } elabinfo
      untyped <- if not hasAfter then pure False else case rest of
                   Known _ => isHoleApp <$> (liftNbE (whnfView defs env !(evalClosure defs aty)))
                   _ => pure False
      shouldDelay <- if not hasAfter then pure False
                     else if untyped then pure True
                     else needsDelay (elabMode elabinfo) rest arg
      if shouldDelay
        then do
          inArg <- newRef CheckingArg False
          res <- attempt [dl, e] $ do
            defs0 <- get Ctxt
            nm <- genMVName x
            metaty <- quoteType defs0 env aty
            (idx, metaval) <- argVar (getFC arg) argRig env nm metaty
            fnty <- applyScope defs0 sc (toClosure defaultOpts env metaval)
            whole <- checkAppWith (App fc tm metaval) fnty expargs autoargs namedargs
                       (case rest of { Known _ => Known True; _ => rest })
            defs1 <- get Ctxt
            aty' <- liftNbE (whnfView defs1 env !(nf defs1 env metaty))
            noSolveArg <- case (onLHS (elabMode elabinfo), aty') of
              (True, NApp _ (NMeta _ i _) _) => do
                Just entry <- lookupMeta i | Nothing => pure Nothing
                pure (if isErased entry.rig then Just i else Nothing)
              _ => pure Nothing
            let expected = case metaty of
                             Bind _ _ (Let {}) _ => GlueClosure env (toClosure defaultOpts env metaty)
                             _ => glueBack env aty'
            put CheckingArg {ref = inArg} True
            let runCheck = check argRig argInfo nest env arg (Just expected)
            checked <- maybe runCheck (\i => withNoSolve i runCheck) noSolveArg
            (argv, _) <- checkValidPattern (elabMode elabinfo) argRig env fc checked
            settleArg elabinfo env fc idx metaval argv whole
          case res of
            Right spine => pure spine
            Left err =>
              if !(get CheckingArg {ref = inArg})
                then throw err
                else case (err, rest) of
                  (InvalidArgs _ _ [] _, Known waits) => checkLtoR argInfo ordinary (Unfit waits)
                  (InvalidArgs {}, _) => checkLtoR argInfo ordinary rest
                  _ => throw err
        else checkLtoR argInfo ordinary rest
      where
        checkLtoR : ElabInfo -> Glued vars -> Rest -> Core (Spine vars)
        checkLtoR argInfo argument rest = do
          checked <- check argRig argInfo nest env arg (Just argument)
          (argv, _) <- checkValidPattern (elabMode elabinfo) argRig env fc checked
          defs' <- get Ctxt
          fnty <- applyScope defs' sc (toClosure defaultOpts env argv)
          checkAppWith (App fc tm argv) fnty expargs autoargs namedargs rest

    checkAppWith, checkAppWith' : (fntm : Term vars) -> (fnty : NF vars) ->
                                  (expargs, autoargs : List RawImp) ->
                                  (namedargs : List (Name, RawImp)) -> Rest ->
                                  Core (Spine vars)
    checkAppWith tm tyRaw expargs autoargs namedargs rest = do
      defs <- get Ctxt
      ty <- liftNbE (whnfView defs env tyRaw)
      result@(Applied tm' _ _) <- checkAppWith' tm ty expargs autoargs namedargs rest
      let (True, Ref _ t _, args) = (onLHS (elabMode elabinfo), getFnArgs tm')
            | _ => pure result
      if maybe True (== length args) (isCon t)
        then pure result
        else do
          pair <- guardSpine rig env fc result
          ready <$> registerDot rig env fc UnderAppliedCon (fst pair) (snd pair)

    checkAppWith' tm (NBind _ x (Pi _ rigb Explicit aty) sc) (arg :: expargs') autoargs namedargs rest =
      checkRestApp (rigMult rig rigb) tm x aty sc arg expargs' autoargs namedargs rest
    checkAppWith' tm ty@(NBind _ x (Pi _ rigb Explicit aty) sc) [] autoargs namedargs rest =
      case (findNamed x namedargs, findBindAllExpPattern namedargs) of
        (Just ((_, arg), namedargs'), _) =>
          checkRestApp (rigMult rig rigb) tm x aty sc arg [] autoargs namedargs' rest
        (Nothing, Just arg) =>
          checkRestApp (rigMult rig rigb) tm x aty sc arg [] autoargs namedargs rest
        (Nothing, Nothing) => finishApp tm ty autoargs namedargs rest
    checkAppWith' tm (NDelayed dfc r tyInner) expargs autoargs namedargs rest = do
      defs <- get Ctxt
      tyForced <- liftNbE (whnfView defs env tyInner)
      case tyForced of
        ty@(NBind _ _ (Pi _ _ i _) _) =>
          if onLHS (elabMode elabinfo)
            then do
              when (isImplicit i) (throw (LazyImplicitFunction fc))
              unless (isNil expargs && isNil autoargs && isNil namedargs) (throw (LazyPatternVar fc))
              Applied tm' gfty pending <- checkAppWith' tm ty expargs autoargs namedargs rest
              fty <- getTerm gfty
              pure (Applied tm' (gnf env (TDelayed dfc r fty)) pending)
            else checkAppWith' (TForce dfc r tm) ty expargs autoargs namedargs rest
        _ => finishApp tm (NDelayed dfc r tyForced) autoargs namedargs rest
    checkAppWith' tm (NBind _ x (Pi _ rigb AutoImplicit aty) sc) expargs (arg :: autoargs') namedargs rest =
      checkRestApp (rigMult rig rigb) tm x aty sc arg expargs autoargs' namedargs rest
    checkAppWith' tm ty@(NBind _ x (Pi _ rigb Implicit aty) sc) expargs autoargs namedargs rest =
      checkImplicitApp Implicit IsImp (rigMult rig rigb) tm ty x aty sc expargs autoargs namedargs rest
    checkAppWith' tm ty@(NBind _ x (Pi _ rigb AutoImplicit aty) sc) expargs [] namedargs rest =
      checkImplicitApp AutoImplicit IsAuto (rigMult rig rigb) tm ty x aty sc expargs [] namedargs rest
    checkAppWith' tm ty@(NBind _ x (Pi _ rigb pinfo@(DefImplicit _) aty) sc) expargs autoargs namedargs rest =
      checkImplicitApp pinfo IsDef (rigMult rig rigb) tm ty x aty sc expargs autoargs namedargs rest
    checkAppWith' tm ty (arg :: expargs') autoargs namedargs rest = do
      argn <- genName (known KargTy)
      retn <- genName (known KretTy)
      ulvl <- uniVar
      argTy <- metaVar fc erased env argn (TType fc ulvl)
      retTy <- metaVar fc erased env retn (TType fc ulvl)
      (argv, _) <- check rig (clearContHint elabinfo) nest env arg (Just (gnf env argTy))
      let fntm = App fc tm argv
      defs <- get Ctxt
      fnty <- nf defs env retTy
      let expfnty = gnf env (Bind fc argn (Pi fc top Explicit argTy) (weaken retTy))
      Applied body ty' pending <- checkAppWith fntm fnty expargs' autoargs namedargs rest
      cres <- Check.convert fc (clearContHint elabinfo) env (glueBack env ty) expfnty
      pure (Applied body ty' !(joinPostponed pending (constraints cres)))
    checkAppWith' tm ty [] autoargs namedargs rest =
      finishApp tm ty autoargs namedargs rest

total
heldHead : FC -> Name -> (q : RigCount) -> (0 _ : isErased q = False) ->
           Term vs -> Term vs -> Term vs
heldHead fc n q _ fn ty = Bind fc n (Let fc q fn ty) (Local fc (Just True) (MkIx 0))

total
literalSpine : Name -> Term vs -> Term vs
literalSpine n (App fc f a@(PrimVal {})) = App fc (literalSpine n f) a
literalSpine n (App fc f a@(TType {})) = App fc (literalSpine n f) a
literalSpine n tm@(Bind _ k (Let _ _ f _) (Local _ _ ix)) =
  if ix.unIx == 0 && n == k then f else tm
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
           {auto e : Ref EST EState} ->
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

data OwnHoles : Type where

-- W3.1a: O(1) `elaborationHole defs i` (`MetaEntry`) with `origName` kept so
-- `joinHoles` never touches `defs.gamma` (`#522` Catch #2).
ownHoles : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
           {auto own : Ref OwnHoles (List (MetaId, Name, MetaId))} -> Term vars -> Core (Term vars)
ownHoles = mapTermM ownHole
  where
    isPV : Name -> Bool
    isPV (PV {}) = True
    isPV _ = False

    ownHole : {vs : _} -> Term vs -> Core (Term vs)
    ownHole hole@(Meta fc _ i args) = do
      Nothing <- lookup i <$> get OwnHoles
        | Just (nm, idx) => pure (Meta fc nm idx args)
      defs <- get Ctxt
      Just entry <- elaborationHole defs i | Nothing => pure hole
      let False = isPV entry.name | True => pure hole
      let True = isUnsolvedMeta entry | False => pure hole
      nm <- genMVName (dropNS entry.name)
      (idx, _) <- newMeta fc entry.rig Env.empty nm (metaEntryTypeTerm entry) entry.kind entry.noCycles
      update OwnHoles ((i, entry.name, idx) ::)
      pure (Meta fc nm idx args)
    ownHole tm = pure tm

joinHoles : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> FC -> List (MetaId, Name, MetaId) -> Core ()
joinHoles fc = traverse_ $ \(i, origName, idx) =>
  ignore (publishHoleAlias fc idx origName i)

valuePattern : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
               {auto e : Ref EST EState} ->
               (waited : Bool) -> (undecided : Error) -> RigCount -> ElabInfo -> Env Term vars -> FC ->
               NF vars -> (expected : Glued vars) -> Core (Maybe (Term vars, Glued vars))
valuePattern waited undecided rig elabinfo env fc valRaw exp = do
  defs <- get Ctxt
  val <- liftNbE (whnfView defs env valRaw)
  case val of
    NDelay _ _ _ v => valuePattern waited undecided rig elabinfo env fc !(evalClosure defs v) exp
    NPrimVal {} => constant val
    NType {} => constant val
    NDCon _ n t a args => do
      AsCount <- literalFormOf !(getNF exp)
        | _ => constructor (DataCon t a) n a args
      Nothing <- literalCountIn defs !(quote defs env val)
        | Just _ => constant val
      constructor (DataCon t a) n a args
    NTCon _ n a args => constructor (TyCon a) n a args
    _ => pure Nothing
  where
    constant : NF vars -> Core (Maybe (Term vars, Glued vars))
    constant val = do
      tm <- quote !(get Ctxt) env val
      let cty : Glued vars = case val of
            NPrimVal _ c => gnf env (primValType fc c)
            NType _ _ => gType fc (MN (known Ktop) 0)
            _ => exp
      Just <$> checkExp rig (clearContHint elabinfo) env fc tm cty (Just exp)

    applied : Term vars -> NF vars -> List (Closure vars) -> Core (Spine vars)
    applied tm tyRaw (arg :: args) = do
      defs <- get Ctxt
      ty <- liftNbE (whnfView defs env tyRaw)
      case ty of
        NBind _ x (Pi _ r _ aty) sc => do
          let argRig = rigMult rig r
          if isErased argRig && maybe False (not . isErased) (isLHS (elabMode elabinfo))
            then do
              p <- mkImplicitMeta elabinfo env fc defs Implicit argRig tm x aty
              applied (App fc tm p) !(applyScope defs sc (toClosure defaultOpts env p)) args
            else do
              (idx, hole) <- argVar fc argRig env !(genMVName x) !(quoteType defs env aty)
              res <- applied (App fc tm hole) !(applyScope defs sc (toClosure defaultOpts env hole)) args
              defs' <- get Ctxt
              let gAty = GlueClosure env aty
              v <- evalClosure defs' arg
              Nothing <- valuePattern waited undecided argRig elabinfo env fc v gAty
                | Just (p, _) => settleArg elabinfo env fc idx hole p res
              unless waited (throw undecided)
              (p, _) <- registerDot argRig env fc NotConstructor !(quote defs' env v) gAty
              settleArg elabinfo env fc idx hole p res
        _ => ready <$> checkExp rig (clearContHint elabinfo) env fc tm (glueBack env ty) (Just exp)
    applied tm ty _ = ready <$> checkExp rig (clearContHint elabinfo) env fc tm (glueBack env ty) (Just exp)

    constructor : NameType -> Name -> Nat -> List (FC, Closure vars) -> Core (Maybe (Term vars, Glued vars))
    constructor nt n a args = do
      defs <- get Ctxt
      Just ty <- lookupTyExact n (gamma defs) | Nothing => throw (UndefinedName fc n)
      if a == length args
        then Just <$> guardSpine rig env fc !(applied (Ref fc nt n) !(nfClosed defs env ty) (map snd args))
        else pure Nothing

literalPattern : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 {auto dl : Ref DLY DelayedElabs} -> {auto e : Ref EST EState} ->
                 {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} ->
                 RigCount -> ElabInfo -> NestedNames vars -> Env Term vars -> FC ->
                 (call : (RawImp, List RawImp, List (Name, RawImp))) -> Constant ->
                 (undecided : Error) -> (waited : Bool) -> Glued vars -> Core (Term vars, Glued vars)
literalPattern rig elabinfo nest env fc (fn, autoargs, namedargs) v undecided waited exp = do
  own <- newRef OwnHoles []
  start <- getNextMetaCtxt
  defs <- get Ctxt
  ty0 <- normaliseHoles defs env !(quoteCleared defs env !(getNF exp))
  ty <- ownHoles (case ty0 of { TDelayed _ _ t => t; _ => ty0 })
  (tm, _) <- checkApp rig ({ elabMode := InExpr, contHint := NoContHint } elabinfo) nest env fc fn
                      [IPrimVal fc v] autoargs namedargs (Just (gnf env ty))
  solveConstraintsAfter start inLHS Normal
  val <- nfOpts ({ running := RunsSharedPrimitives } withAll) !(get Ctxt) env tm
  solveConstraintsAfter start inLHS Defaults
  joinHoles fc !(get OwnHoles)
  Just pat <- valuePattern waited undecided rig elabinfo env fc val exp
    | Nothing => do
        defs' <- get Ctxt
        expNF <- liftNbE (whnfView defs' env !(getNF exp))
        throw $ case expNF of
          NApp _ (NMeta {}) _ =>
            if waited
              then GenericMsg fc "Can't match on the literal \{show v}: its type is not known from the clause"
              else undecided
          _ => undecided
  pure pat

checkApp rig elabinfo nest env fc (IApp fc' fn arg) expargs autoargs namedargs exp =
  checkApp rig elabinfo nest env fc' fn (arg :: expargs) autoargs namedargs exp
checkApp rig elabinfo nest env fc (IAutoApp fc' fn arg) expargs autoargs namedargs exp =
  checkApp rig elabinfo nest env fc' fn expargs (arg :: autoargs) namedargs exp
checkApp rig elabinfo nest env fc (INamedApp fc' fn nm arg) expargs autoargs namedargs exp =
  checkApp rig elabinfo nest env fc' fn expargs autoargs ((nm, arg) :: namedargs) exp
checkApp rig elabinfo nest env fc (IVar fc' n) expargs autoargs namedargs exp = do
  Nothing <- patternLiteral
    | Just (v, exp') => do
        let written = App fc (Ref fc' Func n) (PrimVal fc v)
            undecided = BadDotPattern fc env NotConstructor written written
        delayOnFailure fc rig env exp' isUndecided Ambiguity $ \dl, waited, eTy =>
          literalPattern {dl} rig elabinfo nest env fc (IVar fc' n, autoargs, namedargs) v undecided waited eTy
  (ntm, nty_in) <- getVarType elabinfo.elabMode rig nest env fc' n
  nty <- getNF nty_in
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

checkApp rig elabinfo nest env fc fn expargs autoargs namedargs exp = do
  (fntm, fnty_in) <- checkImp rig (clearContHint elabinfo) nest env fn Nothing
  fnty <- getNF fnty_in
  (head, settle) <- applicationHead (elabMode elabinfo) rig fc fntm fnty_in
  app <- checkAppWith rig elabinfo nest env fc exp head fnty expargs autoargs namedargs Unread
  (tm, ty) <- guardSpine rig env fc app
  pure (settle tm, ty)
