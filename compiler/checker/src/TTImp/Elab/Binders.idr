-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Binders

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
dropName : Name -> NestedNames vars -> NestedNames vars
dropName n nest =
  if isNil (names nest) then nest else { names $= drop } nest
  where
    drop : List (Name, a) -> List (Name, a)
    drop [] = []
    drop ((x, y) :: xs) = if x == n then drop xs else (x, y) :: drop xs

data ScopeBinder = ScopePi | ScopeLam

-- O(1) syntactic check: when `ty` contains no metavariable (`Ty`, `Con`,
-- `Var g a`, `Tm g a` in `stlc10k`), `nfOpts withHoles` + `quoteCleared` is an
-- identity traversal and is skipped completely.
hasAnyMeta : Term vars -> Bool
hasAnyMeta tm = not (IntMap.isEmpty (termMetas IntMap.empty tm))

extendScope : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              ScopeBinder -> FC -> RigCount -> PiInfo (Term vars) ->
              (n : Name) -> NestedNames vars -> Env Term vars -> Term vars ->
              Core (Env Term (n :: vars), NestedNames (n :: vars))
extendScope kind fc rig info n nest env ty = do
  held <- if not (hasAnyMeta ty)
            then pure ty
            else do defs <- get Ctxt
                    quoteCleared defs env !(nfOpts withHoles defs env ty)
  let b = case kind of
            ScopePi  => Pi fc rig info held
            ScopeLam => Lam fc rig info held
      nest' = if isNil (names nest) then MkNested [] else weaken (dropName n nest)
  pure (b :: env, nest')

checkRig : RigCount -> RigCount
checkRig r = if isErased r then erased else linear

isCaseBlock : DelayReason -> Bool
isCaseBlock CaseBlock = True
isCaseBlock _ = False

-- O(1)-amortized guards avoiding double `attempt [dl, e]` + `runDelays` on
-- ordinary non-linear `let` bindings that contain no `case` block.
hasLinearInEnv : Env Term vars -> Bool
hasLinearInEnv [] = False
hasLinearInEnv (b :: bs) = isLinear (multiplicity b) || hasLinearInEnv bs

rawMayHaveCase : RawImp -> Bool
rawMayHaveCase (ICase {}) = True
rawMayHaveCase (IUpdate {}) = True
rawMayHaveCase (IApp _ f a) = rawMayHaveCase f || rawMayHaveCase a
rawMayHaveCase (IAutoApp _ f a) = rawMayHaveCase f || rawMayHaveCase a
rawMayHaveCase (INamedApp _ f _ a) = rawMayHaveCase f || rawMayHaveCase a
rawMayHaveCase (ILam _ _ _ _ _ s) = rawMayHaveCase s
rawMayHaveCase (ILet _ _ _ _ _ v s) = rawMayHaveCase v || rawMayHaveCase s
rawMayHaveCase (ILocal _ _ s) = rawMayHaveCase s
rawMayHaveCase (IAlternative _ _ as) = any rawMayHaveCase as
rawMayHaveCase (ITypeOrValue {}) = True
rawMayHaveCase (IRunElab {}) = True
rawMayHaveCase _ = False

parameters {vars : Scope}
           {auto c : Ref Ctxt Defs}
           {auto u : Ref UST UState}
           {auto dl : Ref DLY DelayedElabs}
           {auto e : Ref EST EState}
           {auto s : Ref Syn SyntaxInfo}
           {auto o : Ref ROpts REPLOpts}

  checkPiInfo : RigCount -> ElabInfo -> NestedNames vars -> Env Term vars ->
                PiInfo RawImp -> Term vars -> Core (PiInfo (Term vars))
  checkPiInfo _ _ _ _ Explicit _ = pure Explicit
  checkPiInfo _ _ _ _ Implicit _ = pure Implicit
  checkPiInfo _ _ _ _ AutoImplicit _ = pure AutoImplicit
  checkPiInfo rig elabinfo nest env (DefImplicit t) tyv = do
    (tv, _) <- check rig (clearContHint elabinfo) nest env t (Just (gnf env tyv))
    pure (DefImplicit tv)

  export
  checkPi : RigCount -> ElabInfo ->
            NestedNames vars -> Env Term vars ->
            FC -> RigCount -> PiInfo RawImp -> (n : Name) ->
            (argTy : RawImp) -> (retTy : RawImp) ->
            (expTy : Maybe (Glued vars)) ->
            Core (Term vars, Glued vars)
  checkPi rig elabinfo nest env fc rigf info n argTy retTy expTy = do
    let infoClean = clearContHint elabinfo
        pirig = case elabMode infoClean of
                  InLHS _ => rig
                  _ => erased
    tyu <- uniVar
    (tyv, _) <- check pirig infoClean nest env argTy (Just (gType fc tyu))
    info' <- checkPiInfo rigf infoClean nest env info tyv
    (env', nest') <- extendScope ScopePi fc rigf info' n nest env tyv
    scu <- uniVar
    (scopev, _) <- inScope fc env' (check pirig infoClean nest' env' retTy (Just (gType fc scu)))
    piu <- uniVar
    checkExp rig infoClean env fc
             (Bind fc n (Pi (getFC argTy) rigf info' tyv) scopev)
             (gType fc piu) expTy

  inferLambda : RigCount -> ElabInfo ->
                NestedNames vars -> Env Term vars ->
                FC -> RigCount -> PiInfo RawImp -> (n : Name) ->
                (argTy : RawImp) -> (scope : RawImp) ->
                (expTy : Maybe (Glued vars)) ->
                Core (Term vars, Glued vars)
  inferLambda rig elabinfo nest env fc rigl info n argTy scope expTy = do
    let infoClean = clearContHint elabinfo
    rigb_in <- case expTy of
                 Nothing => pure top
                 Just expty => do
                   defs <- get Ctxt
                   tynf <- liftNbE (whnfView defs env !(getNF expty))
                   pure $ case tynf of
                            NBind _ _ (Pi _ rigp _ _) _ => rigp
                            _ => top
    let rigb = rigb_in `min` rigl
    uni <- uniVar
    (tyv, _) <- check erased infoClean nest env argTy (Just (gType fc uni))
    info' <- checkPiInfo rigl infoClean nest env info tyv
    (env', nest') <- extendScope ScopeLam fc rigb info' n nest env tyv
    (scopev, scopet) <- inScope fc env' (check rig infoClean nest' env' scope Nothing)
    let lamty = gnf env (Bind fc n (Pi fc rigb info' tyv) !(getTerm scopet))
    checkExp rig infoClean env fc (Bind fc n (Lam fc rigb info' tyv) scopev) lamty expTy

  -- Matches `NBind` directly in `NF` / `VGlue` instead of quoting the entire
  -- remaining `Pi` telescope (`O(d²)` -> `O(d)` on 14-arg `stlc10k` lambdas!),
  -- and skips `solveConstraints` when `ust.constraints` is empty.
  export
  checkLambda : RigCount -> ElabInfo ->
                NestedNames vars -> Env Term vars ->
                FC -> RigCount -> PiInfo RawImp -> (n : Name) ->
                (argTy : RawImp) -> (scope : RawImp) ->
                (expTy : Maybe (Glued vars)) ->
                Core (Term vars, Glued vars)
  checkLambda rig_in elabinfo nest env fc rigl info n argTy scope Nothing =
    inferLambda (checkRig rig_in) elabinfo nest env fc rigl info n argTy scope Nothing
  checkLambda rig_in elabinfo nest env fc rigl info n argTy scope (Just expty_in) = do
    let rig = checkRig rig_in
        solvemode = if onLHS (elabMode elabinfo) then inLHS else inTerm
    ust0 <- get UST
    unless (IntMap.isEmpty (constraints ust0)) $
      solveConstraints solvemode Normal
    defs <- get Ctxt
    expnf <- liftNbE (whnfView defs env !(getNF expty_in))
    case expnf of
      NBind _ _ (Pi fc' rigp _ pty) psc => do
        let infoClean = clearContHint elabinfo
        uni <- uniVar
        (tyv, _) <- check erased infoClean nest env argTy (Just (gType fc uni))
        info' <- checkPiInfo rigl infoClean nest env info tyv
        let rigb = rigl `min` rigp
        lambdaUnifyResult <- convert fc infoClean env (gnf env tyv) (GlueClosure env pty)
        (env', nest') <- extendScope ScopeLam fc rigb info' n nest env tyv
        defs' <- get Ctxt
        bodyNF <- applyScope defs' psc (toClosure defaultOpts env' (Local fc' (Just False) (MkIx 0)))
        bodyHint <- case elabinfo.contHint of
          PendingCont head (_ ** resTm) => do
            -- Verify the codomain is independent of the lambda binder and equals `resTm`
            -- (`tests/elab-expected-overload-priority`).
            pscTm <- quoteType defs' env' bodyNF
            case shrink pscTm (Drop Refl) of
              Just ret => pure (if eqTerm ret resTm then ActiveResult head else NoContHint)
              Nothing  => pure NoContHint
          _ => pure NoContHint
        let bodyInfo = { contHint := bodyHint } infoClean
        (scopev, scopet) <- inScope fc env'
                              (check rig bodyInfo nest' env' scope (Just (glueBack env' bodyNF)))
        when (rigb /= rigp) $ do
          dErr <- get Ctxt
          origPi <- quoteType dErr env expnf
          let elabPi = Bind fc n (Pi fc' rigb info' tyv) !(getTerm scopet)
          throw (CantConvert fc (gamma dErr) env elabPi origPi)
        let lamTerm = Bind fc n (Lam fc' rigb info' tyv) scopev
        ust <- get UST
        case constraints lambdaUnifyResult >>= stillOpen (constraints ust) of
          Nothing => pure (lamTerm, expty_in)
          Just waiting => do
            elabPi <- Bind fc n (Pi fc' rigb info' tyv) <$> getTerm scopet
            ctm <- newConstant fc rig env lamTerm elabPi waiting
            pure (ctm, gnf env elabPi)
      _ => inferLambda rig elabinfo nest env fc rigl info n argTy scope (Just expty_in)

  export
  checkLet : RigCount -> ElabInfo ->
             NestedNames vars -> Env Term vars ->
             FC -> (lhsFC : FC) -> RigCount -> (n : Name) ->
             (nTy : RawImp) -> (nVal : RawImp) -> (scope : RawImp) ->
             (expTy : Maybe (Glued vars)) ->
             Core (Term vars, Glued vars)
  checkLet rigc_in elabinfo nest env fc _ rigl n nTy nVal scope expty = do
    let rigc = checkRig rigc_in
        infoClean = clearContHint elabinfo
    uni <- uniVar
    let ann = case (nTy, nVal) of
                (Implicit {}, IDelay dfc _) => IDelayed dfc LLazy nTy
                _ => nTy
    (tyv, _) <- check erased infoClean nest env ann (Just (gType fc uni))
    let valRig = rigl |*| rigc
        valExp = Just (gnf env tyv)
    ((valv, inferred), rigb) <-
      if not (hasLinearInEnv env) && not (rawMayHaveCase nVal)
        then do
          -- Fast path: no linear variable in `env` and no `case` in `nVal` ->
          -- `misusesLinear` and `isCaseBlock` are impossible; skip double `attempt`!
          res <- if preciseInf infoClean
                   then Right <$> check valRig infoClean nest env nVal valExp
                   else attempt [dl, e] (check valRig ({ preciseInf := True } infoClean) nest env nVal valExp)
          case res of
            Right v => pure (v, valRig)
            Left _  => (, valRig) <$> check valRig infoClean nest env nVal valExp
        else do
          valRes <- attempt [dl, e] $
                      runDelays isCaseBlock $ attempt [dl, e] $
                        check valRig ({ preciseInf := True } infoClean) nest env nVal valExp
          let again : (same : Bool) -> Error -> Core ((Term vars, Glued vars), RigCount)
              again same err =
                if misusesLinear err
                  then (, linear) <$> runDelays {keep = pure . needsType} isCaseBlock
                                        (check linear infoClean nest env nVal valExp)
                  else if same then throw err
                  else (, valRig) <$> check valRig infoClean nest env nVal valExp
          case valRes of
            Right (Right v) => pure (v, valRig)
            Right (Left err) => again (preciseInf infoClean) err
            Left err => again False err
    case ann of
      Implicit {} => do
        defs <- get Ctxt
        infNF <- liftNbE (whnfView defs env !(getNF inferred))
        case infNF of
          NDelayed {} => ignore $ convert fc infoClean env inferred (gnf env tyv)
          _ => pure ()
      _ => pure ()
    (env', nest') <- extendScope ScopeLam fc rigb Explicit n nest env tyv
    -- Retires `GlueTail` via O(1) `weakenGlued` (0 AST copy unless `getTerm` forced).
    expScope <- traverseOpt (weakenGlued (suc zero) env') expty
    (scopev, gscopet) <- inScope fc env' (check rigc elabinfo nest' env' scope expScope)
    let close = Bind fc n (Let fc rigb valv tyv)
    ty <- maybe (gnf env . close <$> getTerm gscopet) pure expty
    pure (close scopev, ty)
