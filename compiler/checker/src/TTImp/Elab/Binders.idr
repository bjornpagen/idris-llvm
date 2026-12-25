-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab.Binders

import Core.Env
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.TTImp

%default covering

-- Drop the name from the nested function declarations. We do this when
-- going into a new scope, so that we're resolving to the most recently
-- bound name.
export
dropName : Name -> NestedNames vars -> NestedNames vars
dropName n nest = { names $= drop } nest
  where
    drop : List (Name, a) -> List (Name, a)
    drop [] = []
    drop ((x, y) :: xs)
        = if x == n then drop xs
             else (x, y) :: drop xs

-- Which binder form enters the local environment: `checkPi` pushes `Pi`,
-- while `checkLambda` (checked or inferred) and `checkLet` push `Lam`
-- (never `Let`, `PVar`, `PLet`, or `PVTy`).
data ScopeBinder = ScopePi | ScopeLam

||| A binder's type as the scope under it holds it: read to its head through
||| the unknowns solved so far, and below its head as the unifier wrote it.
||| An unannotated binder's type is an unknown applied to the whole scope
||| (`?t x0..xk`), solved by the expected domain or by the value; held so,
||| every read of the local, every unknown made under the binder (whose type
||| abstracts the scope) and every search that scans the scope would apply
||| it to the scope again. Below the head, a solution stays named by its
||| unknown, read where a use reaches it: copied out there, a type that
||| holds the one before it twice (`(x, x)` of the last binder's type, n
||| binders deep) would be held as a tree of 2^n leaves. The checked term
||| keeps the binder as it was checked.
extendScope : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              ScopeBinder -> FC -> RigCount -> PiInfo (Term vars) ->
              (n : Name) -> NestedNames vars -> Env Term vars -> Term vars ->
              Core (Env Term (n :: vars), NestedNames (n :: vars))
extendScope kind fc rig info n nest env ty
    = do defs <- get Ctxt
         held <- quoteCleared defs env !(nfOpts withHoles defs env ty)
         let env' : Env Term (n :: vars)
                  = (case kind of
                          ScopePi => Pi fc rig info held
                          ScopeLam => Lam fc rig info held) :: env
         pure (env', weaken (dropName n nest))

-- Body elaboration tracks linear locals in `Lam` and `Let` at `linear`
-- unless the enclosing context is already erased.
checkRig : RigCount -> RigCount
checkRig r = if isErased r then erased else linear

isCaseBlock : DelayReason -> Bool
isCaseBlock CaseBlock = True
isCaseBlock _ = False

parameters {vars : Scope}
           {auto c : Ref Ctxt Defs}
           {auto u : Ref UST UState}
           {auto dl : Ref DLY DelayedElabs}
           {auto e : Ref EST (EState vars)}
           {auto s : Ref Syn SyntaxInfo}
           {auto o : Ref ROpts REPLOpts}

  checkPiInfo : RigCount -> ElabInfo -> NestedNames vars -> Env Term vars ->
                PiInfo RawImp -> Term vars -> Core (PiInfo (Term vars))
  checkPiInfo rig elabinfo nest env Explicit _ = pure Explicit
  checkPiInfo rig elabinfo nest env Implicit _ = pure Implicit
  checkPiInfo rig elabinfo nest env AutoImplicit _ = pure AutoImplicit
  checkPiInfo rig elabinfo nest env (DefImplicit t) tyv
      = do (tv, _) <- check rig elabinfo nest env t (Just (gnf env tyv))
           pure (DefImplicit tv)

  export
  checkPi : RigCount -> ElabInfo ->
            NestedNames vars -> Env Term vars ->
            FC -> RigCount -> PiInfo RawImp -> (n : Name) ->
            (argTy : RawImp) -> (retTy : RawImp) ->
            (expTy : Maybe (Glued vars)) ->
            Core (Term vars, Glued vars)
  checkPi rig elabinfo nest env fc rigf info n argTy retTy expTy
      = do -- Might want to match on the LHS, so use the context rig, otherwise
           -- it's always erased
           let pirig = case elabMode elabinfo of
                            InLHS _ => rig
                            _ => erased
           tyu <- uniVar fc
           (tyv, _) <- check pirig elabinfo nest env argTy (Just (gType fc tyu))
           info' <- checkPiInfo rigf elabinfo nest env info tyv
           (env', nest') <- extendScope ScopePi fc rigf info' n nest env tyv
           scu <- uniVar fc
           (scopev, _) <- inScope fc env' (\e' =>
                            check {e=e'} pirig elabinfo nest' env' retTy (Just (gType fc scu)))
           -- Universes are not stratified, so the function type's
           -- universe constrains neither its domain's nor its scope's.
           piu <- uniVar fc
           checkExp rig elabinfo env fc
                    (Bind fc n (Pi (getFC argTy) rigf info' tyv) scopev)
                    (gType fc piu) expTy

  inferLambda : RigCount -> ElabInfo ->
                NestedNames vars -> Env Term vars ->
                FC -> RigCount -> PiInfo RawImp -> (n : Name) ->
                (argTy : RawImp) -> (scope : RawImp) ->
                (expTy : Maybe (Glued vars)) ->
                Core (Term vars, Glued vars)
  inferLambda rig elabinfo nest env fc rigl info n argTy scope expTy
      = do rigb_in <- case expTy of
                           Nothing => pure top
                           Just expty => do tynf <- getNF expty
                                            pure $ case tynf of
                                                        NBind _ _ (Pi _ rigp _ _) _ => rigp
                                                        _ => top
           let rigb = rigb_in `glb` rigl
           uni <- uniVar fc
           (tyv, _) <- check erased elabinfo nest env argTy (Just (gType fc uni))
           info' <- checkPiInfo rigl elabinfo nest env info tyv
           (env', nest') <- extendScope ScopeLam fc rigb info' n nest env tyv
           (scopev, scopet) <- inScope fc env' (\e' =>
                                 check {e=e'} rig elabinfo nest' env' scope Nothing)
           let lamty = gnf env (Bind fc n (Pi fc rigb info' tyv) !(getTerm scopet))
           logGlue "elab.binder" 5 "Inferred lambda type" lamty
           whenJust expTy (logGlueNF "elab.binder" 5 "Expected lambda type" env)
           checkExp rig elabinfo env fc
                    (Bind fc n (Lam fc rigb info' tyv) scopev)
                    lamty expTy

  export
  checkLambda : RigCount -> ElabInfo ->
                NestedNames vars -> Env Term vars ->
                FC -> RigCount -> PiInfo RawImp -> (n : Name) ->
                (argTy : RawImp) -> (scope : RawImp) ->
                (expTy : Maybe (Glued vars)) ->
                Core (Term vars, Glued vars)
  checkLambda rig_in elabinfo nest env fc rigl info n argTy scope Nothing
      = inferLambda (checkRig rig_in) elabinfo nest env fc rigl info n argTy scope Nothing
  checkLambda rig_in elabinfo nest env fc rigl info n argTy scope (Just expty_in)
      = do let rig = checkRig rig_in
           let solvemode = case elabMode elabinfo of
                                InLHS _ => inLHS
                                _ => inTerm
           solveConstraints solvemode Normal
           expty <- getTerm expty_in
           exptynf <- case expty of
                           Bind _ _ (Pi {}) _ => pure expty
                           _ => do d <- get Ctxt
                                   xnf <- nf d env expty
                                   quoteType d env xnf
           defs <- get Ctxt
           case exptynf of
                Bind bfc bn (Pi fc' rigp _ pty) psc =>
                   do uni <- uniVar fc'
                      (tyv, _) <- check erased elabinfo nest env argTy (Just (gType fc uni))
                      info' <- checkPiInfo rigl elabinfo nest env info tyv
                      let originalPiType = Bind fc bn (Pi fc' rigp info' pty) psc
                      let rigb = rigl `glb` rigp
                      lambdaUnifyResult <- convert fc elabinfo env (gnf env tyv) (gnf env pty)
                      (env', nest') <- extendScope ScopeLam fc rigb info' n nest env tyv
                      pscnf <- normaliseHoles defs env' $ compat psc
                      (scopev, scopet) <- inScope fc env' (\e' =>
                                            check {e=e'} rig elabinfo nest' env' scope
                                                  (Just (gnf env' pscnf)))
                      let elaboratedPiType = Bind fc n (Pi fc' rigb info' tyv) !(getTerm scopet)
                      logTermNF "elab.binder" 10 "Lambda type" env exptynf
                      logGlueNF "elab.binder" 10 "Got scope type" env' scopet

                      -- Currently, the fc a PLam holds (and that ILam gets as a consequence)
                      -- is the file context of the argument to the lambda. This fits nicely
                      -- in this exact use, but is likely a bug.

                      -- We've already checked the argument and scope types,
                      -- so we just need to check multiplicities
                      when (rigb /= rigp) $
                          throw (CantConvert fc (gamma defs) env
                                    elaboratedPiType
                                    originalPiType)
                      let lamTerm = Bind fc n (Lam fc' rigb info' tyv) scopev
                      let lamType = gnf env elaboratedPiType
                      -- what elaborating the body left of the constraints
                      -- collected earlier
                      ust <- get UST
                      let Just waiting = constraints lambdaUnifyResult >>= stillOpen (constraints ust)
                            | Nothing => pure (lamTerm, lamType)
                      ctm <- newConstant fc rig env lamTerm lamTerm waiting
                      pure (ctm, lamType)
                _ => inferLambda rig elabinfo nest env fc rigl info n argTy scope (Just expty_in)

  export
  checkLet : RigCount -> ElabInfo ->
             NestedNames vars -> Env Term vars ->
             FC -> (lhsFC : FC) -> RigCount -> (n : Name) ->
             (nTy : RawImp) -> (nVal : RawImp) -> (scope : RawImp) ->
             (expTy : Maybe (Glued vars)) ->
             Core (Term vars, Glued vars)
  checkLet rigc_in elabinfo nest env fc lhsFC rigl n nTy nVal scope expty
      = do let rigc = checkRig rigc_in
           uni <- uniVar fc
           (tyv, _) <- check erased elabinfo nest env nTy (Just (gType fc uni))
           let valRig = rigl |*| rigc
           let valExp = Just (gnf env tyv)
           -- Try checking at the given multiplicity; if that doesn't work,
           -- try checking at Rig1 (meaning that we're using a linear variable
           -- so the resulting binding should be linear)
           -- Also elaborate any case blocks in the value via runDelays. One
           -- that waits for a type fails the first check, which generalises,
           -- and may be kept by the second, which leaves holes to the scope.
           valRes <- attempt [dl, e] $
                       runDelays isCaseBlock $
                         check valRig ({ preciseInf := True } elabinfo) nest env nVal valExp
           (valv, rigb) <- case valRes of
                                Right (v, _) => pure (v, valRig)
                                Left err => if misusesLinear err
                                               then do (v, _) <- runDelays {keep = pure . needsType} isCaseBlock $
                                                                   check linear elabinfo nest env nVal valExp
                                                       pure (v, linear)
                                               else do (v, _) <- check valRig elabinfo nest env nVal valExp
                                                       pure (v, valRig)
           (env', nest') <- extendScope ScopeLam fc rigb Explicit n nest env tyv
           expScope <- case expty of
                            Nothing => pure Nothing
                            Just gtm => do tm <- getTerm gtm
                                           pure (Just (gnf env' (weaken tm)))
           (scopev, gscopet) <- inScope fc env' (\e' =>
                                  check {e=e'} rigc elabinfo nest' env' scope expScope)
           scopet <- getTerm gscopet

           -- No need to 'checkExp' here - we've already checked scopet
           -- against the expected type when checking the scope, so just
           -- build the term directly

           let b = Let fc rigb valv tyv
           pure (Bind fc n b scopev, gnf env (Bind fc n b scopet))
