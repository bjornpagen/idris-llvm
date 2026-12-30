-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Case

import Core.Env
import Core.Meta.Store
import Core.Normalise
import Core.TT.Var
import Core.Unify
import Core.Value

import Idris.Syntax
import Idris.REPL.Opts

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.Elab.ImplicitBind
import TTImp.Elab.Lazy
import TTImp.ProcessFnOpt
import TTImp.TTImp
import TTImp.Utils

import Data.Maybe
import Data.String
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.WithDefault

%default covering

changeVar : {0 vs : Scope} -> (old : Var vs) -> (new : Var vs) -> Term vs -> Term vs
changeVar old new tm = fromMaybe tm (mapTermOpt step tm)
  where
    step : {0 outer : Scope} -> SizeOf outer -> Term (outer ++ vs) -> Maybe (Term (outer ++ vs))
    step outer (Local fc r ix) =
      if weakenNs outer old == MkVar ix
        then let MkVar newIx = weakenNs outer new in Just (Local fc r newIx)
        else Nothing
    step _ _ = Nothing

-- Level-based `linearUsed : NatSet` (`#505` `NatSet.elemInt`): walks `env`
-- from `lvl = lengthInt env - 1` down to `0` with ZERO `VarSet.dropFirst` shifts!
updateMults : Maybe (Var vs) -> NatSet -> Env Term vs -> Env Term vs
updateMults keep used env =
  if NatSet.isEmpty used
    then env
    else
      let d = lengthInt env
          keepLvl = map (\v => d - 1 - v.varIx.unIx) keep
      in go (d - 1) keepLvl env
  where
    go : {0 ws : Scope} -> Int -> Maybe Int -> Env Term ws -> Env Term ws
    go _ _ [] = []
    go lvl keepLvl (b :: bs) =
      let b' = if NatSet.elemInt lvl used && keepLvl /= Just lvl
                 then setMultiplicity b erased
                 else b
      in b' :: go (lvl - 1) keepLvl bs

findImpsIn : {vars : _} ->
             FC -> Env Term vars -> List (Name, Term vars) -> Term vars ->
             Core ()
findImpsIn fc env ns (Bind _ n b@(Pi _ _ Implicit ty) sc) =
  findImpsIn fc (b :: env) ((n, weaken ty) :: map (\(k, v) => (k, weaken v)) ns) sc
findImpsIn fc env ns (Bind _ _ b sc) =
  findImpsIn fc (b :: env) (map (\(k, v) => (k, weaken v)) ns) sc
findImpsIn fc env ns _ =
  when (not (isNil ns)) (throw (TryWithImplicits fc env (reverse ns)))

scrutineeVar : Term vs -> Maybe (Var vs)
scrutineeVar (Local _ (Just False) ix) = Just (MkVar ix)
scrutineeVar (TForce _ _ tm) = scrutineeVar tm
scrutineeVar _ = Nothing

Captures : Scope -> Type
Captures vs = (Name, Maybe Name, List (Term vs))

CaseNames : Scope -> Type
CaseNames vs = Subst (\_ => Name) vs []

getNestData : Env Term vars -> (Name, (Maybe Name, NestedApp vars)) -> Captures vars
getNestData env (n, (mn, app)) = (n, mn, map capture (nestedArgs app))
  where
    alias : {0 outer : Scope} -> SizeOf outer -> Term (outer ++ vars) -> Maybe (Term (outer ++ vars))
    alias outer (Local _ _ ix) = do
      Right v <- pure (locateVar outer (MkVar ix)) | _ => Nothing
      val <- letValueAt v env
      pure (weakenNs outer (force val))
    alias _ _ = Nothing

    capture : Term vars -> Term vars
    capture tm = fromMaybe tm (mapTermOpt alias tm)

bindCaseLocals : FC -> List (Captures vars) -> CaseNames vars -> RawImp -> RawImp
bindCaseLocals _ [] _ rhs = rhs
bindCaseLocals fc ((n, mn, envns) :: rest) argns rhs =
  ICaseLocal fc n (fromMaybe n mn) (Captured argns envns)
             (bindCaseLocals fc rest argns rhs)

-- W3.1a: O(1) `WorldArray MetaEntry` check (replaces `defs.gamma` `GlobalDef` lookup).
stillHole : {auto c : Ref Ctxt Defs} -> MetaId -> Core Bool
stillHole mid = maybe False isUnsolvedMeta <$> lookupMeta mid

openHoles : {auto c : Ref Ctxt Defs} -> Term vs -> Core (IntMap ())
openHoles tm = go IntMap.empty (IntMap.keys (termMetas IntMap.empty tm))
  where
    go : IntMap () -> List MetaId -> Core (IntMap ())
    go acc [] = pure acc
    go acc (i :: is) = go (if !(stillHole i) then IntMap.insert i () acc else acc) is

changeInHoles : {0 vs : Scope} -> IntMap () -> (old : Var vs) -> (new : Var vs) ->
                Term vs -> Term vs
changeInHoles holes old new tm = fromMaybe tm (mapTermOpt step tm)
  where
    step : {0 outer : Scope} -> SizeOf outer -> Term (outer ++ vs) -> Maybe (Term (outer ++ vs))
    step outer (Meta fc nm i args) =
      if isJust (IntMap.lookup i holes)
        then Just (Meta fc nm i (map (changeVar (weakenNs outer old) (weakenNs outer new)) args))
        else Nothing
    step _ _ = Nothing

splitTwice : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {0 vs : Scope} ->
             Nat -> Term vs -> Core (Maybe (Term vs, Name))
splitTwice (S k) (Bind fc x b sc) = do
  Just (sc', copy) <- splitTwice k sc | Nothing => pure Nothing
  pure (Just (Bind fc x b sc', copy))
splitTwice Z (Bind fc x b@(Pi pfc _ _ ty) sc) = do
  holes <- openHoles sc
  if IntMap.isEmpty holes
    then pure Nothing
    else do
      let sc' = changeInHoles holes (MkVar (MkIx 1)) (MkVar (MkIx 0))
                  (the (Term (x :: x :: vs)) (weaken sc))
      let Nothing = shrink sc' (Drop Refl) | Just _ => pure Nothing
      copy <- genVarName (known Kscr)
      pure (Just (Bind fc x b
                    (Bind fc copy (Pi pfc erased Explicit (weaken ty)) (compat sc')),
                  copy))
splitTwice _ _ = pure Nothing

data Taking : Scope -> Type where
  AfterEnv : Taking vs
  InPlace  : Var vs -> Taking vs
  Twice    : Var vs -> (copy : Name) -> Taking vs

caseBlock : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {auto e : Ref EST EState} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            RigCount ->
            ElabInfo -> FC ->
            NestedNames vars ->
            Env Term vars ->
            List FnOpt ->
            RawImp ->
            Term vars ->
            Term vars ->
            RigCount ->
            List ImpClause -> Glued vars ->
            Core (Term vars, Glued vars)
caseBlock {vars} rigc elabinfo fc nest env0 opts scr scrtm scrty caseRig alts expected = do
  est <- get EST
  fullImps <- getToBind fc (elabMode elabinfo) (implicitMode elabinfo) env0 []
  scrn <- genVarName (known Kscr)
  owner <- blockOwner est.defining
  casen <- genCaseName !(toFullNames owner)
  defs <- get Ctxt
  splitOn <- case scr of
               IVar _ _ => scrutineeVar <$> fillHoles defs env0 scrtm
               _ => pure Nothing
  let env = updateMults splitOn est.linearUsed env0
  parentDef <- lookupCtxtExact (Resolved est.defining) (gamma defs)
  let vis = specified $ case parentDef of
              Just gdef => if collapseDefault (visibility gdef) == Public then Public else Private
              Nothing => Public
  caseretty_in <- getTerm expected
  u <- uniVar
  let (caseretty, _) = bindImplicits fc (implicitMode elabinfo) fullImps caseretty_in (TType fc u)
      casefnty0 = abstractFullEnvType fc (mkExplicit env)
                    (maybe (Bind fc scrn (Pi fc caseRig Explicit scrty) (weaken caseretty))
                           (const caseretty) splitOn)
  casefnty1 <- normaliseHoles defs Env.empty casefnty0
  (casefnty, taking) <- takenAs splitOn casefnty1
  traverse_ addToSaveMeta (IntMap.keys (termMetas IntMap.empty casefnty))
  when (not (isNil fullImps)) (findImpsIn fc Env.empty [] casefnty)
  cidx <- addDef casen ({ belongsTo := BlockOf owner }
                         (newDef fc casen (if isErased rigc then erased else top)
                                 Scope.empty casefnty vis None))
  traverse_ (processFnOpt fc False casen) opts
  let tot = fromMaybe PartialOK (parentDef >>= findSetTotal . flags)
  setFlag fc (Resolved cidx) (SetTotal tot)
  let caseRef : Term vars = Ref fc Func (Resolved cidx)
      applyEnv = applyToFull fc caseRef env
      appTm : Term vars = applyCase taking applyEnv scrtm
      nested = map (getNestData env) (names nest)
      alts' = map (updateClause casen taking nested) alts
  olddelayed <- get DLY
  put DLY (the DelayedElabs [])
  processDecl [InCase] (MkNested []) Env.empty (IDef fc casen alts')
  when (isJust splitOn) (setFlag fc casen Inline)
  put DLY olddelayed
  pure (appTm, gnf env caseretty)
  where
    varPattern : RawImp -> Bool
    varPattern (Implicit _ _) = True
    varPattern (IBindVar _ _) = True
    varPattern (IAs _ _ _ _ p) = varPattern p
    varPattern _ = False

    keepsVar : ImpClause -> Bool
    keepsVar (PatClause _ lhs _) = varPattern lhs
    keepsVar (WithClause _ lhs _ _ _ _ _) = varPattern lhs
    keepsVar (ImpossibleClause _ lhs) = varPattern lhs

    takenAs : Maybe (Var vars) -> ClosedTerm -> Core (ClosedTerm, Taking vars)
    takenAs Nothing ty = pure (ty, AfterEnv)
    takenAs (Just v) ty =
      if any keepsVar alts
        then pure (ty, InPlace v)
        else do
          let pos = cast {to = Nat} (lengthInt env0 - 1 - v.varIx.unIx)
          Just (ty', copy) <- splitTwice pos ty | Nothing => pure (ty, InPlace v)
          pure (ty', Twice v copy)

    applyCase : Taking vars -> Term vars -> Term vars -> Term vars
    applyCase AfterEnv applyEnv scrtm' = App fc applyEnv scrtm'
    applyCase (InPlace _) applyEnv _ = applyEnv
    applyCase (Twice v _) applyEnv _ =
      let (f, args) = getFnArgs applyEnv
          pos = cast {to = Nat} (lengthInt env0 - 1 - v.varIx.unIx)
      in apply fc f (take (S pos) args ++ drop pos args)

    getBindName : Int -> Name -> NameMap () -> (Int, Name)
    getBindName idx n used = case NameMap.lookup n used of
      Nothing => (idx + 1, n)
      Just () => spare (stem n) idx
      where
        stem : Name -> Ident
        stem (UN (Basic i)) = i
        stem (UN (Field i)) = i
        stem (UN Underscore) = known K_
        stem _ = known K_cn

        spare : Ident -> Int -> (Int, Name)
        spare root i = case NameMap.lookup (MN root i) used of
          Nothing => (i + 1, MN root i)
          Just () => spare root (i + 1)

    splitArg : Taking (v :: vs) -> RawImp -> (Taking vs, RawImp, Maybe Name)
    splitArg AfterEnv _ = (AfterEnv, Implicit fc True, Nothing)
    splitArg (InPlace v) lhs =
      if v.varIx.unIx == 0
        then (AfterEnv, lhs, Nothing)
        else (InPlace (MkVar (MkIx (v.varIx.unIx - 1))), Implicit fc True, Nothing)
    splitArg (Twice v copy) lhs =
      if v.varIx.unIx == 0
        then (AfterEnv, lhs, Just copy)
        else (Twice (MkVar (MkIx (v.varIx.unIx - 1))) copy, Implicit fc True, Nothing)

    bindEnv : (vs : Scope) -> Taking vs -> Int -> NameMap () -> RawImp -> RawImp ->
              (CaseNames vs, RawImp)
    bindEnv [] _ _ _ fn _ = ([], fn)
    bindEnv (v :: vs) taking i used fn lhs =
      let (next, n) = getBindName i v used
          (rest, pat, copy) = splitArg taking lhs
          (ns, f) = bindEnv vs rest next (NameMap.insert n () used) fn lhs
          arg = IAs fc EmptyFC UseLeft n pat
          args = maybe [arg] (\c => [arg, IAs fc EmptyFC UseLeft c (Implicit fc True)]) copy
      in (n :: ns, apply f args)

    nestLHS : FC -> Captures vars -> (Name, RawImp)
    nestLHS lfc (n, mn, ns) =
      (n, apply (IVar lfc (fromMaybe n mn)) (map (const (Implicit lfc False)) ns))

    applyNested : List (Captures vars) -> RawImp -> RawImp
    applyNested [] lhs = lhs
    applyNested nested lhs = substNames [] (map (nestLHS (getFC lhs)) nested) lhs

    updateClause : Name -> Taking vars -> List (Captures vars) -> ImpClause -> ImpClause
    updateClause casen taking nested clause = case clause of
      PatClause loc lhs rhs =>
        let (pat, ns, bound) = prepare loc lhs
            seen = filter (\(n, _) => isNothing (NameMap.lookup n bound)) nested
        in PatClause loc pat (bindCaseLocals loc seen ns rhs)
      WithClause loc lhs rig val prf flags cs =>
        let (pat, ns, bound) = prepare loc lhs
            seen = filter (\(n, _) => isNothing (NameMap.lookup n bound)) nested
        in WithClause loc pat rig (bindCaseLocals loc seen ns val) prf flags cs
      ImpossibleClause loc lhs => ImpossibleClause loc (fst (prepare loc lhs))
      where
        prepare : FC -> RawImp -> (RawImp, CaseNames vars, NameMap ())
        prepare loc lhs =
          let bound = foldl (\m, n => NameMap.insert n () m) NameMap.empty (findIBindVars lhs)
              used = case taking of
                       Twice _ copy => NameMap.insert copy () bound
                       _ => bound
              (ns, f) = bindEnv vars taking 0 used (IVar loc casen) lhs
              pat = case taking of
                      AfterEnv => apply f [lhs]
                      _ => f
          in (applyNested nested pat, ns, bound)

mutual
  total
  returnsDelay : RawImp -> Bool
  returnsDelay (IDelay {}) = True
  returnsDelay (ILet _ _ _ _ _ _ t) = returnsDelay t
  returnsDelay (ILocal _ _ t) = returnsDelay t
  returnsDelay (ICaseLocal _ _ _ _ t) = returnsDelay t
  returnsDelay (IRewrite _ _ t) = returnsDelay t
  returnsDelay (ICoerced _ t) = returnsDelay t
  returnsDelay (IBindHere _ _ t) = returnsDelay t
  returnsDelay (IUnifyLog _ _ t) = returnsDelay t
  returnsDelay (IWithUnambigNames _ _ t) = returnsDelay t
  returnsDelay (ICase _ _ _ _ cs) = armsDelay cs
  returnsDelay _ = False

  total
  armsDelay : List ImpClause -> Bool
  armsDelay [] = False
  armsDelay (PatClause _ _ t :: cs) = returnsDelay t || armsDelay cs
  armsDelay (WithClause _ _ _ _ _ _ ws :: cs) = armsDelay ws || armsDelay cs
  armsDelay (ImpossibleClause _ _ :: cs) = armsDelay cs

hasLinearEnv : Env Term vars -> Bool
hasLinearEnv [] = False
hasLinearEnv (b :: bs) = isLinear (multiplicity b) || hasLinearEnv bs

checkCaseDelayed : {vars : _} ->
                   {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   {auto e : Ref EST EState} ->
                   {auto s : Ref Syn SyntaxInfo} ->
                   {auto o : Ref ROpts REPLOpts} ->
                   RigCount -> ElabInfo ->
                   NestedNames vars -> Env Term vars ->
                   FC -> List FnOpt -> (scr : RawImp) -> (ty : RawImp) -> List ImpClause ->
                   Ref DLY DelayedElabs -> Glued vars ->
                   Core (Term vars, Glued vars)
checkCaseDelayed rig elabinfo nest env fc opts scr scrty_in alts dl exp = do
  let infoClean = clearContHint elabinfo
  True <- isLazyActive | False => direct infoClean
  defs <- get Ctxt
  expNF <- liftNbE (whnfView defs env !(getNF exp))
  let NDelayed _ r under = expNF | _ => direct infoClean
  case r of
    LUnknown => direct infoClean
    _ => if armsDelay alts then direct infoClean
         else checkDelayAt {dl} rig infoClean nest env fc (MkDelaying r ByElaborator)
                           (ICase fc opts scr scrty_in alts) under
  where
    unknown : NF vs -> Bool
    unknown (NApp _ (NMeta {}) _) = True
    unknown _ = False

    solvedType : ElabInfo -> Glued vars -> Term vars -> Core (NF vars)
    solvedType info gty ty = do
      defs0 <- get Ctxt
      tynf <- liftNbE (whnfView defs0 env !(getNF gty))
      case tynf of
        NApp _ (NMeta {}) _ => do
          solveConstraints (if onLHS (elabMode info) then inLHS else inTerm) Normal
          defs1 <- get Ctxt
          liftNbE (whnfView defs1 env !(nf defs1 env ty))
        _ => pure tynf

    applyTo : RawImp -> Parameter Scope.empty -> RawImp
    applyTo ty p =
      if isImplicit (piInfo p.binder)
        then INamedApp fc ty p.name (Implicit fc False)
        else IApp p.loc ty (Implicit p.loc False)

    guessScrType : List ImpClause -> Core RawImp
    guessScrType [] = pure (Implicit fc False)
    guessScrType (PatClause _ x _ :: xs) = case getFn x of
      IVar _ n => do
        defs <- get Ctxt
        [(_, (_, ty))] <- lookupTyName (mapNestedName nest n) (gamma defs) | _ => guessScrType xs
        (_, NTCon _ tyn _ _) <- signature defs Env.empty !(nf defs Env.empty ty) | _ => guessScrType xs
        Just tyty <- lookupTyExact tyn (gamma defs) | Nothing => guessScrType xs
        (params, _) <- signature defs Env.empty !(nf defs Env.empty tyty)
        pure (foldl applyTo (IVar fc tyn) params)
      _ => guessScrType xs
    guessScrType (_ :: xs) = guessScrType xs

    direct : ElabInfo -> Core (Term vars, Glued vars)
    direct info = do
      scrty_exp <- case scrty_in of
                     Implicit {} => guessScrType alts
                     _ => pure scrty_in
      u <- uniVar
      (scrtyv, _) <- check erased info nest env scrty_exp (Just (gType fc u))
      let chrig = if isErased rig then erased else top
      (scrtm_in, gscrty, caseRig) <-
        if not (hasLinearEnv env)
          then do
            (tm', ty') <- runDelays {keep = pure . needsType} (const True) $
                            check chrig info nest env scr (Just (gnf env scrtyv))
            pure (tm', ty', chrig)
          else
            recover [dl, e]
              (do (tm', ty') <- runDelays {keep = pure . needsType} (const True) $
                                  check chrig info nest env scr (Just (gnf env scrtyv))
                  pure (tm', ty', chrig))
              (\err =>
                if misusesLinear err
                  then do
                    (tm', ty') <- runDelays {keep = pure . needsType} (const True) $
                                    check linear info nest env scr (Just (gnf env scrtyv))
                    pure (tm', ty', linear)
                  else throw err)
      scrty <- getTerm gscrty
      when (unknown !(solvedType info gscrty scrty)) $
        throw (GenericMsg fc "Can't infer type for case scrutinee")
      defs <- get Ctxt
      scrtyvNF <- liftNbE (whnfView defs env !(nf defs env scrtyv))
      when (unknown scrtyvNF) $
        ignore (convert fc info env gscrty (gnf env scrtyv))
      caseBlock rig info fc nest env opts scr scrtm_in scrty caseRig alts exp

export
checkCase : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {auto e : Ref EST EState} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            RigCount -> ElabInfo ->
            NestedNames vars -> Env Term vars ->
            FC -> List FnOpt -> (scr : RawImp) -> (ty : RawImp) -> List ImpClause ->
            Maybe (Glued vars) ->
            Core (Term vars, Glued vars)
checkCase rig elabinfo nest env fc opts scr ty alts exp =
  delayElab fc rig env exp CaseBlock
    (checkCaseDelayed rig elabinfo nest env fc opts scr ty alts)
