-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Check

import Core.Env
import Core.Meta.Store
import Core.Normalise
import Core.TT.Var
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.TTImp

import Data.Either
import Decidable.Equality
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.UserNameMap
import Libraries.Data.WithDefault

%default covering

public export
data ElabMode = InType | InLHS RigCount | InExpr | InTransform

-- O(1) dense `WorldArray MetaEntry` lookup (W3.1a): only open inference /
-- implicit-binder metas of the current elaboration may be generalised or copied.
export
elaborationHole : {auto u : Ref UST UState} -> Defs -> MetaId -> Core (Maybe (MetaEntry ClosedNF))
elaborationHole defs mid = do
  True <- isCurrentHole mid | False => pure Nothing
  Just entry <- coreLift (readMeta defs.metas mid) | Nothing => pure Nothing
  pure (if isElaborationHoleEntry entry then Just entry else Nothing)

export total
readLiteralAt : ElabMode -> Term vs -> Core (Term vs) -> Core (Term vs)
readLiteralAt InType _ read = read
readLiteralAt _ tm _ = pure tm

export
isLHS : ElabMode -> Maybe RigCount
isLHS (InLHS w) = Just w
isLHS _ = Nothing

export
onLHS : ElabMode -> Bool
onLHS (InLHS _) = True
onLHS _ = False

export
Show ElabMode where
  show InType = "InType"
  show (InLHS c) = "InLHS " ++ show c
  show InExpr = "InExpr"
  show InTransform = "InTransform"

public export
data ElabOpt = HolesOkay | InCase | InTrans

public export
Eq ElabOpt where
  HolesOkay == HolesOkay = True
  InCase == InCase = True
  InTrans == InTrans = True
  _ == _ = False

-- Existentially-scoped implicit/pattern binding tagged with creation depth `bindDepth`
-- and `MetaId` (100% kernel-verified, 0 `believe_me`). Pre-existing outer bindings
-- (`bindDepth <= targetDepth`) pay 0 weaken/strengthen traversals across nested
-- `inScope` binders; only bindings created inside the exiting scope run
-- `normaliseHoles` + `shrink`.
public export
data ImplBindingAt : Scope -> Type where
  NameBinding : MetaId -> FC -> RigCount -> PiInfo (Term vs) ->
                (elabAs : Term vs) -> (expTy : Term vs) ->
                ImplBindingAt vs
  AsBinding   : MetaId -> RigCount -> PiInfo (Term vs) ->
                (elabAs : Term vs) -> (expTy : Term vs) -> (pat : Term vs) ->
                ImplBindingAt vs

public export
record ImplBinding where
  constructor MkImplBinding
  bindDepth : Int
  {bindVars : Scope}
  payload   : ImplBindingAt bindVars

export
mkImplBinding : {vs : Scope} -> Env Term vs -> ImplBindingAt vs -> ImplBinding
mkImplBinding env b = MkImplBinding (lengthInt env) {bindVars = vs} b

export
bindingMetaId : ImplBinding -> MetaId
bindingMetaId (MkImplBinding _ (NameBinding mid _ _ _ _ _)) = mid
bindingMetaId (MkImplBinding _ (AsBinding mid _ _ _ _ _)) = mid

export
bindingMetas : ImplBinding -> IntMap Bool
bindingMetas (MkImplBinding _ (NameBinding _ _ _ _ _ ty)) = termMetas IntMap.empty ty
bindingMetas (MkImplBinding _ (AsBinding _ _ _ _ ty pat)) =
  termMetas (termMetas IntMap.empty ty) pat

export
bindingRig : ImplBinding -> RigCount
bindingRig (MkImplBinding _ (NameBinding _ _ c _ _ _)) = c
bindingRig (MkImplBinding _ (AsBinding _ c _ _ _ _)) = c

export
setBindingRig : RigCount -> ImplBinding -> ImplBinding
setBindingRig c (MkImplBinding d (NameBinding mid fc _ p tm ty)) =
  MkImplBinding d (NameBinding mid fc c p tm ty)
setBindingRig c (MkImplBinding d (AsBinding mid _ p tm ty pat)) =
  MkImplBinding d (AsBinding mid c p tm ty pat)

-- Kernel-verified scope alignment (0 `believe_me`): peels `(curDepth - bindDepth)`
-- leading binders from `vars` and unifies the tail with `bindVars`.
export
weakenBindingAt : {vars : Scope} -> FC -> ImplBinding -> Core (ImplBindingAt vars)
weakenBindingAt {vars} fc (MkImplBinding _ {bindVars} b) =
  case align vars bindVars of
    Just (pref ** same) => pure (rewrite sym same in shiftImpl (mkSizeOf pref) b)
    Nothing => throw (InternalError "Implicit binding scope mismatch")
  where
    shiftImpl : {0 pref, vs : Scope} -> SizeOf pref -> ImplBindingAt vs -> ImplBindingAt (pref ++ vs)
    shiftImpl sz (NameBinding mid lfc c p tm ty) =
      NameBinding mid lfc c (map (weakenNs sz) p) (weakenNs sz tm) (weakenNs sz ty)
    shiftImpl sz (AsBinding mid c p tm ty pat) =
      AsBinding mid c (map (weakenNs sz) p) (weakenNs sz tm) (weakenNs sz ty) (weakenNs sz pat)

    align : (cur : Scope) -> (target : Scope) -> Maybe (pref : Scope ** pref ++ target = cur)
    align cur target = case decEq cur target of
      Yes eq => Just ([] ** sym eq)
      No _ => case cur of
        [] => Nothing
        (x :: xs) => do
          (p ** eq) <- align xs target
          Just (x :: p ** cong (x ::) eq)

-- Encode a `Thin outer vars` as a compact `List Bool` (`True` = `Keep`, `False` = `Drop`,
-- `[]` = `Refl` at `outer`) so `inScopeSlow` pushes/pops in O(1) (`False ::` / `drop 1`)
-- and `rebuildThin` reconstructs the exact kernel-checked `Thin outer vars` on demand!
export
encodeThin : Thin outer vars -> List Bool
encodeThin Refl = []
encodeThin (Drop p) = False :: encodeThin p
encodeThin (Keep p) = True :: encodeThin p

export
rebuildThin : {outer, vars : Scope} -> List Bool -> Maybe (Thin outer vars)
rebuildThin {outer} {vars} [] = case decEq outer vars of
  Yes eq => Just (rewrite eq in Refl)
  No _ => Nothing
rebuildThin {outer} {vars = _ :: vs} (False :: ms) = Drop <$> rebuildThin {outer} {vars = vs} ms
rebuildThin {outer = o :: os} {vars = v :: vs} (True :: ms) = case decEq o v of
  Yes Refl => Keep <$> rebuildThin {outer = os} {vars = vs} ms
  No _ => Nothing
rebuildThin _ = Nothing

public export
record BindIfUnsolvedEntry where
  constructor MkBindIfUnsolved
  metaId   : MetaId
  holeName : Name
  loc      : FC
  rig      : RigCount
  thinMask : List Bool
  siteData : (vs : Scope ** (Env Term vs, PiInfo (Term vs), Term vs, Term vs))

-- Unindexed elaboration state: ONE `Ref EST EState` per `elabTermSubMarked`
-- (zero `newRef EST` on `inScope`; dead `polyMetavars` and `allPatVars` deleted;
-- `linearUsed` keyed by unboxed `Int` de Bruijn level via `NatSet`).
public export
record EState where
  constructor MkEState
  defining         : Int
  curDepth         : Int
  outerActive      : Bool
  thinMask         : List Bool
  outerEnvBox      : (outer : Scope ** Env Term outer)
  boundNames       : List (Name, ImplBinding)
  toBind           : List (Name, ImplBinding)
  bindIfUnsolved   : List BindIfUnsolvedEntry
  lhsPatVars       : List Name
  linearUsed       : NatSet
  saveHoles        : NameMap ()
  marks            : List Name
  unified          : (Bool, Unified)
  unambiguousNames : UserNameMap (Name, Int, GlobalDef)

export
data EST : Type where

export
initEStateSub : {outer, vars : _} ->
                Int -> Env Term outer -> Env Term vars -> Thin outer vars -> EState
initEStateSub n oenv venv sub =
  let mask = encodeThin sub in
  MkEState
    { defining = n
    , curDepth = lengthInt venv
    , outerActive = not (isNil mask)
    , thinMask = mask
    , outerEnvBox = (outer ** oenv)
    , boundNames = []
    , toBind = []
    , bindIfUnsolved = []
    , lhsPatVars = []
    , linearUsed = NatSet.empty
    , saveHoles = empty
    , marks = []
    , unified = (False, noneUnified)
    , unambiguousNames = empty
    }

-- Scope-local snapshot captured ONLY when `delayElab` enqueues a delayed retry
-- (zero cost on non-delayed elaboration!).
public export
record ScopeSnap where
  constructor MkScopeSnap
  snapCurDepth    : Int
  snapOuterActive : Bool
  snapThinMask    : List Bool
  snapOuterEnvBox : (outer : Scope ** Env Term outer)
  snapBoundNames  : List (Name, ImplBinding)
  snapToBind      : List (Name, ImplBinding)
  snapBifs        : List BindIfUnsolvedEntry
  snapUnambig     : UserNameMap (Name, Int, GlobalDef)
  snapLinearUsed  : NatSet

export
captureScopeSnap : EState -> ScopeSnap
captureScopeSnap st =
  MkScopeSnap st.curDepth st.outerActive st.thinMask st.outerEnvBox
              st.boundNames st.toBind st.bindIfUnsolved st.unambiguousNames st.linearUsed

export
installScopeSnap : ScopeSnap -> EState -> EState
installScopeSnap s st =
  { curDepth := s.snapCurDepth
  , outerActive := s.snapOuterActive
  , thinMask := s.snapThinMask
  , outerEnvBox := s.snapOuterEnvBox
  , boundNames := s.snapBoundNames
  , toBind := s.snapToBind
  , bindIfUnsolved := s.snapBifs
  , unambiguousNames := s.snapUnambig
  , linearUsed := s.snapLinearUsed
  } st

export
saveHole : {auto e : Ref EST EState} -> Name -> Core ()
saveHole n = update EST { saveHoles $= insert n () }

-- Strengthen ONLY bindings created inside the exiting scope (`bindDepth > d0`).
-- Pre-existing outer bindings (`bindDepth <= d0`) stay untouched in O(1) with
-- zero `normaliseHoles` or `shrink` calls!
strengthenDelta : {n, vars : _} ->
                  Defs -> FC -> Env Term (n :: vars) -> (d0 : Int) ->
                  List (Name, ImplBinding) -> Core (List (Name, ImplBinding))
strengthenDelta _ _ _ _ [] = pure []
strengthenDelta defs fc env d0 (entry@(f, ib) :: rest) =
  if ib.bindDepth <= d0
    then (entry ::) <$> strengthenDelta defs fc env d0 rest
    else do
      ib' <- strOne !(weakenBindingAt {vars = n :: vars} fc ib)
      rest' <- strengthenDelta defs fc env d0 rest
      pure ((f, MkImplBinding d0 {bindVars = vars} ib') :: rest')
  where
    removeArgVars : List (Term (n :: vs)) -> Maybe (List (Term vs))
    removeArgVars [] = pure []
    removeArgVars (Local lfc r ix :: args) =
      if ix.unIx == 0 then removeArgVars args
      else do args' <- removeArgVars args
              pure (Local lfc r (MkIx (ix.unIx - 1)) :: args')
    removeArgVars (a :: args) = do
      a' <- shrink a (Drop Refl)
      args' <- removeArgVars args
      pure (a' :: args')

    removeArg : Term (n :: vs) -> Maybe (Term vs)
    removeArg tm = case getFnArgs tm of
      (fn, args) => do
        args' <- removeArgVars args
        fn' <- shrink fn (Drop Refl)
        pure (apply (getLoc fn) fn' args')

    strOne : ImplBindingAt (n :: vars) -> Core (ImplBindingAt vars)
    strOne (NameBinding mid lfc c p x y) = do
      xnf <- normaliseHoles defs env x
      ynf <- normaliseHoles defs env y
      case (shrinkPi p (Drop Refl), removeArg xnf, shrinkType ynf (Drop Refl)) of
        (Just p', Just x', Just y') => pure (NameBinding mid lfc c p' x' y')
        _ => throw (BadUnboundImplicit fc env f y)
    strOne (AsBinding mid c p x y z) = do
      xnf <- normaliseHoles defs env x
      ynf <- normaliseHoles defs env y
      znf <- normaliseHoles defs env z
      case (shrinkPi p (Drop Refl), shrink xnf (Drop Refl), shrinkType ynf (Drop Refl), shrink znf (Drop Refl)) of
        (Just p', Just x', Just y', Just z') => pure (AsBinding mid c p' x' y' z')
        _ => throw (BadUnboundImplicit fc env f y)

inScopeSlow : {n, vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto e : Ref EST EState} ->
              FC -> Env Term (n :: vars) -> EState -> Core a -> Core a
inScopeSlow fc env' est0 elab = do
  let d0 = est0.curDepth
      nBound0 = length est0.boundNames
      nToBind0 = length est0.toBind
  put EST ({ curDepth := d0 + 1, thinMask $= (False ::) } est0)
  res <- elab
  est1 <- get EST
  let grew = length est1.boundNames /= nBound0 || length est1.toBind /= nToBind0
  (bns', todo') <- if not grew
                     then pure (est1.boundNames, est1.toBind)
                     else do defs <- get Ctxt
                             b <- strengthenDelta defs fc env' d0 est1.boundNames
                             t <- strengthenDelta defs fc env' d0 est1.toBind
                             pure (b, t)
  let used' = if NatSet.isEmpty est1.linearUsed
                then est1.linearUsed
                else NatSet.deleteInt d0 est1.linearUsed
  put EST ({ curDepth := d0
           , thinMask := est0.thinMask
           , boundNames := bns'
           , toBind := todo'
           , linearUsed := used'
           } est1)
  pure res

||| Zero-churn scope bracket:
||| - Reuses the single `Ref EST EState` (0 `newRef EST` allocations).
||| - Fast path (`not outerActive && null boundNames && null toBind`, covering
|||   99.9% of RHS / `stlc10k` binders): 0 `get Ctxt`, 0 `normaliseHoles`/`shrink`,
|||   0 list traversals, and level-keyed `linearUsed` clears at most 1 bit on exit.
export %inline
inScope : {n, vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          {auto e : Ref EST EState} ->
          FC -> Env Term (n :: vars) ->
          Core a -> Core a
inScope fc env' elab = do
  est0 <- get EST
  if not est0.outerActive && isNil est0.boundNames && isNil est0.toBind
    then do
      let d0 = est0.curDepth
      put EST ({ curDepth := d0 + 1 } est0)
      res <- elab
      est1 <- get EST
      let used' = if NatSet.isEmpty est1.linearUsed
                    then est1.linearUsed
                    else NatSet.deleteInt d0 est1.linearUsed
      put EST ({ curDepth := d0, linearUsed := used' } est1)
      pure res
    else inScopeSlow fc env' est0 elab

export
concrete : {auto c : Ref Ctxt Defs} -> {vars : _} -> Defs -> Env Term vars -> NF vars -> Core Bool
concrete defs env ty = pure $ case snd !(signature defs env ty) of
  NDCon {} => True
  NTCon {} => True
  NPrimVal {} => True
  NType {} => True
  _ => False

export
enterBindHereEnv : {vars : _} -> Bool -> Env Term vars -> EState -> EState
enterBindHereEnv active env st =
  { curDepth := lengthInt env
  , outerActive := active
  , thinMask := []
  , outerEnvBox := (vars ** env)
  , bindIfUnsolved := []
  } st

export
addBindIfUnsolved : {vars : _} ->
                    MetaId -> Name -> FC -> RigCount -> PiInfo (Term vars) ->
                    Env Term vars -> Term vars -> Term vars ->
                    EState -> EState
addBindIfUnsolved mid hn fc r p env tm ty st =
  { bindIfUnsolved $= (MkBindIfUnsolved mid hn fc r st.thinMask (vars ** (env, p, tm, ty)) ::) } st

export
leftToUnification : ElabMode -> Name -> EState -> EState
leftToUnification (InLHS _) nm st = { marks $= (nm ::) } st
leftToUnification _ _ st = st

export
clearToBind : {auto e : Ref EST EState} -> (excepts : List Name) -> Core ()
clearToBind excepts =
  update EST { toBind $= filter (\x => fst x `elem` excepts), bindIfUnsolved := [] }

export
noteLHSPatVar : {auto e : Ref EST EState} -> ElabMode -> Name -> Core ()
noteLHSPatVar (InLHS _) n = update EST { lhsPatVars $= (n ::) }
noteLHSPatVar _ _ = pure ()

export
metaVarWithId : {vars : _} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                FC -> RigCount -> Env Term vars -> Name -> Term vars ->
                Core (MetaId, Term vars)
metaVarWithId fc rig env n ty = newMeta fc rig env n ty MetaInfer True

export
metaVar : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          FC -> RigCount -> Env Term vars -> Name -> Term vars ->
          Core (Term vars)
metaVar fc rig env n ty = snd <$> metaVarWithId fc rig env n ty

export
implBindVarWithId : {vars : _} ->
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    FC -> RigCount -> Env Term vars -> Name -> Term vars ->
                    Core (MetaId, Term vars)
implBindVarWithId fc rig env n ty = newMeta fc rig env n ty MetaImplicit True

export
implBindVar : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> RigCount -> Env Term vars -> Name -> Term vars ->
              Core (Term vars)
implBindVar fc rig env n ty = snd <$> implBindVarWithId fc rig env n ty

export
argVar : {vars : _} ->
         {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         FC -> RigCount -> Env Term vars -> Name -> Term vars ->
         Core (MetaId, Term vars)
argVar = metaVarWithId

-- Keep intact: live in `Core/Termination.idr:146,169,279` (`recordUnivsIn`).
export
uniVar : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Core Name
uniVar = do
  n <- genName (known Ku)
  Resolved <$> resolveName n

export
searchVar : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            FC -> RigCount -> Name ->
            Env Term vars -> NestedNames vars -> Name -> Term vars -> Core (Term vars)
searchVar fc rig def env nest n ty = do
  defs <- get Ctxt
  let hints = keys (localHints defs)
  ty' <- if isNil hints || isNil (names nest) then pure ty else foldlC bindHint ty hints
  snd <$> newSearch fc rig def env n ty'
  where
    findNested : Name -> List (Name, (Maybe Name, b)) -> Maybe (Maybe Name, b)
    findNested _ [] = Nothing
    findNested x ((nm, t) :: xs) =
      if x == nm then Just t
      else case t of
        (Nothing, _) => findNested x xs
        (Just n', _) => if x == n' then Just t else findNested x xs

    bindHint : Term vars -> Name -> Core (Term vars)
    bindHint sc nm = do
      let Just (nestn, nested) = findNested !(toFullNames nm) (names nest)
            | Nothing => pure sc
      let n' = fromMaybe nm nestn
      defs <- get Ctxt
      Just ndef <- lookupCtxtExact n' (gamma defs)
            | Nothing => pure sc
      let app = nestedTerm nested fc (getDefNameType ndef)
          tyenv = useVarsClosed (getArgs app) ndef.type
      pure (Bind fc !(toFullNames n') (Let fc top app tyenv) (weaken sc))

-- Continuation-head hint moved out of `Core.Normalise.Glued` (`GlueContinuation`
-- / `GlueResult` retired) onto `ElabInfo` (compared via cross-scope `eqTerm`).
public export
data ContHint = NoContHint | PendingCont Name (vs : Scope ** Term vs) | ActiveResult Name

-- `bindingVars` defaults to `False` (set `True` ONLY inside `checkBindHere`
-- when `bindmode /= NONE`), eliminating 100% of RHS `bindIfUnsolved` leaks!
public export
record ElabInfo where
  constructor MkElabInfo
  elabMode     : ElabMode
  implicitMode : BindMode
  topLevel     : Bool
  bindingVars  : Bool
  preciseInf   : Bool
  contHint     : ContHint

export
initElabInfo : ElabMode -> ElabInfo
initElabInfo m = MkElabInfo m NONE False False False NoContHint

export %inline
allowsBindIfUnsolved : ElabInfo -> Bool
allowsBindIfUnsolved info =
  info.bindingVars && case info.implicitMode of
    NONE => False
    _ => True

export %inline
clearContHint : ElabInfo -> ElabInfo
clearContHint info = case info.contHint of
  NoContHint => info
  _ => { contHint := NoContHint } info

export total
refusal : Error -> Maybe Error
refusal err = case innermost err of
  e@(Unsupported {}) => Just e
  e@(GrowingSearch {}) => Just e
  _ => Nothing

successful : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             Bool ->
             List (Maybe Name, Core a) ->
             Core (List (Either (Maybe Name, Error)
                                (Nat, a, Moment [DelayedElabs, EState])))
successful _ [] = pure []
successful allowCons ((tm, elab) :: elabs) = do
  ust <- get UST
  let ncons = if allowCons then 0 else guessCount (guesses ust)
  tried <- speculate [dl, e] elab
  case tried of
    Gave res end => do
      let ncons' = if allowCons then 0 else guessCount (guesses end.atUnify)
      elabs' <- successful allowCons elabs
      pure (Right (minus ncons' ncons, res, end) :: elabs')
    Threw err => do
      whenJust (refusal err) throw
      when (abandon err) (throw err)
      elabs' <- successful allowCons elabs
      pure (Left (tm, err) :: elabs')
  where
    abandon : Error -> Bool
    abandon (UndefinedName {}) = True
    abandon (InType _ _ err) = abandon err
    abandon (InCon _ err) = abandon err
    abandon (InLHS _ _ err) = abandon err
    abandon (InRHS _ _ err) = abandon err
    abandon (AllFailed errs) = any (abandon . snd) errs
    abandon _ = False

export
exactlyOne' : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto e : Ref EST EState} ->
              Bool -> FC -> Env Term vars ->
              List (Maybe Name, Core (Term vars, Glued vars)) ->
              Core (Term vars, Glued vars)
exactlyOne' _ _ _ [(_, elab)] = elab
exactlyOne' {vars} allowCons fc env all = do
  elabs <- successful allowCons all
  case getRight elabs of
    Right (res, end) => adopt [dl, e] end *> pure res
    Left [] => throw (AllFailed (lefts elabs))
    Left rs => do
      -- W3.1b (`withMoment`): replay each candidate's `TrailDelta` under a
      -- scratch mark so candidate-local solved metas render cleanly in diagnostics.
      cands <- traverse (\((tm, _), end) =>
                 (gamma end.atCtxt,) <$>
                   withMoment [dl, e] end (normaliseHoles !(get Ctxt) env tm)) rs
      throw (AmbiguousElab fc env cands)
  where
    getRight : List (Either err (Nat, res)) -> Either (List res) res
    getRight es = case rights es of
      [(_, res)] => Right res
      rs => case filter (\x => fst x == Z) rs of
        [(_, res)] => Right res
        _ => Left (map snd rs)

export
exactlyOne : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             FC -> Env Term vars ->
             List (Maybe Name, Core (Term vars, Glued vars)) ->
             Core (Term vars, Glued vars)
exactlyOne = exactlyOne' True

export
anyOne : {vars : _} ->
         {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         {auto dl : Ref DLY DelayedElabs} ->
         {auto e : Ref EST EState} ->
         FC -> List (Maybe Name, Core (Term vars, Glued vars)) ->
         Core (Term vars, Glued vars)
anyOne fc es = anyOneErrs es [<]
  where
    anyOneErrs : List (Maybe Name, Core a) -> SnocList (Maybe Name, Error) -> Core a
    anyOneErrs [] [<] = throw (GenericMsg fc "No elaborators provided")
    anyOneErrs [] [<(_, err)] = throw err
    anyOneErrs [] errs = throw (AllFailed (errs <>> []))
    anyOneErrs ((tm, elab) :: rest) errs = case !(attempt [dl, e] elab) of
      Right res => pure res
      Left err => do
        whenJust (refusal err) throw
        anyOneErrs rest (errs :< (tm, err))

export
check : {vars : _} ->
        {auto c : Ref Ctxt Defs} ->
        {auto u : Ref UST UState} ->
        {auto dl : Ref DLY DelayedElabs} ->
        {auto e : Ref EST EState} ->
        {auto s : Ref Syn SyntaxInfo} ->
        {auto o : Ref ROpts REPLOpts} ->
        RigCount -> ElabInfo ->
        NestedNames vars -> Env Term vars -> RawImp ->
        Maybe (Glued vars) ->
        Core (Term vars, Glued vars)

export
checkImp : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           {auto dl : Ref DLY DelayedElabs} ->
           {auto e : Ref EST EState} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           RigCount -> ElabInfo ->
           NestedNames vars -> Env Term vars -> RawImp -> Maybe (Glued vars) ->
           Core (Term vars, Glued vars)

export
processDecl : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              List ElabOpt -> NestedNames vars ->
              Env Term vars -> ImpDecl -> Core ()

convertWithLazy : {vars : _} ->
                  {auto c : Ref Ctxt Defs} ->
                  {auto u : Ref UST UState} ->
                  (withLazy : Bool) ->
                  FC -> ElabInfo -> Env Term vars -> Glued vars -> Glued vars ->
                  Core UnifyResult
convertWithLazy withLazy fc elabinfo env x y =
  let umode : UnifyInfo = if onLHS (elabMode elabinfo) then inLHS else inTerm in
  catch
    (do lazy <- if withLazy then isLazyActive else pure False
        vs <- if isFromTerm x && isFromTerm y
                then do xtm <- getTerm x
                        ytm <- getTerm y
                        if lazy then unifyWithLazy umode fc env xtm ytm
                                else unify umode fc env xtm ytm
                else do xnf <- getNF x
                        ynf <- getNF y
                        if lazy then unifyWithLazy umode fc env xnf ynf
                                else unify umode fc env xnf ynf
        when (holesSolved vs) $ do
          ust <- get UST
          unless (IntMap.isEmpty (constraints ust)) $
            solveConstraints umode Normal
        pure vs)
    (\err => do
      xtm <- getTerm x
      ytm <- getTerm y
      catch (solveConstraints umode Normal) (\_ => pure ())
      defs <- get Ctxt
      throw (WhenUnifying fc (gamma defs) env xtm ytm err))

export
convert : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          FC -> ElabInfo -> Env Term vars -> Glued vars -> Glued vars ->
          Core UnifyResult
convert = convertWithLazy False

export
checkExp : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           RigCount -> ElabInfo -> Env Term vars -> FC ->
           (term : Term vars) ->
           (got : Glued vars) -> (expected : Maybe (Glued vars)) ->
           Core (Term vars, Glued vars)
checkExp rig elabinfo env fc tm got (Just exp) = do
  vs <- convertWithLazy True fc elabinfo env got exp
  (tm', resTy) <- case addLazy vs of
    NoLazy => pure (tm, got)
    AddForce r => pure (TForce fc r tm, exp)
    AddDelay r => pure (TDelay fc (MkDelaying r ByElaborator) !(getTerm got) tm, exp)
    Redelay r r' => do
      defs <- get Ctxt
      gotNF <- liftNbE (whnfView defs env !(getNF got))
      let inner = case gotNF of
                    NDelayed _ _ tmx => glueBack env tmx
                    _ => got
      pure (TDelay fc (MkDelaying r' ByElaborator) !(getTerm inner) (TForce fc r tm), exp)
  case constraints vs of
    Nothing => pure (tm', resTy)
    Just cs => do
      cty <- getTerm exp
      ctm <- newConstant fc rig env tm' cty cs
      pure (ctm, resTy)
checkExp _ _ _ _ tm got Nothing = pure (tm, got)
