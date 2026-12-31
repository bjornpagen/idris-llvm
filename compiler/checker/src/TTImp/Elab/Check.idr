-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Check

import Core.Env
import Core.Normalise
import Core.Unify
import Core.Value

import Idris.Syntax

import TTImp.TTImp

import Data.Either
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.UserNameMap
import Libraries.Data.WithDefault

%default covering

public export
data ElabMode = InType | InLHS RigCount | InExpr | InTransform

-- Only open inference and implicit-binder metas of the current elaboration may
-- be generalised or copied.
export
elaborationHole : {auto u : Ref UST UState} -> Defs -> MetaId -> Core (Maybe MetaEntry)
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

-- An implicit or pattern binding, in the scope it was made in or has been
-- brought out to, `bindDepth` binders deep. Going under a binder leaves it as
-- it is, and only what a scope itself bound is strengthened on the way out.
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
bindingRig : ImplBinding -> RigCount
bindingRig (MkImplBinding _ (NameBinding _ _ c _ _ _)) = c
bindingRig (MkImplBinding _ (AsBinding _ c _ _ _ _)) = c

export
setBindingRig : RigCount -> ImplBinding -> ImplBinding
setBindingRig c (MkImplBinding d (NameBinding mid fc _ p tm ty)) =
  MkImplBinding d (NameBinding mid fc c p tm ty)
setBindingRig c (MkImplBinding d (AsBinding mid _ p tm ty pat)) =
  MkImplBinding d (AsBinding mid c p tm ty pat)

||| Two scopes of one length: a term of the first is one of the second, as
||| a variable is its place.
export
renaming : (xs, ys : Scope) -> Maybe (CompatibleVars xs ys)
renaming [] [] = Just Pre
renaming (_ :: xs) (_ :: ys) = Ext <$> renaming xs ys
renaming _ _ = Nothing

-- Where the scope `at` is in one under more binders.
within : (at, vars : Scope) -> Maybe (here : Scope ** (CompatibleVars at here, Thin here vars))
within at vars = go (length vars `minus` length at) vars
  where
    go : Nat -> (vs : Scope) -> Maybe (here : Scope ** (CompatibleVars at here, Thin here vs))
    go (S k) (_ :: vs) = map (\(here ** (same, sub)) => (here ** (same, Drop sub))) (go k vs)
    go _ vs = map (\same => (vs ** (same, Refl))) (renaming at vs)

export
weakenBindingAt : {vars : Scope} -> FC -> ImplBinding -> Core (ImplBindingAt vars)
weakenBindingAt fc (MkImplBinding _ {bindVars} b) = do
  let Just (_ ** (same, sub)) = within bindVars vars
        | Nothing => throw (InternalError "An implicit binding is of another scope")
  let into : Term bindVars -> Term vars
      into tm = thin (compatNs same tm) sub
  pure $ case b of
    NameBinding mid loc c p tm ty => NameBinding mid loc c (map into p) (into tm) (into ty)
    AsBinding mid c p tm ty pat => AsBinding mid c (map into p) (into tm) (into ty) (into pat)

||| The environment the elaborator runs in, as `vars` holds it. Its names are
||| parametric as far as a case expression goes, and are all that an unbound
||| implicit can depend on.
public export
data OuterScope : Scope -> Type where
  MkOuterScope : {outer : Scope} -> Env Term outer -> Thin outer vars -> OuterScope vars

||| A hole to add as an unbound implicit if it is still one when those are
||| added, and the outer environment as its scope holds it.
public export
record BindIfUnsolved where
  constructor MkBindIfUnsolved
  metaId   : MetaId
  holeName : Name
  loc      : FC
  rig      : RigCount
  {siteVars : Scope}
  env      : Env Term siteVars
  info     : PiInfo (Term siteVars)
  tm, type : Term siteVars
  site     : OuterScope siteVars

-- The state of one elaboration, the same at every binder it goes under.
public export
record EState where
  constructor MkEState
  -- The function or constructor being worked on (resolved id)
  defining         : Int
  outer            : (at : Scope ** OuterScope at)
  -- The binders in scope, innermost first, each by a number of its own
  binders          : List Int
  nextBinder       : Int
  -- What each implicit or pattern variable elaborated to
  boundNames       : List (Name, ImplBinding)
  -- Those which haven't been bound yet
  toBind           : List (Name, ImplBinding)
  bindIfUnsolved   : List BindIfUnsolved
  -- Names bound on a left-hand side outside a dot pattern: every occurrence
  -- but the first needs to be dotted
  lhsPatVars       : List Name
  -- The linear binders used so far, by number
  linearUsed       : IntMap ()
  -- Things to save, even if solved
  saveHoles        : NameMap ()
  -- The holes standing for arguments the patterns leave to unification
  -- (`leftToUnification`)
  marks            : List Name
  -- Whether an expression stands where no pattern can (`checkDots`), and
  -- where the holes of `marks` stand in the pattern, read by `checkBindHere`
  -- before their solutions are put in
  unified          : (Bool, Unified)
  -- What a user name is known to be, with no disambiguation: used in
  -- with-expressions
  unambiguousNames : UserNameMap (Name, Int, GlobalDef)

export
data EST : Type where

export
initEStateSub : {outer, vars : _} ->
                Int -> Env Term outer -> Env Term vars -> Thin outer vars -> EState
initEStateSub n oenv venv sub = MkEState
  { defining = n
  , outer = (vars ** MkOuterScope oenv sub)
  , binders = numbered 0 venv
  , nextBinder = lengthInt venv
  , boundNames = []
  , toBind = []
  , bindIfUnsolved = []
  , lhsPatVars = []
  , linearUsed = IntMap.empty
  , saveHoles = empty
  , marks = []
  , unified = (False, noneUnified)
  , unambiguousNames = empty
  }
  where
    numbered : Int -> Env Term vs -> List Int
    numbered _ [] = []
    numbered i (_ :: env) = i :: numbered (i + 1) env

||| The outer environment as the current scope holds it.
export
outerScope : {vars : Scope} -> EState -> Core (OuterScope vars)
outerScope est = do
  let (at ** MkOuterScope env sub) = est.outer
  let Just (_ ** (same, into)) = within at vars
        | Nothing => throw (InternalError "The outer environment is of another scope")
  let (_ ** (same', sub')) = renamed same sub
  pure (MkOuterScope (renamedEnv same' env) (chain sub' into))
  where
    renamed : {xs, zs : Scope} -> CompatibleVars ys zs -> Thin xs ys ->
              (ws : Scope ** (CompatibleVars xs ws, Thin ws zs))
    renamed Pre th = (xs ** (Pre, th))
    renamed same Refl = (zs ** (same, Refl))
    renamed {zs = _ :: _} (Ext same) (Drop th) =
      let (ws ** (same', th')) = renamed same th in (ws ** (same', Drop th'))
    renamed {xs = _ :: _} {zs = z :: _} (Ext same) (Keep th) =
      let (ws ** (same', th')) = renamed same th in (z :: ws ** (Ext same', Keep th'))

    renamedEnv : CompatibleVars xs ys -> Env Term xs -> Env Term ys
    renamedEnv Pre env = env
    renamedEnv (Ext same) (b :: env) = map (compatNs same) b :: renamedEnv same env

||| Unbound implicits have access to whatever is in scope here.
export
enterBindHere : {vars : _} -> Env Term vars -> EState -> EState
enterBindHere env = { outer := (vars ** MkOuterScope env Refl), bindIfUnsolved := [] }

||| Note a use of a linear variable.
export
markUsed : Var vars -> EState -> EState
markUsed v est = case drop (varIdx v) est.binders of
  binder :: _ => { linearUsed $= IntMap.insert binder () } est
  [] => est

||| Which binders in scope are linear and used, innermost first.
export
usedBinders : EState -> List Bool
usedBinders est = map (\binder => isJust (IntMap.lookup binder est.linearUsed)) est.binders

export
saveHole : {auto e : Ref EST EState} -> Name -> Core ()
saveHole n = update EST { saveHoles $= insert n () }

-- Bring out of a binder's scope what was bound in it.
strengthened : {n, vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               FC -> Env Term (n :: vars) -> Defs -> (depth : Int) ->
               (Name, ImplBinding) -> Core (Name, ImplBinding)
strengthened fc env defs depth (f, ib) =
  if ib.bindDepth < depth
    then pure (f, ib)
    else (\b => (f, MkImplBinding (depth - 1) {bindVars = vars} b)) <$> (out !(weakenBindingAt fc ib))
  where
    -- Remove any instance of the top level local variable from an
    -- application. Fail if it turns out to be necessary.
    -- NOTE: While this isn't strictly correct given the type of the hole
    -- which stands for the unbound implicits, it's harmless because we
    -- never actually *use* that hole: this process is only to ensure that the
    -- unbound implicit doesn't depend on any variables it doesn't have
    -- in scope.
    removeArg : Term (n :: vars) -> Maybe (Term vars)
    removeArg tm = do
      let (fn, args) = getFnArgs tm
          other = \case Local _ _ ix => ix /= MkIx 0
                        _ => True
      args' <- traverse (\arg => shrink arg (Drop Refl)) (filter other args)
      pure (apply (getLoc fn) !(shrink fn (Drop Refl)) args')

    out : ImplBindingAt (n :: vars) -> Core (ImplBindingAt vars)
    out (NameBinding mid loc c p tm ty) = do
      tmnf <- normaliseHoles defs env tm
      tynf <- normaliseHoles defs env ty
      let Just b = [| NameBinding (pure mid) (pure loc) (pure c) (shrinkPi p (Drop Refl))
                                  (removeArg tmnf) (shrinkType tynf (Drop Refl)) |]
            | Nothing => throw (BadUnboundImplicit fc env f ty)
      pure b
    out (AsBinding mid c p tm ty pat) = do
      tmnf <- normaliseHoles defs env tm
      tynf <- normaliseHoles defs env ty
      patnf <- normaliseHoles defs env pat
      let Just b = [| AsBinding (pure mid) (pure c) (shrinkPi p (Drop Refl)) (shrink tmnf (Drop Refl))
                                (shrinkType tynf (Drop Refl)) (shrink patnf (Drop Refl)) |]
            | Nothing => throw (BadUnboundImplicit fc env f ty)
      pure b

||| Elaborate under a binder. What throws inside leaves the state as it was
||| there, so whoever goes on after an error restores the state it had.
export
inScope : {n, vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          {auto e : Ref EST EState} ->
          FC -> Env Term (n :: vars) ->
          Core a -> Core a
inScope fc env' elab = do
  est <- get EST
  put EST ({ binders $= (est.nextBinder ::), nextBinder $= (+ 1) } est)
  res <- elab
  inner <- get EST
  bound <- leaving inner.boundNames
  todo <- leaving inner.toBind
  put EST ({ binders := est.binders, boundNames := bound, toBind := todo } inner)
  pure res
  where
    leaving : List (Name, ImplBinding) -> Core (List (Name, ImplBinding))
    leaving [] = pure []
    leaving bs = traverse (strengthened fc env' !(get Ctxt) (lengthInt env')) bs

-- Return whether we already know the return type of the given function
-- type. If we know this, we can possibly infer some argument types before
-- elaborating them, which might help us disambiguate things more easily.
export
concrete : {auto c : Ref Ctxt Defs} -> {vars : _} -> Defs -> Env Term vars -> NF vars -> Core Bool
concrete defs env ty = pure $ case snd !(signature defs env ty) of
  NDCon {} => True
  NTCon {} => True
  NPrimVal {} => True
  NType {} => True
  _ => False

export
addBindIfUnsolved : {vars : _} ->
                    {auto e : Ref EST EState} ->
                    MetaId -> Name -> FC -> RigCount -> PiInfo (Term vars) ->
                    Env Term vars -> Term vars -> Term vars -> Core ()
addBindIfUnsolved mid hn fc r p env tm ty = do
  site <- outerScope !(get EST)
  update EST { bindIfUnsolved $= (MkBindIfUnsolved mid hn fc r env p tm ty site ::) }

||| The hole `nm` stands for an argument the clause leaves to unification:
||| an implicit it leaves out, of the definition or of a constructor in a
||| pattern, or a wildcard. On a left-hand side, what unification puts there
||| is no pattern the clause writes, and the case tree reads where the hole
||| stood (`unified`).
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

-- A universe has a fresh identity for sharing and readback. The name
-- claim itself supplies the reverse mapping needed by the TTC writer.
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

-- What the caller knows of an argument's type: the head of a continuation's
-- result, and once under the continuation's binder, that head itself.
public export
data ContHint = NoContHint | PendingCont Name (vs : Scope ** Term vs) | ActiveResult Name

public export
record ElabInfo where
  constructor MkElabInfo
  elabMode     : ElabMode
  implicitMode : BindMode
  preciseInf   : Bool
  contHint     : ContHint

export
initElabInfo : ElabMode -> ElabInfo
initElabInfo m = MkElabInfo m NONE False NoContHint

export %inline
allowsBindIfUnsolved : ElabInfo -> Bool
allowsBindIfUnsolved info = case info.implicitMode of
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

successful : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             Bool -> -- constraints allowed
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
    -- Some errors, it's not worth trying all the possibilities because
    -- something serious has gone wrong, so just give up immediately.
    abandon : Error -> Bool
    abandon (UndefinedName {}) = True
    abandon (InType _ _ err) = abandon err
    abandon (InCon _ err) = abandon err
    abandon (InLHS _ _ err) = abandon err
    abandon (InRHS _ _ err) = abandon err
    abandon (AllFailed errs) = any (abandon . snd) errs
    abandon _ = False

export
exactlyOne : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             Bool -> FC -> Env Term vars ->
             List (Maybe Name, Core (Term vars, Glued vars)) ->
             Core (Term vars, Glued vars)
exactlyOne _ _ _ [(_, elab)] = elab
exactlyOne {vars} allowCons fc env all = do
  elabs <- successful allowCons all
  case getRight elabs of
    Right (res, end) => adopt [dl, e] end *> pure res
    Left [] => throw (AllFailed (lefts elabs))
    Left rs => do
      -- A candidate's own solutions are in place where it is shown.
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
           RigCount -> ElabInfo ->
           NestedNames vars -> Env Term vars -> RawImp -> Maybe (Glued vars) ->
           Core (Term vars, Glued vars)

export
processDecl : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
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
        when (holesSolved vs) $ solveConstraints umode Normal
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
      let inner = case !(getNF got) of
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
