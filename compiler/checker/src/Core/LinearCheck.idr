-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.LinearCheck

import Core.Case.CaseBuilder
import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Options
import Core.UnifyState
import Core.Value

import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.List.SizeOf
import Libraries.Data.SnocList.SizeOf

import Array
import Data.List
import Data.Nat
import Linear.Notation

%default covering

-- The uses of the binders in scope, one for each use in a linear context,
-- each naming the binder it uses. A binder's quantity is the sum of its
-- uses in 0/1/ω, which is all a check of it reads.
Usage : Scoped
Usage vars = List (Var vars)

-- Order is unobservable. Interleaving only walks as far as the shorter
-- input, so adding one argument never copies the accumulated spine.
total
weight : (a -> Nat) -> List a -> Nat
weight w [] = Z
weight w (x :: xs) = w x + weight w xs

total
0 conserved : (w : a -> Nat) -> (xs, ys : List a) ->
              weight w (interleave xs ys) = weight w xs + weight w ys
conserved w [] ys = Refl
conserved w (x :: xs) ys =
  trans (cong (w x +) (trans (conserved w ys xs) (plusCommutative (weight w ys) (weight w xs))))
        (plusAssociative (w x) (weight w xs) (weight w ys))

||| The quantity each binder of a scope is used at, by its position.
Uses : Scoped
Uses vars = Array [<length vars] RigCount

||| Closes a binder's scope: the sum of the binder's uses in 0/1/ω, and the
||| uses of the binders outside it, in the scope outside.
closeScope : Usage (n :: vars) -> (RigCount, Usage vars)
closeScope [] = (erased, [])
closeScope (MkVar First :: us) = let (q, outer) = closeScope us in (linear |+| q, outer)
closeScope (MkVar (Later p) :: us) = let (q, outer) = closeScope us in (q, MkVar p :: outer)

||| The binder a use names, as a place in its scope.
binderOf : Var vars -> Index [<length vars]
binderOf (MkVar p) = [<finIdx p]

||| Accumulate directly into the one slot each use names.
usesOf : {vars : _} -> Usage vars -> Uses vars
usesOf us = unrestricted $ LArray.withArray [<length vars] erased $ \slots =>
  LArray.freeze (tally us slots)
  where
    tally : Usage vars -> (1 _ : LArray [<length vars] RigCount) -> LArray [<length vars] RigCount
    tally [] slots = slots
    tally (MkVar p :: rest) slots = tally rest (LArray.modify1 slots (finIdx p) (|+| linear))

||| The number of uses a message about a binder names. A quantity keeps no
||| count past one, so the uses of a binder used many times are counted for
||| the message, once, as it is thrown.
usesNamed : RigCount -> Var vars -> Usage vars -> Nat
usesNamed Rig0 _ _ = 0
usesNamed Rig1 _ _ = 1
usesNamed RigW v us = weight (\u => if u == v then 1 else 0) us

||| The quantity a let's value is read at: once, whatever its binder's
||| quantity, as the let evaluates it once, unless the binder is erased.
evaluatedOnce : RigCount -> RigCount
evaluatedOnce rigc = if isErased rigc then erased else linear

||| The quantity a let binds at: its own, unless its value consumes a
||| linear binder (its uses, read once, name one), when the value can be
||| had once only, and so can the let. Decided from the uses, as data, here,
||| where a case block the value applies has its uses read.
letQuantity : Env Term vars -> RigCount -> Usage vars -> RigCount
letQuantity env rigc vs
    = if not (isErased rigc) && any consumed vs then linear else rigc
  where
    consumed : Var vars -> Bool
    consumed (MkVar p) = isLinear (multiplicityAt p env)

||| Whether a hole a linear variable reaches takes the variable's use: the
||| use found nowhere else, it is left to the hole, at the variable's own
||| quantity; found elsewhere, the hole may not use the variable at all.
data HoleUse = TakesUse | TakesNone

||| The hole use of a variable used as `used` outside its holes.
holeUseOf : RigCount -> HoleUse
holeUseOf used = if isErased used then TakesUse else TakesNone

||| Once one hole or subterm takes a linear variable's use, siblings may not.
remainingUse : HoleUse -> Bool -> HoleUse
remainingUse _ True = TakesNone
remainingUse u False = u

mutual
  updateHoleUsageArgs : {0 vars : _} ->
                        {auto c : Ref Ctxt Defs} ->
                        {auto u : Ref UST UState} ->
                        (useInHole : HoleUse) ->
                        Var vars -> List (Var vars) ->
                        List (Term vars) -> Core Bool
  updateHoleUsageArgs useInHole var zs [] = pure False
  updateHoleUsageArgs useInHole var zs (a :: as)
      = do h <- updateHoleUsage useInHole var zs a
           h' <- updateHoleUsageArgs (remainingUse useInHole h) var zs as
           pure (h || h')

  -- The assumption here is that hole types are abstracted over the entire
  -- environment, so that they have the appropriate number of function
  -- arguments and there are no lets
  updateHoleType : {0 vars : _} ->
                   {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   (useInHole : HoleUse) ->
                   Var vars -> List (Var vars) ->
                   Term vs -> List (Term vars) ->
                   Core (Bool, Term vs)
  updateHoleType useInHole var zs (Bind bfc nm (Pi fc' c e ty) sc) (Local _ r v _ :: as)
      -- if the argument to the hole type is the variable of interest,
      -- and the variable should be used in the hole, narrow it to Rig1
      -- (unless already erased), otherwise set it to Rig0
      = if varIdx var == v
           then do (_, scty) <- updateHoleType TakesNone var zs sc as
                   let c' = case useInHole of
                                 TakesUse => if isErased c then erased else linear
                                 TakesNone => erased
                   let taken = case useInHole of
                                    TakesUse => not (isErased c)
                                    TakesNone => True
                   pure (taken, Bind bfc nm (Pi fc' c' e ty) scty)
           else do (matched, scty) <- updateHoleType useInHole var zs sc as
                   let c' = if elem v (map varIdx zs) then erased else c
                   pure (matched, Bind bfc nm (Pi fc' c' e ty) scty)
  updateHoleType useInHole var zs (Bind bfc nm (Pi fc' c e ty) sc) (a :: as)
      = do h <- updateHoleUsage TakesNone var zs a
           (matched, scty) <- updateHoleType (remainingUse useInHole h) var zs sc as
           pure (h || matched, Bind bfc nm (Pi fc' c e ty) scty)
  updateHoleType useInHole var zs ty as
      = do h <- updateHoleUsageArgs TakesNone var zs as
           pure (h, ty)

  updateHoleUsage : {0 vars : _} ->
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    (useInHole : HoleUse) ->
                    Var vars -> List (Var vars) ->
                    Term vars -> Core Bool
  updateHoleUsage useInHole (MkVar var) zs (Bind _ _ (Let _ _ val _) sc)
      = do h <- updateHoleUsage useInHole (MkVar var) zs val
           h' <- updateHoleUsage (remainingUse useInHole h) (MkVar (Later var)) (map weaken zs) sc
           pure (h || h')
  updateHoleUsage useInHole (MkVar var) zs (Bind _ n b sc)
      = updateHoleUsage useInHole (MkVar (Later var)) (map weaken zs) sc
  updateHoleUsage useInHole var zs (Meta fc n i args)
      = do defs <- get Ctxt
           Just gdef <- lookupCtxtExact (Resolved i) (gamma defs)
                | Nothing => updateHoleUsageArgs useInHole var zs args
           -- only update for holes with no definition yet, and only report
           -- the variable as taken when it actually matched a hole argument
           case definition gdef of
                Hole {} =>
                   do let ty = gdef.type
                      (matched, ty') <- updateHoleType useInHole var zs ty args
                      when (matched && ty' /= ty) $ do
                        updateTy i ty'
                        bumpEpoch
                        logTerm "quantity.hole.update" 5 ("New type of " ++
                                   show (fullname gdef)) ty'
                        logTerm "quantity.hole.update" 5 ("Updated from " ++
                                   show (fullname gdef)) ty
                      pure matched
                _ => updateHoleUsageArgs useInHole var zs args
  updateHoleUsage useInHole var zs (As _ _ a p)
      = do h <- updateHoleUsage useInHole var zs a
           h' <- updateHoleUsage (remainingUse useInHole h) var zs p
           pure (h || h')
  updateHoleUsage useInHole var zs (TDelayed _ _ t)
      = updateHoleUsage useInHole var zs t
  updateHoleUsage useInHole var zs (TDelay _ _ _ t)
      = updateHoleUsage useInHole var zs t
  updateHoleUsage useInHole var zs (TForce _ _ t)
      = updateHoleUsage useInHole var zs t
  updateHoleUsage useInHole var zs tm
      = case getFnArgs tm of
             (Ref _ _ fn, args) =>
                  -- no need to look inside 'fn' for holes since we did that
                  -- when working through lcheckDef recursively
                  updateHoleUsageArgs useInHole var zs args
             (f, []) => pure False
             (f, args) => updateHoleUsageArgs useInHole var zs (f :: args)

-- Update holes even when checking an erased context. A missing use can
-- belong to a hole or to the enclosing case, but neither excuses two. The
-- answer is whether a hole took the use. No open hole, no walk for one.
checkUse : {0 vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
           FC -> Name -> (binderRig, rig, used : RigCount) -> Var vars -> Usage vars ->
           Lazy (Usage vars) -> Term vars -> Lazy Bool -> Core Bool
checkUse fc nm binderRig rig used pos usage zs tm affine = do
  let True = isLinear binderRig | False => pure False
  found <- if IntMap.isEmpty (holes !(get UST)) then pure False
                                                else updateHoleUsage (holeUseOf used) pos (force zs) tm
  when (isLinear rig && not (isLinear used) && not (isErased used && (found || force affine))) $
    throw (LinearUsed fc (usesNamed used pos usage) nm)
  pure (found && isErased used)

-- The variable a case clause has an argument's one use in, which it may
-- leave to the caller unused: of two names, the one that holds the use, and
-- the pattern's where the other was renamed away (`v@_`). A constructor's
-- pattern, named or not, has taken the use from the caller.
heldIn : Term vars -> Maybe (Var vars)
heldIn (Local _ _ _ p) = Just (MkVar p)
heldIn (As _ UseLeft _ pat) = heldIn pat
heldIn (As _ UseRight as pat) = let under = heldIn pat in under *> (heldIn as <|> under)
heldIn _ = Nothing

-- The uses of a scope's binders that holes took.
checkEnvUsage : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                FC -> (held : List (Maybe (Var (done <>> vars)))) -> SizeOf done -> RigCount ->
                Env Term vars -> Usage (done <>> vars) -> Uses (done <>> vars) ->
                Term (done <>> vars) -> Core (Usage (done <>> vars))
checkEnvUsage fc held s rig [] _ _ _ = pure []
checkEnvUsage fc held s rig {vars = nm :: xs} (b :: env) usage uses tm = do
  let pos = mkVarChiply s
  taken <- checkUse fc nm (multiplicity b) rig (uses !! binderOf pos) pos usage [] tm (elem (Just pos) held)
  rest <- checkEnvUsage fc held (s :< nm) rig env usage uses tm
  pure (if taken then pos :: rest else rest)

localUses : {vars : Scope} -> {idx : Nat} -> (0 p : IsVar x idx vars) ->
            FC -> (available, rig : RigCount) -> Core (Usage vars)
localUses p fc available rig = do
  when (available < rig) (throw (LinearMisuse fc (nameAt p) available rig))
  pure (if isLinear rig then [MkVar p] else [])

-- A case can return an unused linear argument to its caller. No other
-- change to the telescope is expressible. The untouched suffix is shared.
data CaseUse : {0 ns : Scope} -> (0 ty : Term ns) -> Type where
  KeepRest : CaseUse ty
  KeepPi : CaseUse sc -> CaseUse (Bind bfc n (Pi pfc q argForm dom) sc)
  ErasePi : CaseUse sc -> CaseUse (Bind bfc n (Pi pfc Rig1 argForm dom) sc)

keepArg : CaseUse sc -> CaseUse (Bind bfc n (Pi pfc q argForm dom) sc)
keepArg KeepRest = KeepRest
keepArg use = KeepPi use

caseUses : (ty : Term ns) -> List (Maybe (Var vs)) -> Uses vs -> Usage vs -> CaseUse ty
caseUses (Bind _ _ (Pi _ Rig1 _ _) sc) (Just v :: args) uses taken =
  let rest = caseUses sc args uses taken in
  if isErased (uses !! binderOf v) && not (elem v taken) then ErasePi rest else keepArg rest
caseUses (Bind _ _ (Pi {}) sc) (_ :: args) uses taken = keepArg (caseUses sc args uses taken)
caseUses _ _ _ _ = KeepRest

-- Keep the erasures already found under reduced types. Each new erasure
-- updates both the binder and its installed argument position.
applyUses : Nat -> NatSet -> (ty : Term ns) -> CaseUse ty -> (Term ns, NatSet)
applyUses _ es ty KeepRest = (ty, es)
applyUses i es (Bind fc n b@(Pi {}) sc) (KeepPi rest) =
  let (sc', out) = applyUses (S i) es sc rest in (Bind fc n b sc', out)
applyUses i es (Bind fc n (Pi loc Rig1 info dom) sc) (ErasePi rest) =
  let (sc', out) = applyUses (S i) (NatSet.insert i es) sc rest in
  (Bind fc n (Pi loc Rig0 info dom) sc', out)

-- Only elimination needs the type of an already elaborated term.
-- Both readings check uses and rewrite holes. The outermost application
-- of a spine instantiates its codomain only for a further elimination.
data Reading : (0 result : Scoped) -> Type where
  CountUses : Reading (\_ => ())
  InferType : Reading Glued

observed : Reading result -> Glued vs -> result vs
observed CountUses _ = ()
observed InferType ty = ty

codomain : {auto c : Ref Ctxt Defs} -> Reading result -> Defs ->
           Env Term vs -> ScopeClosure vs -> Term vs -> Core (result vs)
codomain CountUses _ _ _ _ = pure ()
codomain InferType defs env sc arg = glueBack env <$> applyScope defs sc (toClosure defaultOpts env arg)

mutual
  lcheck : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState } ->
           Reading result -> RigCount -> Env Term vars -> Term vars ->
           Core (Term vars, result vars, Usage vars)
  lcheck {vars} need rig env tm@(Local fc _ _ prf)
      = do let MkBinderTail same shift b _ = getBinderTail prf env
           uses <- localUses prf fc (multiplicity b) rig
           pure (tm, observed need (GlueTail same shift env (binderType b)), uses)

  lcheck need rig env (Ref fc nt fn)
      = do Nothing <- unlisted nt fn | Just tm => lcheck need rig env (embed tm)
           logC "quantity" 15 $ do pure "lcheck Ref \{show (nt)} \{show !(toFullNames fn)}"
           ty <- lcheckDef fc rig fn
           pure (Ref fc nt fn, observed need (GlueClosed env [] ty), [])

  lcheck {vars} need rig env (Meta fc n idx args)
      = do defs <- get Ctxt
           Just gdef <- lookupCtxtExact (Resolved idx) (gamma defs)
                | _ => throw (UndefinedName fc n)
           -- A solved metavariable is expanded, at quantity 0 only when its
           -- type is defined elsewhere; one with no solution is checked as
           -- a metavariable. The type is read only where the answer
           -- depends on it.
           solution <- metaSolution (definition gdef)
           let elsewhere = case gdef.type of { Erased {} => solution; _ => Nothing }
           let expand = branchZero elsewhere solution rig
           logC "quantity" 10 $ do
             def <- case definition gdef of
                         PMDef _ margs body =>
                              walkTree body (\leaf, tree => case tree of
                                STerm _ x => do tm <- leafTerm leaf x
                                                tm' <- toFullNames tm
                                                pure (show tm')
                                _ => pure "")
                         _ => pure ""
             pure (show rig ++ ": " ++ show n ++ " " ++ show fc ++ "\n"
                     ++ show def)
           case expand of
              Just fn => lcheck need rig env (expandMeta fc fn args)
              Nothing =>
                   if (case definition gdef of { Hole {} => True; _ => isErased rig })
                      then do args' <- traverse (erasedArg env) args
                              case gdef.type of
                                   Erased {} => pure ()
                                   mty => do mtynf <- nfClosed defs env mty
                                             ignore $ applyPiArgs fc defs env mtynf args'
                              pure (Meta fc n idx args', observed need (GlueClosed env args' gdef.type), [])
                      else lcheckMeta need rig env fc n idx args [] (GlueClosed env [] gdef.type)

  lcheck need rig_in env (Bind fc nm b sc)
      = do (b', bt, usedb) <- lcheckBinder need rig env b
           -- Anything linear can't be used in the scope of a lambda, if we're
           -- checking in general context
           let env' = if rig_in == top
                         then case b of
                              Lam {} => eraseLinear env
                              _ => env
                         else env
           (sc', sct, usedsc) <- lcheck need rig (b' :: env') sc

           let (used_in, usedOutside) = closeScope usedsc
           ignore $ checkUse fc nm (multiplicity b') rig used_in first usedsc
                             (map weaken (getErased env')) sc' False
           let term = Bind fc nm b' sc'
               uses = interleave usedb usedOutside
           case need of
             CountUses => pure (term, (), uses)
             InferType => do ty <- either pure (\tb => gnf env . Bind fc nm tb <$> getTerm sct) bt
                             pure (term, ty, uses)
    where
      rig : RigCount
      rig = case b of
                 Pi {} =>
                      if isErased rig_in
                         then erased
                         else top -- checking as if an inspectable run-time type
                 Let {} => rig_in
                 _ => if isErased rig_in
                         then erased
                         else linear

  lcheck need rig env tm@(App fc f a)
      = do let Ref rc nt n = getFn tm | _ => lcheckApp need rig env fc f a
           Just fn <- unlisted nt n | _ => lcheckApp need rig env fc f a
           lcheck need rig env (expandMeta rc fn (getArgs tm))

  lcheck need rig env (As fc s as pat)
      = do (as', _) <- usedArg rig env as
           (pat', pty, u) <- lcheck need rig env pat
           pure (As fc s as' pat', pty, u)
  lcheck need rig env (TDelayed fc r ty)
      = do (ty', u) <- usedArg rig env ty
           pure (TDelayed fc r ty', observed need (gType fc (MN (known Ktop) 0)), u)
  lcheck need rig env (TDelay fc d ty val)
      = do ty' <- erasedArg env ty
           (val', gty, u) <- lcheck need rig env val
           let term = TDelay fc d ty' val'
           case need of
             CountUses => pure (term, (), u)
             InferType => do ty <- getTerm gty
                             pure (term, gnf env (TDelayed fc d.reason ty), u)
  lcheck need rig env (TForce fc r val)
      = do (val', gty, u) <- lcheck InferType rig env val
           tynf <- getNF gty
           case tynf of
                NDelayed _ r' narg
                    => if compatible r r'
                          then pure (TForce fc r val', observed need (glueBack env narg), u)
                          else throw (GenericMsg fc "Incompatible lazy reason in force")
                NApp _ (NMeta {}) _
                    => if isErased rig
                          then pure (TForce fc r val', observed need (gErased fc), u)
                          else throw (GenericMsg fc "Not a delayed type")
                _ => throw (GenericMsg fc "Not a delayed type")
  lcheck need rig env tm@(PrimVal fc c) = pure (tm, observed need (gnf env (primValType fc c)), [])
  lcheck need rig env tm@(Erased fc _) = pure (tm, observed need (gErased fc), [])
  lcheck need rig env tm@(TType fc _) = pure (tm, observed need (gType fc (MN (known Ktop) 0)), [])

  -- A local has no holes to rewrite. At zero even its quantity is immaterial.
  erasedArg : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              Env Term vars -> Term vars -> Core (Term vars)
  erasedArg _ t@(Local {}) = pure t
  erasedArg env t = fst <$> lcheck CountUses erased env t

  usedArg : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            RigCount -> Env Term vars -> Term vars -> Core (Term vars, Usage vars)
  usedArg Rig0 env t = (, []) <$> erasedArg env t
  usedArg rig env t@(Local fc _ _ p) = (t,) <$> localUses p fc (multiplicityAt p env) rig
  usedArg rig env t = do (t', _, uses) <- lcheck CountUses rig env t
                         pure (t', uses)

  -- A type binder gives its own type. A term binder wraps its body's type.
  lcheckBinder : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 Reading result -> RigCount -> Env Term vars -> Binder (Term vars) ->
                 Core (Binder (Term vars), Either (result vars) (Binder (Term vars)), Usage vars)
  lcheckBinder need rig env b = case b of
    Pi fc q p ty => do (t, gt, _) <- lcheck need (rig |*| q) env ty
                       pure (Pi fc q p t, Left gt, [])
    PVTy fc q ty => do (t, gt, _) <- lcheck need erased env ty
                       pure (PVTy fc q t, Left gt, [])
    Lam fc q p ty => do t <- erasedArg env ty
                        pure (Lam fc q p t, Right (Pi fc q p t), [])
    PVar fc q p ty => do t <- erasedArg env ty
                         pure (PVar fc q p t, Right (PVTy fc q t), [])
    Let fc q val ty => bound Let fc q val ty
    PLet fc q val ty => bound PLet fc q val ty
    where
      bound : (FC -> RigCount -> Term vars -> Term vars -> Binder (Term vars)) ->
              FC -> RigCount -> Term vars -> Term vars -> Core (Binder (Term vars), Either (result vars) (Binder (Term vars)), Usage vars)
      bound mk fc q val ty = do
        t <- erasedArg env ty
        (v, uses) <- usedArg (rig |*| evaluatedOnce q) env val
        let b' = mk fc (letQuantity env q uses) v t
        pure (b', Right b', uses)

  -- Each clause proposes the actual quantities of the case function.
  -- Matching a constructor consumes its linear argument. Only a local
  -- left unused by the entire clause can give that use back to the caller.
  getArgUsage : {auto c : Ref Ctxt Defs} -> {auto e : Ref UST UState} ->
                RigCount -> (ty : ClosedTerm) -> List Clause -> Core (CaseUse ty, List Clause, Bool)
  getArgUsage rig ty pats = do
    (use, cl, changed) :: rest <- traverse getPUsage pats | [] => pure (KeepRest, [], False)
    traverse_ (\(other, _, _) => agree ty use other) rest
    pure (use, cl :: map (\(_, c, _) => c) rest, changed || any (\(_, _, ch) => ch) rest)
    where
      getPUsage : Clause -> Core (CaseUse ty, Clause, Bool)
      getPUsage (MkClause penv lhs rhs un)
          = do logEnv "quantity" 10 "Env" penv
               logTerm "quantity" 10 "LHS" lhs
               logTerm "quantity" 5 "Linear check in case RHS" rhs
               (rhs', _, used) <- lcheck CountUses rig penv rhs
               log "quantity" 10 $ "Used: " ++ show used
               let held = map heldIn (getArgs lhs)
               let uses = usesOf used
               taken <- checkEnvUsage (getLoc rhs) held [<] rig penv used uses rhs'
               pure (caseUses ty held uses taken, MkClause penv lhs rhs' un, rhs /= rhs')

      agree : (t : Term ns) -> CaseUse t -> CaseUse t -> Core ()
      agree _ KeepRest KeepRest = pure ()
      agree (Bind _ _ _ sc) (KeepPi xs) (KeepPi ys) = agree sc xs ys
      agree (Bind _ _ _ sc) (KeepPi xs) KeepRest = agree sc xs KeepRest
      agree (Bind _ _ _ sc) KeepRest (KeepPi ys) = agree sc KeepRest ys
      agree (Bind _ _ _ sc) (ErasePi xs) (ErasePi ys) = agree sc xs ys
      agree (Bind _ n _ _) _ _ =
        throw (GenericMsg (getLoc ty) ("Inconsistent usage of " ++ show n ++ " in case branches"))

  lcheckDef : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> RigCount -> Name ->
              Core ClosedTerm
  lcheckDef fc rig n
      = do defs <- get Ctxt
           Just def <- lookupCtxtExact n (gamma defs)
                | Nothing => throw (UndefinedName fc n)
           when (def.multiplicity < rig) $
             do throw (LinearMisuse fc !(getFullName n) def.multiplicity rig)
           let PMDef info args (PendingCase tree cs) = def.definition | _ => pure def.type
           -- An erased visit cannot decide which arguments a runtime case consumes.
           let False = isErased rig | True => pure def.type
           let Just idx = getNameID n (gamma defs) | Nothing => throw (UndefinedName fc n)
           let clauseRig = if isErased rig then erased else linear
           Right (use, checked, changed) <- attempt [] (getArgUsage clauseRig def.type cs)
             | Left err => throw err
           let (ty, es) = applyUses 0 def.eraseArgs def.type use
           let revised = { type := ty, eraseArgs := es } def
           body <- case use of
             KeepRest => if changed then rebuilt revised info checked
                                    else pure (PMDef info args (LiveBody tree cs))
             _ => rebuilt revised info checked
           atotal <- toResolvedNames (NS builtinNS (knownUN Kassert_total))
           freshRefs <- case body of
                             PMDef _ _ b => NameMap.toList . CaseTree.addRefs atotal NameMap.empty <$> treeOf b
                             _ => pure (NameMap.toList (CaseTree.addRefs atotal NameMap.empty tree))
           ignore $ addDef (Resolved idx) ({ definition := body, refersToM := Just freshRefs } revised)
           bumpEpoch
           logTerm "quantity" 5 ("New type of " ++ show def.fullname) ty
           logTerm "quantity" 5 ("Updated from " ++ show def.fullname) def.type
           pure ty
    where
      -- A case block's tree is built before the check reads its clauses
      -- (`processDef` of the block, nested in its parent's elaboration), so
      -- the clauses the check changed, a let's quantity among them, are
      -- built into the tree again, which the definition then keeps.
      rebuilt : GlobalDef -> PMDefInfo -> List Clause -> Core Def
      rebuilt def info cs
          = do countWork { allocations $= S }
               (args ** (tree, _)) <- definitionTree def.location (multiplicity def) def.fullname def.type cs
               pure (PMDef info args (LiveBody tree cs))


  -- An application whose head is no such unknown: asked once for a spine.
  lcheckApp : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              Reading result -> RigCount -> Env Term vars -> FC -> Term vars -> Term vars -> Core (Term vars, result vars, Usage vars)
  lcheckApp need rig env fc f a
      = do logC "quantity" 15 $ do pure "lcheck App \{show !(toFullNames f)} \{show !(toFullNames a)}"
           countWork { spineTraversals $= S }
           (f', gfty, fused) <- case f of
                App gc g b => lcheckApp InferType rig env gc g b
                _ => lcheck InferType rig env f
           defs <- get Ctxt
           fty <- getNF gfty
           case undot fty of
                NBind _ _ (Pi _ rigf _ _) sc =>
                  if isErased rig
                     then do a' <- erasedArg env a
                             ty <- codomain need defs env sc a'
                             pure (App fc f' a', ty, [])
                     else do (a', aused) <- usedArg (rigf |*| rig) env a
                             ty <- codomain need defs env sc a'
                             pure (App fc f' a', ty, interleave aused fused)
                NApp _ (NRef _ n) _ =>
                      do Just _ <- lookupCtxtExact n (gamma defs)
                              | _ => throw (UndefinedName fc n)
                         needFunctionType f' gfty
                _ => needFunctionType f' gfty
    where
      needFunctionType : Term vars -> Glued vars -> Core _
      needFunctionType f gfty = do
           tfty <- getTerm gfty
           throw (GenericMsg fc ("Linearity checking failed on " ++ show !(toFullNames f) ++
                 " (" ++ show !(toFullNames tfty) ++ " not a function type)"))

      undot : NF vars -> NF vars
      undot (NErased _ (Dotted tm)) = tm
      undot tm = tm

  lcheckMeta : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
               Reading result -> RigCount -> Env Term vars -> FC -> Name -> Int ->
               (args, checked : List (Term vars)) -> Glued vars -> Core (Term vars, result vars, Usage vars)
  lcheckMeta CountUses _ _ fc n idx [] chk _ = pure (Meta fc n idx (reverse chk), (), [])
  lcheckMeta InferType _ env fc n idx [] chk ty = pure (Meta fc n idx (reverse chk), glueBack env !(getNF ty), [])
  lcheckMeta need rig env fc n idx (arg :: args) chk ty = do
    NBind _ _ (Pi _ q _ _) sc <- getNF ty
      | other => do t <- quoteCleared !(get Ctxt) env other
                    throw (GenericMsg fc ("Linearity checking failed on metavar "
                           ++ show !(toFullNames n) ++ " (" ++ show !(toFullNames t) ++ " not a function type)"))
    (a, used) <- usedArg (q |*| rig) env arg
    defs <- get Ctxt
    let _ :: _ = args | [] => pure (Meta fc n idx (reverse (a :: chk)), !(codomain need defs env sc a), used)
    (tm, gty, rest) <- lcheckMeta need rig env fc n idx args (a :: chk) !(codomain InferType defs env sc a)
    pure (tm, gty, interleave used rest)

-- Linearity check an elaborated term.
export
linearCheck : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> RigCount ->
              Env Term vars -> Term vars ->
              Core (Term vars)
linearCheck fc rig env tm
    = do logTerm "quantity" 5 "Linearity check on " tm
         logEnv "quantity" 5 "In env" env
         (tm', used) <- usedArg rig env tm
         log "quantity" 5 $ "Used: " ++ show used
         ignore $ checkEnvUsage fc [] [<] rig env used (usesOf used) tm'
         pure tm'

------------------------------------------------------------------------------
-- One bidirectional QTT acceptance kernel for candidate solved definitions.
-- Mutates neither Ctxt nor UST; shares the same elimination-spine and usage
-- rules as `linearCheck` without vouching `gErased` for ill-typed terms.
------------------------------------------------------------------------------

||| Pending definitional equality obligation deferred only when an open
||| metavariable blocks pure conversion during solution checking.
public export
data TypeObligation : Type where
  MkTypeObligation : {vars : Scope} -> FC -> Env Term vars ->
                     (got : NF vars) -> (expected : NF vars) ->
                     TypeObligation

hasOpenMeta : Defs -> NF vars -> Core Bool
hasOpenMeta defs nf
    = anyM isOpen (IntMap.keys (nfMetas (Just defs.gamma) IntMap.empty nf))
  where
    isOpen : Int -> Core Bool
    isOpen i = do
      Just gdef <- lookupCtxtExact (Resolved i) (gamma defs) | Nothing => pure False
      pure $ case definition gdef of
                  Hole {} => True
                  Guess {} => True
                  BySearch {} => True
                  Delayed => True
                  _ => False

holeMentions : {0 vars : Scope} -> {auto c : Ref Ctxt Defs} ->
               Var vars -> Term vars -> Core Bool
holeMentions (MkVar var) (Bind _ _ (Let _ _ val _) sc)
    = pure $ !(holeMentions (MkVar var) val) || !(holeMentions (MkVar (Later var)) sc)
holeMentions (MkVar var) (Bind _ _ _ sc)
    = holeMentions (MkVar (Later var)) sc
holeMentions var (Meta _ _ i args)
    = do defs <- get Ctxt
         case !(lookupCtxtExact (Resolved i) (gamma defs)) of
              Just gdef => case definition gdef of
                   Hole {} => pure $ any (sameLocal var) args || !(anyM (holeMentions var) args)
                   _ => anyM (holeMentions var) args
              Nothing => anyM (holeMentions var) args
  where
    sameLocal : Var vs -> Term vs -> Bool
    sameLocal v (Local _ _ idx _) = varIdx v == idx
    sameLocal _ _ = False
holeMentions var (As _ _ a p) = pure $ !(holeMentions var a) || !(holeMentions var p)
holeMentions var (TDelayed _ _ t) = holeMentions var t
holeMentions var (TDelay _ _ _ t) = holeMentions var t
holeMentions var (TForce _ _ t) = holeMentions var t
holeMentions var tm = case getFnArgs tm of
    (Ref {}, args) => anyM (holeMentions var) args
    (_, []) => pure False
    (f, args) => anyM (holeMentions var) (f :: args)

undotQTT : NF vars -> NF vars
undotQTT (NErased _ (Dotted tm)) = undotQTT tm
undotQTT tm = tm

unwindApp : List (FC, Term vars) -> Term vars -> (Term vars, List (FC, Term vars))
unwindApp acc (App afc g a) = unwindApp ((afc, a) :: acc) g
unwindApp acc hd = (hd, acc)

expectConv : {vars : Scope} -> {auto c : Ref Ctxt Defs} ->
             FC -> Env Term vars -> NF vars -> NF vars -> Core (List TypeObligation)
expectConv fc env got exp
    = do defs <- get Ctxt
         if !(convert defs env got exp)
            then pure []
            else if !(hasOpenMeta defs got) || !(hasOpenMeta defs exp)
                    then pure [MkTypeObligation fc env got exp]
                    else throw (CantConvert fc (gamma defs) env
                                            !(quoteCleared defs env got)
                                            !(quoteCleared defs env exp))

checkBinderUse : {vars : Scope} -> {auto c : Ref Ctxt Defs} ->
                 FC -> Name -> (binderRig, rig : RigCount) -> (affine : Bool) ->
                 (used : RigCount) -> Usage (nm :: vars) -> Term (nm :: vars) -> Core ()
checkBinderUse fc x binderRig rig affine used scUses sc
    = when (not (isErased rig) && isLinear binderRig && not (isLinear used)) $ do
        let okZero = isErased used && (affine || !(holeMentions first sc))
        unless okZero $ throw (LinearUsed fc (usesNamed used first scUses) x)

weakenGlued : {vars : Scope} -> {auto c : Ref Ctxt Defs} ->
              Env Term (x :: vars) -> Glued vars -> Core (Glued (x :: vars))
weakenGlued env' (GlueTerm _ tm) = pure (GlueTerm env' (weaken tm))
weakenGlued env' (GlueClosed _ args ty) = pure (GlueClosed env' (map weaken args) ty)
weakenGlued env' (GlueType fc u) = pure (GlueType fc u)
weakenGlued env' (GlueErased fc) = pure (GlueErased fc)
weakenGlued env' g = GlueTerm env' . weaken <$> getTerm g

mutual
  elimSpineQTT : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 IntMap () -> RigCount -> Env Term vars -> FC ->
                 NF vars -> List (FC, Term vars) ->
                 Core (NF vars, Usage vars, List TypeObligation)
  elimSpineQTT _ _ _ _ fty [] = pure (fty, [], [])
  elimSpineQTT visiting rig env fc fty ((afc, arg) :: rest)
      = do defs <- get Ctxt
           chargeWork defs.gamma.sessionTrace { spineTraversals $= S }
           case undotQTT fty of
                NBind _ _ (Pi _ q _ dom) sc => do
                  -- Always check argument against its Pi domain, even at Rig0.
                  (argUses, argObs) <- checkQTT visiting Z (rig |*| q) env arg (GlueClosure env dom)
                  cod <- applyScope defs sc (toClosure defaultOpts env arg)
                  (res, restUses, restObs) <- elimSpineQTT visiting rig env afc cod rest
                  pure (res, interleave argUses restUses, argObs ++ restObs)
                other =>
                  throw (NotFunctionType afc env !(quoteCleared defs env other))

  checkQTT : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             IntMap () -> (ambient : Nat) -> RigCount -> Env Term vars -> Term vars -> Glued vars ->
             Core (Usage vars, List TypeObligation)
  checkQTT _ _ _ _ (Erased _ Placeholder) _ = pure ([], [])
  checkQTT _ _ _ _ (Erased _ Impossible) _ = pure ([], [])
  checkQTT visiting ambient _ env (Erased _ (Dotted t)) exp
      = checkQTT visiting ambient erased env t exp
  checkQTT visiting ambient rig env (Bind fc x (Lam lfc q info dom) sc) exp
      = do defs <- get Ctxt
           let bodyRig = if isErased rig then erased else linear
           let env0 = if rig == top then eraseLinear env else env
           let (affine, innerAmb) = case ambient of
                                         S k => (True, k)
                                         Z => (False, Z)
           (pq, pdomTm, domObs, bodyEnv, bodyExp) <-
             case exp of
               GlueTerm _ (Bind _ _ (Pi _ pq _ pdom) psc) =>
                 do when (q /= pq) $ throw (LinearMisuse lfc x pq q)
                    dObs <- checkDom defs dom (gnf env pdom)
                    let dTm = case dom of { Erased _ Placeholder => pdom; _ => dom }
                    let bEnv = Lam lfc q info dTm :: env0
                    pure (pq, dTm, dObs, bEnv, GlueTerm bEnv (compatTerm (Ext Pre) psc))
               _ =>
                 do expNF <- getNF exp
                    case undotQTT expNF of
                         NBind _ _ (Pi _ pq _ pdom) psc =>
                           do when (q /= pq) $ throw (LinearMisuse lfc x pq q)
                              dObs <- checkDom defs dom (GlueClosure env pdom)
                              pdomTm <- quoteType defs env pdom
                              let dTm = case dom of { Erased _ Placeholder => pdomTm; _ => dom }
                              let bEnv = Lam lfc q info dTm :: env0
                              xn <- genVarName (known Kx)
                              scNF <- applyScope defs psc (toClosure defaultOpts env (Ref lfc Bound xn))
                              scTm <- quoteType defs env scNF
                              pure (pq, dTm, dObs, bEnv, GlueTerm bEnv (refsToLocals (Add x xn None) scTm))
                         other =>
                           throw (CantConvert lfc (gamma defs) env
                                              (Bind fc x (Lam lfc q info dom) sc)
                                              !(quoteCleared defs env other))
           (scUses, scObs) <- checkQTT visiting innerAmb bodyRig bodyEnv sc bodyExp
           let (usedIn, usedOut) = closeScope scUses
           checkBinderUse fc x pq bodyRig affine usedIn scUses sc
           pure (usedOut, domObs ++ scObs)
    where
      checkDom : Defs -> Term vars -> Glued vars -> Core (List TypeObligation)
      checkDom _ (Erased _ Placeholder) _ = pure []
      checkDom defs d pdom = do
        (_, _, dObs1) <- synthQTT visiting erased env d
        dObs2 <- expectConv lfc env !(nf defs env d) !(getNF pdom)
        pure (dObs1 ++ dObs2)
  checkQTT visiting ambient rig env (Bind fc x (Let lfc q val ty) sc) exp
      = do (_, tyObs) <- checkQTT visiting Z erased env ty (gType lfc (MN (known Ktop) 0))
           (valUses, valObs) <- checkQTT visiting Z (rig |*| evaluatedOnce q) env val (gnf env ty)
           let letQ = letQuantity env q valUses
           let bEnv = Let lfc letQ val ty :: env
           let (affine, innerAmb) = case ambient of
                                         S k => (True, k)
                                         Z => (False, Z)
           bodyExp <- weakenGlued bEnv exp
           (scUses, scObs) <- checkQTT visiting innerAmb rig bEnv sc bodyExp
           let (usedIn, usedOut) = closeScope scUses
           checkBinderUse fc x letQ rig affine usedIn scUses sc
           pure (interleave valUses usedOut, tyObs ++ valObs ++ scObs)
  checkQTT visiting _ rig env tm@(TDelay fc d ty val) exp
      = do expNF <- getNF exp
           case undotQTT expNF of
                NDelayed _ r inner =>
                  if compatible d.reason r
                     then do (_, tyObs1) <- checkQTT visiting Z erased env ty (gType fc (MN (known Ktop) 0))
                             tyObs2 <- expectConv fc env !(nf !(get Ctxt) env ty) inner
                             (valUses, valObs) <- checkQTT visiting Z rig env val (glueBack env inner)
                             pure (valUses, tyObs1 ++ tyObs2 ++ valObs)
                     else do defs <- get Ctxt
                             throw (CantConvert fc (gamma defs) env tm !(quoteCleared defs env expNF))
                _ => do (got, uses, obs1) <- synthQTT visiting rig env tm
                        obs2 <- expectConv fc env !(getNF got) expNF
                        pure (uses, obs1 ++ obs2)
  checkQTT visiting _ rig env tm exp
      = do (got, uses, obs1) <- synthQTT visiting rig env tm
           obs2 <- expectConv (getLoc tm) env !(getNF got) !(getNF exp)
           pure (uses, obs1 ++ obs2)

  synthQTT : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             IntMap () -> RigCount -> Env Term vars -> Term vars ->
             Core (Glued vars, Usage vars, List TypeObligation)
  synthQTT _ rig env (Local fc _ _ prf)
      = do let MkBinderTail same shift b _ = getBinderTail prf env
           uses <- localUses prf fc (multiplicity b) rig
           pure (GlueTail same shift env (binderType b), uses, [])
  synthQTT visiting rig env (Ref fc nt fn)
      = do Nothing <- unlisted nt fn | Just tm => synthQTT visiting rig env (embed tm)
           defs <- get Ctxt
           Just gdef <- lookupCtxtExact fn (gamma defs)
             | Nothing => throw (UndefinedName fc fn)
           when (gdef.multiplicity < rig) $
             throw (LinearMisuse fc !(getFullName fn) gdef.multiplicity rig)
           pure (GlueClosed env [] gdef.type, [], [])
  synthQTT _ _ env (PrimVal fc x)
      = pure (gnf env (primValType fc x), [], [])
  synthQTT _ _ _ (TType fc _)
      = pure (gType fc (MN (known Ktop) 0), [], [])
  synthQTT visiting rig env (TDelayed fc _ ty)
      = do (u, obs) <- checkQTT visiting Z rig env ty (gType fc (MN (known Ktop) 0))
           pure (gType fc (MN (known Ktop) 0), u, obs)
  synthQTT visiting rig env (TDelay fc d ty val)
      = do (_, tyObs) <- checkQTT visiting Z erased env ty (gType fc (MN (known Ktop) 0))
           (valUses, valObs) <- checkQTT visiting Z rig env val (gnf env ty)
           pure (gnf env (TDelayed fc d.reason ty), valUses, tyObs ++ valObs)
  synthQTT visiting rig env (TForce fc r val)
      = do (gty, uses, obs) <- synthQTT visiting rig env val
           tynf <- getNF gty
           case undotQTT tynf of
                NDelayed _ r' inner =>
                  if compatible r r'
                     then pure (glueBack env inner, uses, obs)
                     else throw (GenericMsg fc "Incompatible lazy reason in force")
                _ => throw (GenericMsg fc "Not a delayed type")
  synthQTT visiting rig env tm@(App fc _ _)
      = do let (hd, args) = unwindApp [] tm
           case hd of
                Ref rc nt n => do
                  Nothing <- unlisted nt n
                    | Just fn => synthQTT visiting rig env (expandMeta rc fn (map snd args))
                  (ghd, hdUses, hdObs) <- synthQTT visiting rig env hd
                  (res, spUses, spObs) <- elimSpineQTT visiting rig env fc !(getNF ghd) args
                  pure (glueBack env res, interleave hdUses spUses, hdObs ++ spObs)
                _ => do
                  (ghd, hdUses, hdObs) <- synthQTT visiting rig env hd
                  (res, spUses, spObs) <- elimSpineQTT visiting rig env fc !(getNF ghd) args
                  pure (glueBack env res, interleave hdUses spUses, hdObs ++ spObs)
  synthQTT visiting rig env (Meta fc n idx args)
      = do when (isJust (IntMap.lookup idx visiting)) $
             throw (GenericMsg fc ("Cyclic metavariable reference: " ++ show n))
           defs <- get Ctxt
           Just gdef <- lookupCtxtExact (Resolved idx) (gamma defs)
             | Nothing => throw (UndefinedName fc n)
           let visiting' = IntMap.insert idx () visiting
           let argRig = case definition gdef of
                             Hole {} => erased
                             _ => rig
           (res, uses, obs) <- elimSpineQTT visiting' argRig env fc
                                            !(nfClosed defs env gdef.type)
                                            (map (fc,) args)
           pure (glueBack env res, uses, obs)
  synthQTT visiting rig env (Bind fc x (Pi pfc q info dom) sc)
      = do (_, dObs) <- checkQTT visiting Z (rig |*| q) env dom (gType pfc (MN (known Ktop) 0))
           let scRig = if isErased rig then erased else top
           let bEnv = Pi pfc q info dom :: env
           (_, scObs) <- checkQTT visiting Z scRig bEnv sc (gType fc (MN (known Ktop) 0))
           pure (gType fc (MN (known Ktop) 0), [], dObs ++ scObs)
  synthQTT visiting rig env (Bind fc x (PVTy pfc q dom) sc)
      = do (_, dObs) <- checkQTT visiting Z erased env dom (gType pfc (MN (known Ktop) 0))
           (_, scObs) <- checkQTT visiting Z erased (PVTy pfc q dom :: env) sc (gType fc (MN (known Ktop) 0))
           pure (gType fc (MN (known Ktop) 0), [], dObs ++ scObs)
  synthQTT visiting rig env (Bind fc x (PVar pfc q info dom) sc)
      = do (_, dObs) <- checkQTT visiting Z erased env dom (gType pfc (MN (known Ktop) 0))
           (scTy, scUses, scObs) <- synthQTT visiting rig (PVar pfc q info dom :: env) sc
           let (_, usedOut) = closeScope scUses
           scTyTm <- getTerm scTy
           pure (gnf env (Bind fc x (PVTy pfc q dom) scTyTm), usedOut, dObs ++ scObs)
  synthQTT visiting rig env (Bind fc x (Lam lfc q info dom) sc)
      = do (_, dObs) <- checkQTT visiting Z erased env dom (gType lfc (MN (known Ktop) 0))
           let bodyRig = if isErased rig then erased else linear
           let env0 = if rig == top then eraseLinear env else env
           let bEnv = Lam lfc q info dom :: env0
           (scTy, scUses, scObs) <- synthQTT visiting bodyRig bEnv sc
           let (usedIn, usedOut) = closeScope scUses
           checkBinderUse fc x q bodyRig False usedIn scUses sc
           scTyTm <- getTerm scTy
           pure (gnf env (Bind fc x (Pi lfc q info dom) scTyTm), usedOut, dObs ++ scObs)
  synthQTT visiting rig env (Bind fc x (Let lfc q val ty) sc)
      = do (_, tyObs) <- checkQTT visiting Z erased env ty (gType lfc (MN (known Ktop) 0))
           (valUses, valObs) <- checkQTT visiting Z (rig |*| evaluatedOnce q) env val (gnf env ty)
           let letQ = letQuantity env q valUses
           let bEnv = Let lfc letQ val ty :: env
           (scTy, scUses, scObs) <- synthQTT visiting rig bEnv sc
           let (usedIn, usedOut) = closeScope scUses
           checkBinderUse fc x letQ rig False usedIn scUses sc
           scTyTm <- getTerm scTy
           pure (gnf env (Bind fc x (Let lfc letQ val ty) scTyTm), interleave valUses usedOut, tyObs ++ valObs ++ scObs)
  synthQTT visiting rig env (Bind fc x (PLet lfc q val ty) sc)
      = do (_, tyObs) <- checkQTT visiting Z erased env ty (gType lfc (MN (known Ktop) 0))
           (valUses, valObs) <- checkQTT visiting Z (rig |*| evaluatedOnce q) env val (gnf env ty)
           let letQ = letQuantity env q valUses
           let bEnv = PLet lfc letQ val ty :: env
           (scTy, scUses, scObs) <- synthQTT visiting rig bEnv sc
           let (usedIn, usedOut) = closeScope scUses
           checkBinderUse fc x letQ rig False usedIn scUses sc
           scTyTm <- getTerm scTy
           pure (gnf env (Bind fc x (PLet lfc letQ val ty) scTyTm), interleave valUses usedOut, tyObs ++ valObs ++ scObs)
  synthQTT visiting rig env (As _ _ as pat)
      = do (_, _, asObs) <- synthQTT visiting erased env as
           (pty, uses, pObs) <- synthQTT visiting rig env pat
           pure (pty, uses, asObs ++ pObs)
  synthQTT visiting _ env (Erased _ (Dotted t))
      = synthQTT visiting erased env t
  synthQTT _ _ _ (Erased fc _)
      = throw (GenericMsg fc "Cannot synthesize type of erased placeholder")

||| Bidirectional QTT acceptance check of a closed candidate solution against
||| its declared type and multiplicity. Read-only: mutates neither Ctxt nor UST.
export
checkSolutionQTT : {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   FC -> RigCount -> (ambient : Nat) ->
                   (rhs : ClosedTerm) -> (expectedTy : ClosedTerm) ->
                   Core (List TypeObligation)
checkSolutionQTT fc rig ambient rhs expectedTy
    = snd <$> checkQTT IntMap.empty ambient rig Env.empty rhs (gnf Env.empty expectedTy)
