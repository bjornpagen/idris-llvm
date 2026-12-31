-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab

import Core.Context
import Core.Env
import Core.LinearCheck
import Core.Unify

import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.Elab.Term
import TTImp.TTImp

import Libraries.Data.IntMap
import Libraries.Data.NameMap

%default covering

-- The names the pattern-lets give a left-hand side's binders, keyed by target
-- binder depth so shadowing never collides; the first written wins and its
-- own depth is kept so only that exact PLet is dropped.
findPLetRenames : {vars : Scope} ->
                  Int -> Term vars -> IntMap (RigCount, Name, Int)
findPLetRenames {vars} d (Bind _ n (PLet _ c (Local _ _ ix) _) sc) =
  let i = ix.unIx in
  case (i < d, scopeNameAt {vars} (MkVar ix)) of
    (True, MN {}) => IntMap.insert (d - 1 - i) (c, n, d) (findPLetRenames (d + 1) sc)
    _ => findPLetRenames (d + 1) sc
findPLetRenames d (Bind _ _ _ sc) = findPLetRenames (d + 1) sc
findPLetRenames _ _ = IntMap.empty

-- What the binders of a left-hand side met so far made of its scope,
-- innermost first: each binder kept, perhaps under a new name, or gone, its
-- variable now the one it named; past the first binder touched, the scope as
-- it was.
data Pruned : (xs, ys : Scope) -> Type where
  Untouched : Pruned xs xs
  Kept      : Pruned xs ys -> Pruned (n :: xs) (m :: ys)
  Gone      : Var ys -> Pruned xs ys -> Pruned (n :: xs) ys

keep : Pruned xs ys -> Pruned (n :: xs) (n :: ys)
keep Untouched = Untouched
keep pr = Kept pr

-- Whether a variable's own binder went, and the variable it is now.
prunedVar : Pruned xs ys -> Ix -> (Bool, Var ys)
prunedVar Untouched ix = (False, MkVar ix)
prunedVar (Kept pr) (MkIx i) =
  if i <= 0 then (False, Var.first) else map Var.later (prunedVar pr (MkIx (i - 1)))
prunedVar (Gone v pr) (MkIx i) =
  if i <= 0 then (True, v) else prunedVar pr (MkIx (i - 1))

-- A term read in the scope its binders made: what nothing touched is
-- shared, the rest rewritten once. A name that went is on no pattern.
pruned : Pruned xs ys -> Term xs -> Term ys
pruned Untouched tm = tm
pruned pr (Local fc r ix) = localOf fc r (snd (prunedVar pr ix))
pruned _  (Ref fc nt name) = Ref fc nt name
pruned pr (Meta fc name i args) = Meta fc name i (map (pruned pr) args)
pruned pr (Bind fc x b scope) = Bind fc x (map (pruned pr) b) (pruned (Kept pr) scope)
pruned pr (App fc fn arg) = App fc (pruned pr fn) (pruned pr arg)
pruned pr (As fc s as@(Local _ _ ix) pat) =
  if fst (prunedVar pr ix) then pruned pr pat else As fc s (pruned pr as) (pruned pr pat)
pruned pr (As fc s as pat) = As fc s (pruned pr as) (pruned pr pat)
pruned pr (TDelayed fc r ty) = TDelayed fc r (pruned pr ty)
pruned pr (TDelay fc r ty arg) = TDelay fc r (pruned pr ty) (pruned pr arg)
pruned pr (TForce fc r tm) = TForce fc r (pruned pr tm)
pruned _  (PrimVal fc c) = PrimVal fc c
pruned pr (Erased fc why) = Erased fc (map (pruned pr) why)
pruned _  (TType fc u) = TType fc u

-- A left-hand side's binders renamed. A binder a pattern-let names
-- (`findPLetRenames`) takes that name, and the pattern-let then goes, its
-- variable read as the binder's. One walk carries down what the binders made
-- of the scope and reads each part of the term in it once: a case block's
-- clauses bind every local in scope this way.
doPLetRenames : {vars : _} ->
                IntMap (RigCount, Name, Int) ->
                Term vars -> Term vars
doPLetRenames renames tm =
  if IntMap.isEmpty renames then tm else go 0 Untouched tm
  where
    go : {xs : _} -> {0 ys : Scope} -> Int -> Pruned xs ys -> Term xs -> Term ys
    go d pr (Bind fc n b@(PLet _ _ (Local _ _ ix) _) sc) =
      let i = ix.unIx
          dropThis = i < d && case IntMap.lookup (d - 1 - i) renames of
                                Just (_, n', pd) => pd == d && n' == n
                                Nothing => False
      in if dropThis
           then go (d + 1) (Gone (snd (prunedVar pr ix)) pr) sc
           else Bind fc n (map (pruned pr) b) (go (d + 1) (keep pr) sc)
    go d pr (Bind fc n b sc) =
      case IntMap.lookup d renames of
        Just (c, n', _) =>
          Bind fc n' (setMultiplicity (map (pruned pr) b) (c `max` multiplicity b))
               (go (d + 1) (Kept pr) sc)
        Nothing => Bind fc n (map (pruned pr) b) (go (d + 1) (keep pr) sc)
    go _ pr t = pruned pr t

getRigNeeded : ElabMode -> RigCount
getRigNeeded InType = erased -- unrestricted usage in types
getRigNeeded (InLHS r) = if isErased r then erased else linear
getRigNeeded _ = linear

-- Elaborate a term, returning with it and its type whether it, as a
-- pattern, has a dot, and what of it is left to unification (`unified`).
export
elabTermSubMarked : {inner, vars : _} ->
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    {auto dl : Ref DLY DelayedElabs} ->
                    {auto s : Ref Syn SyntaxInfo} ->
                    Int -> ElabMode -> List ElabOpt ->
                    NestedNames vars -> Env Term vars ->
                    Env Term inner -> Thin inner vars ->
                    RawImp -> Maybe (Glued vars) ->
                    Core (Term vars, Glued vars, Bool, Unified)
elabTermSubMarked defining mode opts nest env env' sub tm ty = do
  let incase = elem InCase opts
      inTrans = elem InTrans opts
  -- Record the current hole state; we only check the list of current
  -- holes is completely solved so this needs to be accurate.
  oldhs <- if not incase then saveHoles else pure IntMap.empty
  olddelayed <- get DLY
  put DLY (the DelayedElabs [])
  constart <- getNextMetaCtxt
  e <- newRef EST (initEStateSub defining env' env sub)
  let rigc = getRigNeeded mode
  (chktm0, chkty) <- check {e} rigc (initElabInfo mode) nest env tm ty
  -- Final retry of constraints and delayed elaborations
  -- - Solve any constraints, then retry any delayed elaborations
  -- - Finally, last attempts at solving constraints, but this
  --   is most likely just to be able to display helpful errors
  let solvemode = if onLHS mode then inLHS else inTerm
  delayed <- get DLY
  catch (retryDelayed solvemode (sortBy (\x, y => compare x.reason y.reason) delayed))
        (\err => put DLY olddelayed *> throw err)
  put DLY olddelayed
  solveConstraintsAfter constart solvemode MatchArgs
  -- As long as we're not in the RHS of a case block,
  -- finish off constraint solving. What quantity checks that RHS leaves,
  -- the elaboration the block is in settles: its own start is earlier.
  -- On the LHS the constraint solving is used to handle overloading
  when (not incase || onLHS mode) $ do
    -- resolve any default hints
    solveConstraintsAfter constart solvemode Defaults
    -- perhaps resolving defaults helps...
    -- otherwise, this last go is most likely just to give us more
    -- helpful errors.
    solveConstraintsAfter constart solvemode LastChance
    drainPendingQttAfter constart
  defs <- get Ctxt
  -- A left-hand side was put in that form when its names were bound.
  chktm1 <- case mode of
              InLHS _ => fillHoles defs env chktm0
              InTransform => fillHoles defs env chktm0
              _ => normaliseArgHoles defs env chktm0
  -- Solving a hole may expose a type-level literal.
  chktm2 <- readLiteralAt mode chktm1 (settleLiterals env chktm1)
  -- Linearity and hole checking. On the LHS, all holes need to have been
  -- solved. A case block may leave holes; a guess would match anything.
  chktm <- case mode of
    InLHS _ => do
      if not incase
        then checkUserHolesAfter constart True
        else when (any (>= constart) (IntMap.keys !getGuesses)) $
               throw (CaseCompile (getFC tm) !(getFullName (Resolved defining)) UnknownType)
      pure chktm2
    InTransform => checkUserHolesAfter constart True *> pure chktm2
    -- elsewhere, all unification problems must be solved, though a
    -- case block defers that, since we might learn a bit more later.
    -- Linearity checking looks in case blocks, so no need to check here.
    _ => if incase
           then pure chktm2
           else do checkUserHolesAfter constart inTrans
                   linearCheck (getFC tm) rigc env chktm2
  when (not incase) $ do
    hs <- getHoles
    -- Put the current hole state back to what it was (minus
    -- anything which has been solved in the meantime)
    restoreHoles (IntMap.fromList (filter (\h => isJust (IntMap.lookup (fst h) hs))
                                          (IntMap.toList oldhs)))
  est <- get EST
  traverse_ addToSave (NameMap.keys est.saveHoles)
  -- On the LHS, finish by tidying up the plets (changing things that
  -- were of the form x@_, where the _ is inferred to be a variable,
  -- to just x)
  case mode of
    InLHS _ => do
      let vs = findPLetRenames 0 chktm
          ret = doPLetRenames vs chktm
      pure (ret, gnf env (doPLetRenames vs !(getTerm chkty)), est.unified)
    _ => pure (chktm, chkty, est.unified)

export
elabTermSub : {inner, vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              Int -> ElabMode -> List ElabOpt ->
              NestedNames vars -> Env Term vars ->
              Env Term inner -> Thin inner vars ->
              RawImp -> Maybe (Glued vars) ->
              Core (Term vars, Glued vars)
elabTermSub defining mode opts nest env env' sub tm ty = do
  (tm', ty', _) <- elabTermSubMarked defining mode opts nest env env' sub tm ty
  pure (tm', ty')

export
elabTerm : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           {auto dl : Ref DLY DelayedElabs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           Int -> ElabMode -> List ElabOpt ->
           NestedNames vars -> Env Term vars ->
           RawImp -> Maybe (Glued vars) ->
           Core (Term vars, Glued vars)
elabTerm defining mode opts nest env tm ty =
  elabTermSub defining mode opts nest env env Refl tm ty

export
checkTermSub : {inner, vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               Int -> ElabMode -> List ElabOpt ->
               NestedNames vars -> Env Term vars ->
               Env Term inner -> Thin inner vars ->
               RawImp -> Glued vars ->
               Core (Term vars)
checkTermSub defining mode opts nest env env' sub tm ty =
  case mode of
    -- A case in a type, made while the type's implicits are unbound,
    -- asks by its error for the type to be elaborated again with
    -- them bound: the first elaboration is a trial, taken back where
    -- it asks.
    InType => recover [dl] (elab tm) $ \case
      TryWithImplicits loc _ ns => elab (bindImps loc ns tm)
      err => throw err
    -- Only a type binds implicits (`IBindHere`); a right-hand side
    -- binds none, so nothing in it asks.
    _ => elab tm
  where
    elab : RawImp -> Core (Term vars)
    elab t = fst <$> elabTermSub defining mode opts nest env env' sub t (Just ty)

    withPis : FC -> List (Name, Term vs) -> RawImp -> RawImp
    withPis loc ns t =
      foldr (\n => IPi loc erased Implicit (Just (fst n)) (Implicit loc True)) t ns

    bindImps : FC -> List (Name, Term vs) -> RawImp -> RawImp
    bindImps loc ns (IBindHere fc m t) = IBindHere fc m (withPis loc ns t)
    bindImps loc ns t = withPis loc ns t

export
checkTerm : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            Int -> ElabMode -> List ElabOpt ->
            NestedNames vars -> Env Term vars ->
            RawImp -> Glued vars ->
            Core (Term vars)
checkTerm defining mode opts nest env tm ty =
  checkTermSub defining mode opts nest env env Refl tm ty
