-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab

import Core.Env
import Core.LinearCheck
import Core.Unify

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.Elab.Term
import TTImp.TTImp

import Libraries.Data.IntMap
import Libraries.Data.NameMap

%default covering

findPLetRenames : {vars : _} ->
                  Term vars -> List (Name, (RigCount, Name))
findPLetRenames (Bind fc n (PLet _ c (Local _ _ idx p) ty) sc)
    = case nameAt p of
           x@(MN {}) => (x, (c, n)) :: findPLetRenames sc
           _ => findPLetRenames sc
findPLetRenames (Bind fc n _ sc) = findPLetRenames sc
findPLetRenames tm = []

-- What the binders of a left-hand side met so far made of its scope,
-- innermost first: each binder kept, perhaps under a new name, or gone, its
-- variable now the erased term at the binder's place; past the first
-- binder touched, the scope as it was.
data Pruned : (xs, ys : Scope) -> Type where
  Untouched : Pruned xs xs
  Kept : Pruned xs ys -> Pruned (n :: xs) (m :: ys)
  Gone : FC -> Pruned xs ys -> Pruned (n :: xs) ys

keep : Pruned xs ys -> Pruned (n :: xs) (n :: ys)
keep Untouched = Untouched
keep pr = Kept pr

-- Where a variable went: to the erased term at its binder, or kept.
prunedVar : Pruned xs ys -> {idx : Nat} -> (0 p : IsVar nm idx xs) -> Either FC (Var ys)
prunedVar Untouched p = Right (MkVar p)
prunedVar (Kept pr) First = Right first
prunedVar (Kept pr) (Later p) = map later (prunedVar pr p)
prunedVar (Gone fc pr) First = Left fc
prunedVar (Gone fc pr) (Later p) = prunedVar pr p

-- A term read in the scope its binders made: what nothing touched is
-- shared, the rest rewritten once.
pruned : Pruned xs ys -> Term xs -> Term ys
pruned Untouched tm = tm
pruned pr (Local fc r idx p)
    = case prunedVar pr p of
           Left fc' => Erased fc' Placeholder
           Right v => localOf fc r v
pruned pr (Ref fc nt name) = Ref fc nt name
pruned pr (Meta fc name i args) = Meta fc name i (map (pruned pr) args)
pruned pr (Bind fc x b scope) = Bind fc x (map (pruned pr) b) (pruned (Kept pr) scope)
pruned pr (App fc fn arg) = App fc (pruned pr fn) (pruned pr arg)
pruned pr (As fc s as pat) = As fc s (pruned pr as) (pruned pr pat)
pruned pr (TDelayed fc r ty) = TDelayed fc r (pruned pr ty)
pruned pr (TDelay fc r ty arg) = TDelay fc r (pruned pr ty) (pruned pr arg)
pruned pr (TForce fc r tm) = TForce fc r (pruned pr tm)
pruned pr (PrimVal fc c) = PrimVal fc c
pruned pr (Erased fc Placeholder) = Erased fc Placeholder
pruned pr (Erased fc Impossible) = Erased fc Impossible
pruned pr (Erased fc (Dotted t)) = Erased fc (Dotted (pruned pr t))
pruned pr (TType fc u) = TType fc u

-- A left-hand side's binders renamed, in one walk of its binder chain. A
-- binder a pattern-let names (`findPLetRenames`) takes that name, and the
-- pattern-let then goes, its variable read as an erased term. What the
-- binders met so far made of the scope is carried down (`Pruned`) and each
-- part of the term read in it once, where rewriting the rest of the term at
-- each binder renamed or dropped cost the binders times the term: a case
-- block's clauses bind every local in scope this way.
doPLetRenames : {vars : _} ->
                List (Name, (RigCount, Name)) ->
                Term vars -> Term vars
doPLetRenames ns tm = go Untouched NameMap.empty tm
  where
    -- The renames by the binder each renames, the first written winning.
    renames : NameMap (RigCount, Name)
    renames = NameMap.fromList (reverse ns)

    go : {0 xs, ys : Scope} -> Pruned xs ys -> (dropped : NameMap ()) -> Term xs -> Term ys
    go pr dropped (Bind fc n b@(PLet {}) sc)
        = case NameMap.lookup n dropped of
               Just _ => go (Gone fc pr) dropped sc
               Nothing => Bind fc n (map (pruned pr) b) (go (keep pr) dropped sc)
    go pr dropped (Bind fc n b sc)
        = case NameMap.lookup n renames of
               Just (c, n') =>
                 Bind fc n' (setMultiplicity (map (pruned pr) b) (c `lub` multiplicity b))
                         (go (Kept pr) (NameMap.insert n' () dropped) sc)
               Nothing => Bind fc n (map (pruned pr) b) (go (keep pr) dropped sc)
    go pr dropped tm = pruned pr tm

getRigNeeded : ElabMode -> RigCount
getRigNeeded InType = erased -- unrestricted usage in types
getRigNeeded (InLHS r) = if isErased r then erased
                                     else linear
getRigNeeded _ = linear

-- Make sure the types of holes have the references to solved holes normalised
-- away (since solved holes don't get written to .tti)
normaliseHoleTypes : {auto c : Ref Ctxt Defs} ->
                     {auto u : Ref UST UState} ->
                     Core ()
normaliseHoleTypes
    = do ust <- get UST
         let hs = keys (holes ust)
         defs <- get Ctxt
         traverse_ (normaliseH defs) hs
  where
    updateType : Defs -> Int -> GlobalDef -> Core ()
    updateType defs i def
        = do let ty = def.type
             ty' <- case !(tryNormaliseSizeLimit defs 10 Env.empty ty) of
                         WithinDepth ty' => pure ty'
                         TooDeep => normaliseHoles defs Env.empty ty
             ignore $ addDef (Resolved i) ({ type := ty' } def)
             update UST { openDots $= map (i ::) }

    normaliseH : Defs -> Int -> Core ()
    normaliseH defs i
        = whenJust !(lookupCtxtExact (Resolved i) (gamma defs)) $ \ gdef =>
            case definition gdef of
              Hole {} => updateType defs i gdef
              _ => pure ()

addHoleToSave : {auto c : Ref Ctxt Defs} ->
                Name -> Core ()
addHoleToSave n
    = do defs <- get Ctxt
         Just ty <- lookupTyExact n (gamma defs)
              | Nothing => pure ()
         let ms = keys (getMetas ty)
         addToSave n
         traverse_ addToSave ms

-- Elaborate a term, returning with it and its type whether it, as a
-- pattern, has a dot, and what of it is left to unification (`unified`).
export
elabTermSubMarked : {inner, vars : _} ->
                     {auto c : Ref Ctxt Defs} ->
                     {auto u : Ref UST UState} ->
                     {auto dl : Ref DLY DelayedElabs} ->
                     {auto s : Ref Syn SyntaxInfo} ->
                     {auto o : Ref ROpts REPLOpts} ->
                     Int -> ElabMode -> List ElabOpt ->
                     NestedNames vars -> Env Term vars ->
                     Env Term inner -> Thin inner vars ->
                     RawImp -> Maybe (Glued vars) ->
                     Core (Term vars, Glued vars, Bool, Unified)
elabTermSubMarked {vars} defining mode opts nest env env' sub tm ty
    = do let incase = elem InCase opts
         let inTrans = elem InTrans opts

         -- Record the current hole state; we only check the list of current
         -- holes is completely solved so this needs to be accurate.
         oldhs <- if not incase
                     then saveHoles
                     else pure empty
         olddelayed <- get DLY
         put DLY (the DelayedElabs [])
         constart <- getNextEntry

         defs <- get Ctxt
         e <- newRef EST (initEStateSub defining env' sub)
         let rigc = getRigNeeded mode

         (chktm, chkty) <- check {e} rigc (initElabInfo mode) nest env tm ty
         -- Final retry of constraints and delayed elaborations
         -- - Solve any constraints, then retry any delayed elaborations
         -- - Finally, last attempts at solving constraints, but this
         --   is most likely just to be able to display helpful errors
         let solvemode = case mode of
                              InLHS _ => inLHS
                              _ => inTerm
         solveConstraints solvemode Normal
         logTerm "elab" 5 "Looking for delayed in " chktm
         delayed <- get DLY
         catch (retryDelayed solvemode
                             (sortBy (\x, y => compare (fst x) (fst y))
                                       delayed))
                 (\err =>
                    do put DLY olddelayed
                       throw err)
         put DLY olddelayed
         solveConstraintsAfter constart solvemode MatchArgs

         -- As long as we're not in the RHS of a case block,
         -- finish off constraint solving
         -- On the LHS the constraint solving is used to handle overloading
         when (not incase || isJust (isLHS mode)) $
           -- resolve any default hints
           do log "elab" 5 "Resolving default hints"
              solveConstraintsAfter constart solvemode Defaults
              -- perhaps resolving defaults helps...
              -- otherwise, this last go is most likely just to give us more
              -- helpful errors.
              solveConstraintsAfter constart solvemode LastChance

         dumpConstraints "elab" 4 False
         defs <- get Ctxt
         -- A left-hand side was put in that form when its names were bound.
         chktm <- case mode of
              InLHS _ => fillHoles defs env chktm
              InTransform => fillHoles defs env chktm
              _ => normaliseArgHoles defs env chktm
         -- Solving a hole may expose a type-level literal.
         chktm <- readLiteralAt mode chktm $
              settleLiterals !getPrimitiveNames env chktm

         -- Linearity and hole checking. On the LHS, all holes need to have been
         -- solved. A case block may leave holes; a guess would match anything.
         chktm <- case mode of
              InLHS _ => do if not incase then checkUserHolesAfter constart True
                               else when (any (>= constart) (keys !getGuesses)) $ throw
                                 (CaseCompile (getFC tm) !(getFullName (Resolved defining)) UnknownType)
                            pure chktm
              InTransform => do checkUserHolesAfter constart True; pure chktm
              -- elsewhere, all unification problems must be solved, though a
              -- case block defers that, since we might learn a bit more later.
              _ => if (not incase)
                      then do checkUserHolesAfter constart inTrans
                              linearCheck (getFC tm) rigc env chktm
                          -- Linearity checking looks in case blocks, so no
                          -- need to check here.
                      else pure chktm
         -- The holes are finished where their state is put back, by the
         -- elaboration that saved it. A case block's is nested in that
         -- one, which still holds every hole the block leaves, so the
         -- block leaves them to it: each block finishing every hole outside
         -- it would read a nest's holes once for each block they are in.
         when (not incase) $
           do normaliseHoleTypes
              -- Put the current hole state back to what it was (minus
              -- anything which has been solved in the meantime)
              hs <- getHoles
              restoreHoles (addHoles empty hs (toList oldhs))

         -- Make a note to save all the user holes and the things they
         -- reference
         est <- get EST
         traverse_ addHoleToSave (keys (saveHoles est))

         -- On the LHS, finish by tidying up the plets (changing things that
         -- were of the form x@_, where the _ is inferred to be a variable,
         -- to just x)
         case mode of
              InLHS _ =>
                 do let vs = findPLetRenames chktm
                    let ret = doPLetRenames vs chktm
                    pure (ret, gnf env (doPLetRenames vs !(getTerm chkty)),
                          unified est)
              _ => do dumpConstraints "elab" 2 False
                      pure (chktm, chkty, unified est)
  where
    addHoles : (acc : IntMap (FC, Name)) ->
               (allHoles : IntMap (FC, Name)) ->
               List (Int, (FC, Name)) ->
               IntMap (FC, Name)
    addHoles acc allhs [] = acc
    addHoles acc allhs ((n, x) :: hs)
        = case lookup n allhs of
               Nothing => addHoles acc allhs hs
               Just _ => addHoles (insert n x acc) allhs hs

export
elabTermSub : {inner, vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              Int -> ElabMode -> List ElabOpt ->
              NestedNames vars -> Env Term vars ->
              Env Term inner -> Thin inner vars ->
              RawImp -> Maybe (Glued vars) ->
              Core (Term vars, Glued vars)
elabTermSub defining mode opts nest env env' sub tm ty
    = do (tm', ty', _) <- elabTermSubMarked defining mode opts nest env env' sub tm ty
         pure (tm', ty')

export
elabTerm : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           {auto dl : Ref DLY DelayedElabs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           Int -> ElabMode -> List ElabOpt ->
           NestedNames vars -> Env Term vars ->
           RawImp -> Maybe (Glued vars) ->
           Core (Term vars, Glued vars)
elabTerm defining mode opts nest env tm ty
    = elabTermSub defining mode opts nest env env Refl tm ty

export
checkTermSub : {inner, vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               Int -> ElabMode -> List ElabOpt ->
               NestedNames vars -> Env Term vars ->
               Env Term inner -> Thin inner vars ->
               RawImp -> Glued vars ->
               Core (Term vars)
checkTermSub defining mode opts nest env env' sub tm ty
    = case mode of
           -- A case in a type, made while the type's implicits are unbound,
           -- asks by its error for the type to be elaborated again with
           -- them bound: the first elaboration is a trial, taken back where
           -- it asks.
           InType =>
             case !(speculate [dl] (elab tm)) of
                  Gave res end =>
                    do adopt [dl] end
                       pure res
                  Threw (TryWithImplicits loc benv ns) =>
                    elab !(bindImps loc benv ns tm)
                  Threw err => throw err
           -- Only a type binds implicits (`IBindHere`); a right-hand side
           -- binds none, so nothing in it asks.
           _ => elab tm
  where
    elab : RawImp -> Core (Term vars)
    elab t = fst <$> elabTermSub defining mode opts nest env env' sub t (Just ty)

    bindImps' : FC -> Env Term vs -> List (Name, Term vs) -> RawImp ->
                Core RawImp
    bindImps' loc env [] ty = pure ty
    bindImps' loc env ((n, ty) :: ntys) sc
        = pure $ IPi loc erased Implicit (Just n)
                     (Implicit loc True) !(bindImps' loc env ntys sc)

    bindImps : FC -> Env Term vs -> List (Name, Term vs) -> RawImp ->
               Core RawImp
    bindImps loc env ns (IBindHere fc m ty)
        = pure $ IBindHere fc m !(bindImps' loc env ns ty)
    bindImps loc env ns ty = bindImps' loc env ns ty

export
checkTerm : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            Int -> ElabMode -> List ElabOpt ->
            NestedNames vars -> Env Term vars ->
            RawImp -> Glued vars ->
            Core (Term vars)
checkTerm defining mode opts nest env tm ty
    = checkTermSub defining mode opts nest env env Refl tm ty
