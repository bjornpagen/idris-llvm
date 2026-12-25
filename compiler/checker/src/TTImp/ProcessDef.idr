-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.ProcessDef

import Core.Case.CaseBuilder
import Core.Case.CaseTree
import Core.Coverage
import Core.Env
import Core.LinearCheck
import Core.Termination
import Core.Termination.CallGraph
import Core.Value
import Core.UnifyState

import Idris.Error
import Idris.REPL.Opts
import Idris.Syntax
import Idris.Pretty.Annotations

import TTImp.BindImplicits
import TTImp.Elab
import TTImp.Elab.Binders
import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.Elab.Utils
import TTImp.Impossible
import TTImp.TTImp
import TTImp.TTImp.Functor
import TTImp.ProcessType
import TTImp.Unelab
import TTImp.WithClause

import Data.Either
import Data.List
import Data.String
import Data.Maybe
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.WithDefault
import Libraries.Text.PrettyPrint.Prettyprinter
import Libraries.Data.List.SizeOf

%default covering

impossibleErrOK : {auto c : Ref Ctxt Defs} ->
                  Defs -> Error -> Core Bool
impossibleErrOK defs (CantConvert fc gam env l r)
    = do let defs = { gamma := gam } defs
         mismatchNF StopAtDelays defs !(nf defs env l) !(nf defs env r)
impossibleErrOK defs (CantSolveEq fc gam env l r)
    = do let defs = { gamma := gam } defs
         mismatchNF StopAtDelays defs !(nf defs env l) !(nf defs env r)
impossibleErrOK defs (CyclicMeta {}) = pure True
impossibleErrOK defs (AllFailed errs@(_ :: _))
    = allM (impossibleErrOK defs) (map snd errs)
impossibleErrOK defs (WhenUnifying _ _ _ _ _ err)
    = impossibleErrOK defs err
impossibleErrOK defs ImpossibleCase = pure True
impossibleErrOK defs _ = pure False

-- Given a type checked LHS and its type, return the environment in which we
-- should check the RHS, the LHS and its type in that environment,
-- and a function which turns a checked RHS into a
-- pattern clause
-- The 'Thin' proof contains a proof that refers to the *inner* environment,
-- so all the outer things are marked as 'Drop'
extendEnv : {vars : _} ->
            Env Term vars -> Thin inner vars ->
            NestedNames vars ->
            Term vars -> Term vars ->
            Core (vars' **
                    (Thin inner vars',
                     Env Term vars', NestedNames vars',
                     Term vars', Term vars'))
-- A variable is its position in the scope, and its name only a label: the
-- type's scope is read in the pattern's, its variables labelled with the
-- pattern's names, whatever labels the type's binders gave them. The labels
-- met are carried down the binder chain as one proof (`CompatibleVars`,
-- erased) and the type relabelled once, at the chain's end, where
-- relabelling the rest of the type at each binder cost the binders times
-- the type.
extendEnv env p nest tm ty = go env p nest tm Pre ty
  where
    go : {vars : _} ->
         Env Term vars -> Thin inner vars -> NestedNames vars -> Term vars ->
         {0 tyvars : Scope} -> (0 _ : CompatibleVars tyvars vars) -> Term tyvars ->
         Core (vars' **
                 (Thin inner vars',
                  Env Term vars', NestedNames vars',
                  Term vars', Term vars'))
    go env p nest (Bind _ n b@(PVar {}) sc) prf (Bind _ _ (PVTy {}) tysc)
        = go (!(traverse undotted b) :: env) (Drop p) (weaken (dropName n nest)) sc (Ext prf) tysc
    -- PLet on the left becomes Let on the right, to give it computational force
    go env p nest (Bind _ n (PLet fc c tmval tmty) sc) prf (Bind _ _ (PLet {}) tysc)
        = go (Let fc c !(undotted tmval) !(undotted tmty) :: env) (Drop p) (weaken (dropName n nest)) sc (Ext prf) tysc
    go env p nest tm prf ty = pure (_ ** (p, env, nest, tm, !(undotted (compatTerm prf ty))))

-- Find names which are applied to a function in a Rig1/Rig0 position,
-- so that we know how they should be bound on the right hand side of the
-- pattern.
-- 'bound' counts the number of variables locally bound; these are the
-- only ones we're checking linearity of (we may be shadowing names if this
-- is a local definition, so we need to leave the earlier ones alone)
findLinear : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             Bool -> Nat -> RigCount -> Term vars ->
             Core (List (Name, RigCount))
findLinear top bound rig (Bind fc n b sc)
    = findLinear top (S bound) rig sc
findLinear top bound rig (As fc _ _ p)
    = findLinear top bound rig p
findLinear top bound rig tm
    = case getFnArgs tm of
           (Ref _ _ n, []) => pure []
           (Ref _ nt n, args)
              => do defs <- get Ctxt
                    Just nty <- lookupTyExact n (gamma defs)
                         | Nothing => pure []
                    findLinArg (accessible nt rig) !(nf defs Env.empty nty) args
           _ => pure []
    where
      accessible : NameType -> RigCount -> RigCount
      accessible Func r = if top then r else erased
      accessible _ r = r

      findLinArg : {vars : _} ->
                   RigCount -> ClosedNF -> List (Term vars) ->
                   Core (List (Name, RigCount))
      findLinArg rig ty@(NBind _ _ (Pi _ c _ _) _) (As fc u a p :: as)
          = if isLinear c
               then case u of
                         UseLeft => findLinArg rig ty (p :: as)
                         UseRight => findLinArg rig ty (a :: as)
               else pure $ !(findLinArg rig ty [a]) ++ !(findLinArg rig ty (p :: as))
      findLinArg rig (NBind _ x (Pi _ c _ _) sc) (Local {name=a} fc _ idx prf :: as)
          = do defs <- get Ctxt
               let a = nameAt prf
               if idx < bound
                 then do sc' <- applyScope defs sc (toClosure defaultOpts Env.empty (Ref fc Bound x))
                         pure $ (a, rigMult c rig) ::
                                    !(findLinArg rig sc' as)
                 else do sc' <- applyScope defs sc (toClosure defaultOpts Env.empty (Ref fc Bound x))
                         findLinArg rig sc' as
      findLinArg rig (NBind fc x (Pi _ c _ _) sc) (a :: as)
          = do defs <- get Ctxt
               pure $ !(findLinear False bound (c |*| rig) a) ++
                      !(findLinArg rig !(applyScope defs sc (toClosure defaultOpts Env.empty (Ref fc Bound x))) as)
      findLinArg rig ty (a :: as)
          = pure $ !(findLinear False bound rig a) ++ !(findLinArg rig ty as)
      findLinArg _ _ [] = pure []

setLinear : List (Name, RigCount) -> Term vars -> Term vars
setLinear vs tm@(Bind fc x b sc)
    = if isPatternBinder b
         then let b' = maybe b (setMultiplicity b) (lookup x vs)
               in Bind fc x b' (setLinear vs sc)
         else tm
  where
    isPatternBinder : Binder a -> Bool
    isPatternBinder (PVar {}) = True
    isPatternBinder (PVTy {}) = True
    isPatternBinder (PLet {}) = True
    isPatternBinder _ = False
setLinear vs tm = tm

-- Combining multiplicities on LHS:
-- Rig1 + Rig1/W not valid, since it means we have repeated use of name
-- Rig0 + RigW = RigW
-- Rig0 + Rig1 = Rig1
combineLinear : FC -> List (Name, RigCount) ->
                Core (List (Name, RigCount))
combineLinear loc [] = pure []
combineLinear loc ((n, count) :: cs)
    = case lookupAll n cs of
           [] => pure $ (n, count) :: !(combineLinear loc cs)
           counts => do count' <- combineAll count counts
                        pure $ (n, count') ::
                               !(combineLinear loc (filter notN cs))
  where
    notN : (Name, RigCount) -> Bool
    notN (n', _) = n /= n'

    lookupAll : Name -> List (Name, RigCount) -> List RigCount
    lookupAll n [] = []
    lookupAll n ((n', c) :: cs)
       = if n == n' then c :: lookupAll n cs else lookupAll n cs

    -- Those combine rules are obtuse enough that they are worth investigating
    combine : RigCount -> RigCount -> Core RigCount
    combine l r = if l |+| r == top && not (isErased $ l `glb` r) && (l `glb` r) /= top
                     then throw (LinearUsed loc 2 n)
                     -- if everything is fine, return the linearity that has the
                     -- highest bound
                     else pure (l `lub` r)

    combineAll : RigCount -> List RigCount -> Core RigCount
    combineAll c [] = pure c
    combineAll c (c' :: cs)
        = do newc <- combine c c'
             combineAll newc cs

export -- also used by Transforms
checkLHS : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           {auto dl : Ref DLY DelayedElabs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           Bool -> -- in transform
           (mult : RigCount) ->
           Int -> List ElabOpt -> NestedNames vars -> Env Term vars ->
           FC -> RawImp ->
           Core (RawImp, -- checked LHS with implicits added
                 (vars' ** (Thin vars vars',
                           Env Term vars', NestedNames vars',
                           Term vars', Term vars',
                           -- whether it has a dot, and what of it the
                           -- clause leaves to unification
                           (Bool, Unified))))
checkLHS {vars} trans mult n opts nest env fc lhs_in
    = do defs <- get Ctxt
         logRaw "declare.def.lhs" 30 "Raw LHS: " lhs_in
         lhs_raw <- if trans
                       then pure lhs_in
                       else lhsInCurrentNS nest lhs_in
         logRaw "declare.def.lhs" 30 "Raw LHS in current NS: " lhs_raw

         autoimp <- isUnboundImplicits
         setUnboundImplicits True
         (_, lhs_bound) <- bindNames False lhs_raw
         setUnboundImplicits autoimp
         logRaw "declare.def.lhs" 30 "Raw LHS with implicits bound" lhs_bound

         lhs <- if trans
                   then pure lhs_bound
                   else implicitsAs n defs vars lhs_bound

         logC "declare.def.lhs" 5 $ do pure $ "Checking LHS of " ++ show !(getFullName (Resolved n))
-- todo: add Pretty RawImp instance
--         logC "declare.def.lhs" 5 $ do pure $ show $ indent {ann = ()} 2 $ pretty lhs
         log "declare.def.lhs" 10 $ show lhs
         logEnv "declare.def.lhs" 5 "In env" env
         let lhsMode = if trans
                          then InTransform
                          else InLHS mult
         outer <- openDots <$> get UST
         update UST { openDots := Nothing }
         (lhstm, lhstyg, unified) <-
             wrapErrorC opts (InLHS fc !(getFullName (Resolved n))) $
                     elabTermSubMarked n lhsMode opts nest env env Refl
                                (IBindHere fc PATTERN lhs) Nothing
         logTerm "declare.def.lhs" 5 "Checked LHS term" lhstm
         lhsty <- fillHoles !(get Ctxt) env !(getTerm lhstyg)
         closeDots outer
         linvars_in <- findLinear True 0 linear lhstm
         log "declare.def.lhs" 5 $ "Linearity of names in " ++ show n ++ ": " ++
                 show linvars_in

         linvars <- combineLinear fc linvars_in
         let lhstm_lin = setLinear linvars lhstm

         logTerm "declare.def.lhs" 3 "LHS term" lhstm_lin
         logTerm "declare.def.lhs" 5 "LHS type" lhsty

         (vars' ** (sub', env', nest', lhstm', lhsty')) <-
             extendEnv env Refl nest lhstm_lin lhsty
         pure (lhs, (vars' ** (sub', env', nest', lhstm', lhsty', unified)))

-- Return whether any of the pattern variables are in an empty type, where
-- empty means that no constructor of the family can build a value of it:
--  * No constructors
--  * Every constructor of the family has a return type which conflicts with
--    the given constructor's type, or an argument of a type which is empty
--    in the same way, as it is or under what the other arguments' types
--    hold of it (Core.Coverage.isEmpty)
hasEmptyPat : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              Defs -> Env Term vars -> Term vars -> Core Bool
hasEmptyPat defs env (Bind fc x b sc)
   = pure $ !(isEmpty defs env !(nf defs env (binderType b)))
            || !(hasEmptyPat defs (b :: env) sc)
hasEmptyPat defs env _ = pure False

-- What becomes of a left-hand side checked by itself: no value fits it; it
-- is this pattern, the implicits and all that its constructors' types say
-- filled in; or an error that is no mismatch leaves that open.
data Alone = Refuted | Stands ClosedTerm | Undecided

checkAlone : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> {auto dl : Ref DLY DelayedElabs} ->
             {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} ->
             Int -> RigCount -> ClosedTerm -> Core Alone
checkAlone n mult tm
    = do itm <- unelabNoPatvars Env.empty tm
         let itm = map rawName itm
         -- Whether the clause is impossible is a question: what checking
         -- it did is taken back, whatever the answer.
         tried <- speculate [dl]
           (do ctxt <- get Ctxt
               log "declare.def.impossible" 3 $ "Checking for impossibility: " ++ show itm
               autoimp <- isUnboundImplicits
               setUnboundImplicits True
               (_, lhstm) <- bindNames False itm
               setUnboundImplicits autoimp
               (lhstm, _) <- elabTerm n (InLHS mult) [] (MkNested []) Env.empty
                                (IBindHere (getLoc tm) COVERAGE lhstm) Nothing
               defs <- get Ctxt
               if !(hasEmptyPat defs Env.empty lhstm)
                  then do log "declare.def.impossible" 5 "Some empty pat"
                          pure Refuted
                  else do log "declare.def.impossible" 5 "No empty pat"
                          let empty = clearDefs ctxt
                          Stands <$> closeEnv empty !(nf empty Env.empty lhstm))
         case outcomeOf tried of
              Right answer => pure answer
              Left err =>
                do defs <- get Ctxt
                   if !(impossibleErrOK defs err)
                      then do logC "declare.def.impossible" 5 $
                                do text <- errorText err
                                   pure "impossible because \{text}"
                              pure Refuted
                      else pure Undecided
  where
    closeEnv : Defs -> ClosedNF -> Core ClosedTerm
    closeEnv defs (NBind bfc x (PVar {}) sc)
        = closeEnv defs !(applyScope defs sc (toClosure defaultOpts Env.empty (Ref bfc Bound x)))
    closeEnv defs nf = quote defs Env.empty nf

lhsOf : FC -> Int -> List Pat -> ClosedTerm
lhsOf fc n ps = apply fc (Ref fc Func (Resolved n)) (map (mkTerm []) ps)

-- A clause may say no more than the places its match tests say: its
-- right-hand side is taken wherever they fit. What they say is found by
-- checking them by themselves (`alone`), anything standing at the others, and
-- what is found has to be the clause's patterns (`said`) at some values of its
-- variables. A constructor beyond that stands only where each other one of
-- its family is refuted: then it is one of the things the tests say. What
-- the clause solved outside itself stays solved for these questions, and
-- nothing they solve is kept. Tests that are typed only by what stands at an
-- erased place refute nothing: a value of another type can pass them.
saysNoMore : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> {auto dl : Ref DLY DelayedElabs} ->
             {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} ->
             FC -> Int -> RigCount -> (said, alone : List Pat) -> Core ()
saysNoMore fc n mult said alone
    = do answer <- checkAlone n mult (lhsOf fc n alone)
         let Just found = standing answer
              | Nothing => pure ()
         places@((p, _) :: _) <- saysBeyond (Resolved n) said found
              | [] => pure ()
         Just more <- forced (typed answer) found places
              | Nothing => refuse (reason p) (mkTerm [] p)
         saysNoMore fc n mult said more
  where
    refuse : DotReason -> ClosedTerm -> Core ()
    refuse why tm = throw (BadDotPattern (getLoc tm) Env.empty why tm tm)

    -- Where the tests cannot be checked by themselves, since what types them
    -- stands at an erased place, they say what they are and nothing else.
    standing : Alone -> Maybe ClosedTerm
    standing Refuted = Nothing
    standing (Stands found) = Just found
    standing Undecided = Just (lhsOf fc n (snd (varied 0 alone)))

    typed : Alone -> Bool
    typed (Stands _) = True
    typed _ = False

    reason : Pat -> DotReason
    reason (PLoc {}) = NonLinearVar
    reason (PUnmatchable {}) = NotConstructor
    reason (PCon _ _ _ a ps) = if a == length ps then ErasedArg else UnderAppliedCon
    reason (PTyCon _ _ a ps) = if a == length ps then ErasedArg else UnderAppliedCon
    reason _ = ErasedArg

    refuted : Alone -> Core Bool
    refuted Refuted = pure True
    refuted _ = pure False

    -- The constructors found, with one more where `v` stands.
    put : Name -> ClosedTerm -> Pat -> Core (List Pat)
    put v found p
        = snd <$> tested (CompileTime erased Evaluating) (Resolved n) noneUnified
                    !(patsOf (Resolved n) (substNames (insert v (mkTerm [] p) empty) found))

    -- What is found, with one constructor beyond it that has to stand where
    -- it does. Filling one place may force another: `Refl`, its sides. So the
    -- only one of its family goes first.
    forced : (typed : Bool) -> ClosedTerm -> List (Pat, Maybe Name) -> Core (Maybe (List Pat))
    forced typed found places
        = do (sole, several) <- partition (null . snd . snd) . catMaybes <$> traverse shaped places
             Just (v, this, _) <- first (if typed then sole ++ several else sole)
                  | Nothing => pure Nothing
             Just <$> put v found this
      where
        shaped : (Pat, Maybe Name) -> Core (Maybe (Name, Pat, List Pat))
        shaped (p, at) = maybe (pure Nothing) (\v => map (v,) <$> forms p) at

        first : List (Name, Pat, List Pat) -> Core (Maybe (Name, Pat, List Pat))
        first [] = pure Nothing
        first (at@(v, _, others) :: ps)
            = do True <- allM (\other => do refuted !(checkAlone n mult (lhsOf fc n !(put v found other)))) others
                      | False => first ps
                 pure (Just at)

-- A clause's left-hand side, which says no more than its match tests.
checkClauseLHS : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> {auto dl : Ref DLY DelayedElabs} ->
                 {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} ->
                 (mult : RigCount) ->
                 Int -> List ElabOpt -> NestedNames vars -> Env Term vars ->
                 FC -> RawImp ->
                 Core (RawImp,
                       (vars' ** (Thin vars vars',
                                 Env Term vars', NestedNames vars',
                                 Term vars', Term vars', Unified)))
checkClauseLHS mult n opts nest env fc lhs_in
    = do before <- getNextEntry
         holes <- getHoles
         guesses <- getGuesses
         (lhs, (vars' ** (sub, env', nest', lhstm, lhsty, dotted, unified))) <-
             checkLHS False mult n opts nest env fc lhs_in
         wrapErrorC opts (InLHS fc !(getFullName (Resolved n))) $
           do said <- patsOf (Resolved n) (close fc (known Kcov) env' lhstm)
              (wrote, alone) <- tested (CompileTime mult Evaluating) (Resolved n) unified said
              when (dotted || wrote) $ saysNoMore fc n mult said alone
              traverse_ (namesNoPattern before) (keys holes ++ keys guesses)
         pure (lhs, (vars' ** (sub, env', nest', lhstm, lhsty, unified)))
  where
    isPattern : (before : Int) -> Int -> Core Bool
    isPattern before i
        = do let True = i >= before
                  | False => pure False
             Just ImpBind <- lookupDefExact (Resolved i) (gamma !(get Ctxt))
                  | _ => pure False
             pure True

    -- An unknown of the term around the clause has one value whatever the
    -- clause is matched with, so the clause's own variables are not in it.
    namesNoPattern : (before : Int) -> Int -> Core ()
    namesNoPattern before i
        = do defs <- get Ctxt
             Just (PMDef _ [] body) <- lookupDefExact (Resolved i) (gamma defs)
                  | _ => pure ()
             STerm _ soln <- treeOf body
                  | _ => pure ()
             soln <- normaliseHoles defs Env.empty soln
             when !(Core.Core.anyM (isPattern before) (foldMetas (\_, j, js => j :: js) [] soln)) $
                throw (BadDotPattern fc Env.empty NotConstructor soln soln)

-- For checking with blocks as nested names
applyEnv : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           Env Term vars -> Name ->
           Core (Name, (Maybe Name, List (Var vars), FC -> NameType -> Term vars))
applyEnv env withname
    = do n' <- resolveName withname
         pure (withname, (Just withname, reverse (allVarsNoLet env),
                  \fc, nt => applyTo fc
                         (Ref fc nt (Resolved n')) env))

-- Check a pattern clause, returning the component of the 'Case' expression it
-- represents, or Nothing if it's an impossible clause
checkClause : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              (mult : RigCount) -> (vis : Visibility) ->
              (totreq : TotalReq) ->
              Int -> List ElabOpt -> NestedNames vars -> Env Term vars ->
              ImpClause -> Core (Either RawImp Clause)
checkClause mult vis totreq n opts nest env (ImpossibleClause fc lhs)
    = do lhs_raw <- lhsInCurrentNS nest lhs
         recover [dl]
           (do outer <- openDots <$> get UST
               autoimp <- isUnboundImplicits
               setUnboundImplicits True
               (_, lhs) <- bindNames False lhs_raw
               setUnboundImplicits autoimp

               log "declare.def.clause.impossible" 5 $ "Checking " ++ show lhs
               logEnv "declare.def.clause.impossible" 5 "In env" env
               (lhstm, lhstyg) <-
                           elabTerm n (InLHS mult) opts nest env
                                      (IBindHere fc COVERAGE lhs) Nothing
               defs <- get Ctxt
               closeDots outer
               if !(hasEmptyPat defs env lhstm)
                  then pure (Left lhs_raw)
                  else throw (ValidCase fc env (Left lhstm)))
           (\err =>
              case err of
                   ValidCase {} => throw err
                   _ => do defs <- get Ctxt
                           if !(impossibleErrOK defs err)
                              then pure (Left lhs_raw)
                              else throw (ValidCase fc env (Right err)))
checkClause {vars} mult vis totreq n opts nest env (PatClause fc lhs_in rhs)
    = do (_, (vars'  ** (sub', env', nest', lhstm', lhsty', unified))) <-
             checkClauseLHS mult n opts nest env fc lhs_in
         let rhsMode = if isErased mult then InType else InExpr
         log "declare.def.clause" 5 $ "Checking RHS " ++ show rhs
         logEnv "declare.def.clause" 5 "In env" env'

         rhstm <- logTime 3 ("Check RHS " ++ show fc) $
                    wrapErrorC opts (InRHS fc !(getFullName (Resolved n))) $
                       checkTermSub n rhsMode opts nest' env' env sub' rhs (gnf env' lhsty')

         logTerm "declare.def.clause" 3 "RHS term" rhstm
         pure (Right (MkClause env' lhstm' rhstm unified))
checkClause {vars} mult vis totreq n opts nest env
    (WithClause ifc lhs_in rig wval_raw mprf flags cs)
    = do (lhs, (vars'  ** (sub', env', nest', lhspat, reqty, unified))) <-
             checkClauseLHS mult n opts nest env ifc lhs_in
         let wmode
               = if isErased mult || isErased rig then InType else InExpr

         (wval, gwvalTy) <- wrapErrorC opts (InRHS ifc !(getFullName (Resolved n))) $
                elabTermSub n wmode opts nest' env' env sub' wval_raw Nothing

         logTerm "declare.def.clause.with" 5 "With value (at quantity \{show rig})" wval
         logTerm "declare.def.clause.with" 3 "Required type" reqty
         wvalTy <- getTerm gwvalTy
         defs <- get Ctxt
         wval <- normaliseHoles defs env' wval
         wvalTy <- normaliseHoles defs env' wvalTy
         let wvalOrig = wval
         let wvalTyOrig = wvalTy

         -- The with function is over the part of the environment the value,
         -- its type and the outer environment mention, closed under the
         -- binders of what they mention (`closed`). The value and its type
         -- are each covered and thinned into that part, and its binders
         -- built over it as it is made, so nothing is strengthened into it.
         let (_ ** (valIn, wvalOver)) = cover AValue wval
         let (_ ** (tyIn, wvalTyOver)) = cover AType wvalTy
         let (_ ** (bothIn, valInBoth, tyInBoth)) = keepBoth valIn tyIn
         let (_ ** (needIn, bothInNeed, _)) = keepBoth bothIn sub'
         let (wevars ** (withSub, needInWith, wvalEnv)) = closed env' needIn
         let inWith = chain bothInNeed needInWith
         let wval = thin wvalOver (chain valInBoth inWith)
         let wvalTy = thin wvalTyOver (chain tyInBoth inWith)
         logTerm "declare.def.clause.with" 5 "With value type" wvalTy
         log "declare.def.clause.with" 5 $ "Using vars " ++ show wevars

         -- Abstracting over 'wval' in the scope of bNotReq in order
         -- to get the 'magic with' behaviour
         (wargs ** (scenv, var, binder)) <- bindWithArgs rig wvalTy ((,wval) <$> mprf) wvalEnv

         let bnr = bindNotReq vfc 0 env' withSub [] reqty
         let notreqns = fst bnr
         let notreqty = snd bnr

         let rdefs = if Syntactic `elem` flags
                        then clearDefs defs
                        else defs
         wtyScope <- replace rdefs scenv !(nf rdefs scenv (weakenNs (mkSizeOf wargs) wval))
                            var
                            !(nf rdefs scenv
                                 (weakenNs (mkSizeOf wargs) notreqty))
         let bNotReq = binder wtyScope

         -- The environment has some implicit and some explcit args, potentially,
         -- which is inconvenient since we have to know which is which when
         -- elaborating the application of the rhs function. So it's easier
         -- if we just make them all explicit - this type isn't visible to
         -- users anyway!
         let env' = mkExplicit env'

         let (reqns, wtype) = bindReq vfc (mkExplicit wvalEnv) withSub [] bNotReq

         -- list of argument names - 'Just' means we need to match the name
         -- in the with clauses to find out what the pattern should be.
         -- 'Nothing' means it's the with pattern (so wargn)
         let wargNames
                 = map Just reqns ++
                   Nothing :: map Just notreqns

         logTerm "declare.def.clause.with" 3 "With function type" wtype
         log "declare.def.clause.with" 5 $ "Argument names " ++ show wargNames

         owner <- blockOwner n
         wname <- genWithName !(toFullNames owner)
         widx <- addDef wname ({flags $= (SetTotal totreq ::), belongsTo := BlockOf owner}
                                    (newDef vfc wname (if isErased mult then erased else top)
                                      vars wtype (specified vis) None))

         -- Pass outer environment and pattern variables by scope position
         -- rather than name lookup so a shadowed pattern name never captures
         -- an enclosing variable in the helper call.
         let (envArgs, reqArgs, notreqArgs) = withCallArgs vfc env' withSub
         reflArg <- case mprf of
           Nothing => pure []
           Just _ => do
             let reflName = NS builtinNS (knownUN KRefl)
             Just (DCon tag arity _) <- lookupDefExact reflName (gamma defs)
               | _ => throw (GenericMsg vfc "The proof a `with` clause names is of Builtin.Refl, which is not a constructor here")
             pure [apply vfc (Ref vfc (DataCon tag arity) !(toResolvedNames reflName)) [wvalTyOrig, wvalOrig]]

         let rhsRaw = apply vfc (Ref vfc Func (Resolved widx))
                        (envArgs ++ reqArgs ++ (wvalOrig :: reflArg) ++ notreqArgs)

         logTerm "declare.def.clause.with" 3 "Applying to with argument" rhsRaw
         rhs <- if InCase `elem` opts
                  then pure rhsRaw
                  else wrapErrorC opts (InRHS ifc !(getFullName (Resolved n))) $
                         linearCheck vfc (if isErased mult then erased else linear) env' rhsRaw

         -- Generate new clauses by rewriting the matched arguments
         cs' <- traverse (mkClauseWith 1 wname wargNames lhs) cs
         log "declare.def.clause.with" 3 $ "With clauses: " ++ show cs'

         -- Elaborate the new definition here
         nestname <- applyEnv env wname
         let nest'' = { names $= (nestname ::) } nest

         let wdef = IDef ifc wname cs'
         processDecl [] nest'' env wdef

         pure (Right (MkClause env' lhspat rhs unified))
  where
    vfc : FC
    vfc = virtualiseFC ifc

    bindWithArgs :
       (rig : RigCount) -> (wvalTy : Term xs) -> Maybe ((RigCount, Name), Term xs) ->
       (wvalEnv : Env Term xs) ->
       Core (ext : Scope
         ** ( Env Term (ext ++ xs)
            , Term (ext ++ xs)
            , (Term (ext ++ xs) -> Term xs)
            ))
    bindWithArgs {xs} rig wvalTy Nothing wvalEnv =
      let wargn : Name
          wargn = MN (known Kwarg) 0
          wargs : Scope
          wargs = [wargn]

          scenv : Env Term (wargs ++ xs)
                := Pi vfc top Explicit wvalTy :: wvalEnv

          var : Term (wargs ++ xs)
              := Local vfc (Just False) Z First

          binder : Term (wargs ++ xs) -> Term xs
                 := Bind vfc wargn (Pi vfc rig Explicit wvalTy)

      in pure (wargs ** (scenv, var, binder))

    bindWithArgs {xs} rig wvalTy (Just ((rigPrf, name), wval)) wvalEnv = do
      defs <- get Ctxt

      -- The proof a `with` clause names is of `Builtin.Equal`, which the
      -- prelude defines: a program that has no such type is refused.
      let eqName = NS builtinNS (knownUN KEqual)
      Just (TCon ar _ _ _ _ _ _) <- lookupDefExact eqName (gamma defs)
        | _ => throw (GenericMsg vfc "The proof a `with` clause names is of Builtin.Equal, which is not a type here")
      let eqTyCon = Ref vfc (TyCon ar) !(toResolvedNames eqName)

      let wargn : Name
          wargn = MN (known Kwarg) 0
          wargs : Scope
          wargs = [name, wargn]

          wvalTy' := weaken wvalTy
          eqTy : Term (MN (known Kwarg) 0 :: xs)
               := apply vfc eqTyCon
                           [ wvalTy'
                           , wvalTy'
                           , weaken wval
                           , Local vfc (Just False) Z First
                           ]

          scenv : Env Term (wargs ++ xs)
                := Pi vfc top Implicit eqTy
                :: Pi vfc top Explicit wvalTy
                :: wvalEnv

          var : Term (wargs ++ xs)
              := Local vfc (Just False) (S Z) (Later First)

          binder : Term (wargs ++ xs) -> Term xs
                 := \ t => Bind vfc wargn (Pi vfc rig Explicit wvalTy)
                         $ Bind vfc name  (Pi vfc rigPrf Implicit eqTy) t

      pure (wargs ** (scenv, var, binder))

    -- Rewrite the clauses in the block to use an updated LHS.
    -- 'drop' is the number of additional with arguments we expect
    -- (i.e. the things to drop from the end before matching LHSs)
    mkClauseWith : (drop : Nat) -> Name ->
                   List (Maybe (PiInfo RawImp, Name)) ->
                   RawImp -> ImpClause ->
                   Core ImpClause
    mkClauseWith drop wname wargnames lhs (PatClause ploc patlhs rhs)
        = do log "declare.def.clause.with" 20 "PatClause"
             newlhs <- getNewLHS ploc drop nest wname wargnames lhs patlhs
             newrhs <- withRHS ploc drop wname wargnames rhs lhs
             pure (PatClause ploc newlhs newrhs)
    mkClauseWith drop wname wargnames lhs (WithClause ploc patlhs rig wval prf flags ws)
        = do log "declare.def.clause.with" 20 "WithClause"
             newlhs <- getNewLHS ploc drop nest wname wargnames lhs patlhs
             newwval <- withRHS ploc drop wname wargnames wval lhs
             ws' <- traverse (mkClauseWith (S drop) wname wargnames lhs) ws
             pure (WithClause ploc newlhs rig newwval prf flags ws')
    mkClauseWith drop wname wargnames lhs (ImpossibleClause ploc patlhs)
        = do log "declare.def.clause.with" 20 "ImpossibleClause"
             newlhs <- getNewLHS ploc drop nest wname wargnames lhs patlhs
             pure (ImpossibleClause ploc newlhs)

-- Calculate references for the given name, and recursively if they haven't
-- been calculated already: what its compile-time tree, the program the
-- frontend translates, refers to. The references are asked for first, so
-- that a definition whose references are known has its tree left as it is
-- held: every reference in the tree is read, so a stored tree is decoded.
calcRefs : {auto c : Ref Ctxt Defs} ->
           (aTotal : Name) -> (fn : Name) -> Core ()
calcRefs at fn
    = do defs <- get Ctxt
         Just gdef <- lookupCtxtExact fn (gamma defs)
              | _ => pure ()
         let Nothing = refersToM gdef
              | Just _ => pure () -- already done
         let PMDef r cargs body = definition gdef
              | _ => pure () -- not a function definition
         tree_ct <- treeOf body
         let metas = CaseTree.getMetas tree_ct
         traverse_ addToSave (keys metas)
         let refs = addRefs at metas tree_ct
         ignore $ addDef fn ({ refersToM := Just refs } gdef)
         traverse_ (calcRefs at) (keys refs ++ keys (getRefs at gdef.type))

warnUnreachable : {auto c : Ref Ctxt Defs} ->
                  Clause -> Core ()
warnUnreachable (MkClause env lhs rhs _)
    = recordWarning (UnreachableClause (getLoc lhs) env lhs)

isAlias : RawImp -> Maybe ((FC, Name)              -- head symbol
                          , List (FC, (FC, Name))) -- pattern variables
isAlias lhs
  = do let (hd, apps) = getFnArgs lhs []
       hd <- isIVar hd
       args <- traverse (isExplicit >=> bitraverse pure isIBindVar) apps
       pure (hd, args)

lookupOrAddAlias : {vars : _} ->
                   {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   {auto dl : Ref DLY DelayedElabs} ->
                   {auto s : Ref Syn SyntaxInfo} ->
                   {auto o : Ref ROpts REPLOpts} ->
                   List ElabOpt -> NestedNames vars -> Env Term vars -> FC ->
                   Name -> List ImpClause -> Core (Maybe GlobalDef)
lookupOrAddAlias eopts nest env fc n [cl@(PatClause _ lhs _)]
  = do defs <- get Ctxt
       log "declare.def.alias" 20 $ "Looking at \{show cl}"
       Nothing <- lookupCtxtExact n (gamma defs)
         | Just gdef => pure (Just gdef)
       -- No prior declaration:
       --   1) check whether it has the shape of an alias
       let Just (hd, args) = isAlias lhs
         | Nothing => pure Nothing
       --   2) check whether it could be a misspelling
       log "declare.def" 5 $
         "Missing type declaration for the alias "
         ++ show n
         ++ ". Checking first whether it is a misspelling."
       [] <- do -- get the candidates
                kept <- getSimilarNames n
                -- only keep the ones that haven't been defined yet
                decls <- for kept $ \ (cand, vis, weight) => do
                    Just gdef <- lookupCtxtExact cand (gamma defs)
                      | Nothing => pure Nothing -- should be impossible
                    let None = definition gdef
                      | _ => pure Nothing
                    pure (Just (cand, vis, weight))
                pure $ showSimilarNames (currentNS defs) n $ catMaybes decls
          | (_ :: _) => throw (NoDeclaration fc n)
       --   3) declare an alias
       log "declare.def" 5 "Not a misspelling: go ahead and declare it!"
       processType eopts nest env fc top Public []
          -- See #3409
          $ MkWithFCTyName fc (MkFCVal fc n) $ holeyType (map snd args)
       defs <- get Ctxt
       lookupCtxtExact n (gamma defs)

  where
    holeyType : List (FC, Name) -> RawImp
    holeyType [] = Implicit fc False
    holeyType ((xfc, x) :: xs)
      = let xfc = virtualiseFC xfc in
        IPi xfc top Explicit (Just x) (Implicit xfc False)
      $ holeyType xs

lookupOrAddAlias _ _ _ fc n _
  = do defs <- get Ctxt
       lookupCtxtExact n (gamma defs)

export
processDef : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto o : Ref ROpts REPLOpts} ->
             List ElabOpt -> NestedNames vars -> Env Term vars -> FC ->
             Name -> List ImpClause -> Core ()
processDef opts nest env fc n_in cs_in
  = do n <- inCurrentNS n_in
       defs <- get Ctxt
       Just gdef <- lookupOrAddAlias opts nest env fc n cs_in
         | Nothing => throw (NoDeclaration fc n)
       let None = definition gdef
            | _ => throw (AlreadyDefined fc n)
       let ty = gdef.type
       let mult = if isErased (multiplicity gdef)
                     then erased
                     else linear
       nidx <- resolveName n
       -- The erased positions found where the type was declared may be
       -- too few: a type that reaches its binders through a definition
       -- declared before and defined after is stuck there. A clause is
       -- checked against the whole spine, so it is complete now.
       updateErasable (Resolved nidx)
       Just gdef <- lookupCtxtExact (Resolved nidx) (gamma !(get Ctxt))
         | Nothing => throw (NoDeclaration fc n)

       -- Dynamically rebind default totality requirement to this function's totality requirement
       -- and use this requirement when processing `with` blocks
       log "declare.def" 5 $ "Traversing clauses of " ++ show n ++ " with mult " ++ show mult
       let treq = fromMaybe !getDefaultTotalityOption (findSetTotal (flags gdef))
       cs <- withTotality treq $
             traverse (checkClause mult (collapseDefault $ visibility gdef) treq
                                   nidx opts nest env) cs_in
       let clauses = rights cs

       (cargs ** (tree_ct, covers, unreachable)) <-
           logTime 3 ("Building compile time case tree for " ++ show n) $
              definitionTree fc mult n ty clauses

       traverse_ warnUnreachable unreachable

       logC "declare.def" 2 $
               do t <- toFullNames tree_ct
                  pure ("Case tree for " ++ show n ++ ": " ++ show t)

       ignore $ addDef (Resolved nidx)
                ({ definition := PMDef defaultPI cargs (LiveBody tree_ct clauses)
                 } gdef)
       when (collapseDefault (visibility gdef) == Public) $
           do let rmetas = getMetas tree_ct
              log "declare.def" 10 $ "Saving from " ++ show n ++ ": " ++ show (keys rmetas)
              traverse_ addToSave (keys rmetas)
       when (isUserName n && collapseDefault (visibility gdef) /= Private) $
           do let tymetas = getMetas ty
              traverse_ addToSave (keys tymetas)
       addToSave n

       atotal <- toResolvedNames (NS builtinNS (knownUN Kassert_total))
       logTime 3 ("Building size change graphs " ++ show n) $
         when (not (InCase `elem` opts)) $
           do calcRefs atotal (Resolved nidx)
              sc <- calculateSizeChange n clauses
              setSizeChange fc n sc

       cov <- logTime 3 ("Checking Coverage " ++ show n) $
                checkCoverage nidx ty mult (toMaybe (covers && all isRight cs) (cargs ** tree_ct)) clauses cs
       setCovering fc n cov
  where
    -- Move `withTotality` to Core.Context if we need it elsewhere
    ||| Temporarily rebind the default totality requirement (%default total/partial/covering).
    withTotality : TotalReq -> Lazy (Core a) -> Core a
    withTotality tot c = do
         defaultTotality <- getDefaultTotalityOption
         setDefaultTotalityOption tot
         x <- catch c (\error => do setDefaultTotalityOption defaultTotality
                                    throw error)
         setDefaultTotalityOption defaultTotality
         pure x


    simplePat : forall vars . Term vars -> Bool
    simplePat (Local {}) = True
    simplePat (Erased {}) = True
    simplePat (As _ _ _ p) = simplePat p
    simplePat _ = False

    -- Is the clause returned from 'checkClause' a catch all clause, i.e.
    -- one where all the arguments are variables? If so, no need to do the
    -- (potentially expensive) coverage check
    catchAll : Clause -> Bool
    catchAll (MkClause env lhs _ _)
       = all simplePat (getArgs lhs)

    -- The pattern built may match more than the clause's text, whose own
    -- refutation is not of it: it covers only where what a match tests of it
    -- is refuted, anything standing at its other places.
    getClause : Int -> RigCount -> Either RawImp Clause -> Core (Maybe Clause)
    getClause n mult (Left rawlhs)
        = catch (do lhsp <- getImpossibleTerm env nest rawlhs
                    (_, alone) <- tested (CompileTime mult CheckingCoverage) (Resolved n) noneUnified
                                    !(patsOf (Resolved n) lhsp)
                    Refuted <- checkAlone n mult (lhsOf fc n alone) | _ => pure Nothing
                    pure $ Just $ MkClause Env.empty lhsp (Erased (getFC rawlhs) Impossible) noneUnified)
                (\e => do text <- errorText e
                          log "declare.def" 5 $ "Error in getClause " ++ text
                          recordWarning $ GenericWarn (fromMaybe (getFC rawlhs) $ getErrorLoc e) text
                          pure Nothing)
    getClause _ _ (Right c) = pure (Just c)

    -- `built` is the definition's own tree, where coverage is checked by it:
    -- no other is built then.
    checkCoverage : Int -> ClosedTerm -> RigCount ->
                    (built : Maybe (args ** CaseTree args)) ->
                    List Clause -> List (Either RawImp Clause) ->
                    Core Covering
    checkCoverage n ty mult built clauses cs
        = do covcs' <- traverse (getClause n mult) cs -- Make stand in LHS for impossible clauses
             logC "declare.def" 5 $
               do pure $ unlines $ "Using clauses :"
                            :: map (("  " ++) . show) !(traverse toFullNames covcs')
             let covcs = mapMaybe id covcs'
             -- A catch-all clause leaves no case missing, so the tree that
             -- finds missing cases is built only where no clause is one.
             missCase <- if any catchAll clauses
                            then do logC "declare.def" 3 $ do pure "Catch all case in \{show !(getFullName (Resolved n))}"
                                    pure []
                            else do (_ ** ctree) <- maybe (coverageTree covcs) pure built
                                    logC "declare.def" 3 $ do pure $ "Working from " ++ show !(toFullNames ctree)
                                    getMissing fc (Resolved n) ty ctree
             logC "declare.def" 3 $
                     do mc <- traverse toFullNames missCase
                        pure ("Initially missing in " ++
                                 show !(getFullName (Resolved n)) ++ ":\n" ++
                                showSep "\n" (map show mc))
             -- Filter out the ones which are impossible
             missImp <- for missCase $ \tm => do
                          pure $ case !(checkAlone n mult tm) of
                               Refuted => Nothing
                               Stands found => Just found
                               Undecided => Just tm
             -- Only a clause with a body can handle a missing case. Erasure
             -- can turn a refuted pattern into a match for a real input.
             missMatch <- traverse (checkMatched (not $ isErased mult) clauses) (mapMaybe id missImp)
             let miss = catMaybes missMatch
             if isNil miss
                then do [] <- getNonCoveringRefs fc (Resolved n)
                           | ns => toFullNames (NonCoveringCall ns)
                        pure IsCovering
                else pure (MissingCases miss)
      where
        coverageTree : List Clause -> Core (args ** CaseTree args)
        coverageTree covcs
            = do (_ ** (ctree, _)) <- getPMDef fc (CompileTime mult CheckingCoverage) (Resolved n) ty covcs
                 countWork { coverageTrees $= S }
                 pure (_ ** ctree)
