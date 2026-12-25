-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Termination.CallGraph

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Normalise.Run
import Core.Options
import Core.Value

import Core.Termination.Positivity

import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.SparseMatrix

import Data.List1
import Data.SortedMap
import Data.SortedSet
import Data.String

%default covering

-- Whether a normal form mentions one of the `own` innermost variables.
mentions : (own : Nat) -> Term vars -> Bool
mentions own (Local _ _ idx _) = idx < own
mentions own (Meta _ _ _ args) = any (mentions own) args
mentions own (Bind _ _ b sc) = any (mentions own) b || mentions (S own) sc
mentions own (App _ f a) = mentions own f || mentions own a
mentions own (TDelayed _ _ ty) = mentions own ty
mentions own (TDelay _ _ ty tm) = mentions own ty || mentions own tm
mentions own (TForce _ _ tm) = mentions own tm
mentions own _ = False

-- Whether a normal type is the same type whatever the `own` innermost
-- variables are: it neither ranges over types nor computes one from them.
settled : {auto c : Ref Ctxt Defs} -> Defs -> (own : Nat) -> Term vars -> Core Bool
settled defs own (TType {}) = pure False
settled defs own (TDelayed _ _ ty) = settled defs own ty
settled defs own (Bind _ _ b sc)
    = if !(settled defs own (binderType b)) then settled defs (S own) sc else pure False
settled defs own tm
    = case getFnArgs tm of
           (Ref _ Func fn, args) =>
             if any (mentions own) args then givesValue fn args else allM (settled defs own) args
           (Ref {}, args) => allM (settled defs own) args
           (Local {}, args) => allM (settled defs own) args
           _ => pure (not (mentions own tm))
  where
    codomain : List (Term vs) -> Term vs -> Bool
    codomain (a :: args) (Bind _ _ (Pi {}) sc) = codomain args (subst a sc)
    codomain _ (Bind _ _ (Pi {}) sc) = codomain [] sc
    codomain _ tm = case getFn tm of
                       Ref _ (TyCon {}) _ => True
                       PrimVal {} => True
                       _ => False

    givesValue : Name -> List (Term vars) -> Core Bool
    givesValue fn args
        = do Just ty <- lookupTyExact fn (gamma defs) | Nothing => pure False
             pure (codomain args (embed !(normalise defs Env.empty ty)))

-- Whether a function of this normal type, given these arguments, returns
-- something no larger than itself. What it returns was put in it, unless an
-- argument can hold the function: strict positivity keeps the type that
-- holds it out of an argument's type, but not where that type is chosen by
-- an argument before it, as in `(a : Type) -> a -> a`. A type that an
-- earlier field of the constructor chose, or that data packs, is not seen.
noLarger : {auto c : Ref Ctxt Defs} -> Defs -> (own : Nat) -> Term vars -> List arg -> Core Bool
noLarger defs own _ [] = pure True
noLarger defs own (Bind _ _ (Pi _ _ _ dom) sc) (_ :: args)
    = if !(settled defs own dom) then noLarger defs (S own) sc args else pure False
noLarger defs own (TDelayed _ LLazy ty) args = noLarger defs own ty args
noLarger _ _ _ _ = pure False

-- The label of a comparison's memo of the pairs it has compared.
data SizeMemo : Type where

-- A step from a term into one of its parts: into the term a dotted pattern
-- holds, into either side of an as pattern, into a metavariable's
-- solution, or into an application's argument, by its position.
data Step = Undotted | AsPattern | AsTerm | Solution | Argument Nat

Eq Step where
  Undotted == Undotted = True
  AsPattern == AsPattern = True
  AsTerm == AsTerm = True
  Solution == Solution = True
  Argument i == Argument j = i == j
  _ == _ = False

Ord Step where
  compare (Argument i) (Argument j) = compare i j
  compare x y = compare (kind x) (kind y)
    where
      kind : Step -> Nat
      kind Undotted = 0
      kind AsPattern = 1
      kind AsTerm = 2
      kind Solution = 3
      kind (Argument _) = 4

data Guardedness = Toplevel | Unguarded | Guarded | InDelay

rank : Guardedness -> Nat
rank Toplevel = 0
rank Unguarded = 1
rank Guarded = 2
rank InDelay = 3

-- How much of a call's result is asked for, against what is asked of its
-- caller: less under a Delay, as much where the caller returns it, and any
-- amount where something else takes it apart.
resultChange : Guardedness -> SizeChange
resultChange InDelay = Smaller
resultChange Unguarded = Unknown
resultChange _ = Same

-- Where the arguments of a constructor stand.
inside : Guardedness -> Guardedness
inside Toplevel = Guarded
inside g = g

Eq Guardedness where
  x == y = rank x == rank y

Ord Guardedness where
  compare x y = compare (rank x) (rank y)

-- The label of the set of the normal form's `let`s whose value's calls have
-- been read, by the `let`'s place among the normal form's binders and the
-- guardedness it was read at: a value is read once at each guardedness its
-- variable is used at, however often it is used (`findSC`).
data LetsRead : Type where

-- Each kind of node that holds terms is compared by a function of its own,
-- so that every recursive call is on a part of its arguments.
mutual
  total
  sizeEqPi : {auto 0 cv : CompatibleVars rhsVars lhsVars} ->
             PiInfo (Term rhsVars) -> PiInfo (Term lhsVars) -> Bool
  sizeEqPi Implicit Implicit = True
  sizeEqPi Explicit Explicit = True
  sizeEqPi AutoImplicit AutoImplicit = True
  sizeEqPi (DefImplicit t) (DefImplicit t') = sizeEq t t'
  sizeEqPi _ _ = False

  total
  sizeEqBinder : {auto 0 cv : CompatibleVars rhsVars lhsVars} ->
                 Binder (Term rhsVars) -> Binder (Term lhsVars) -> Bool
  sizeEqBinder (Lam _ c p ty) (Lam _ c' p' ty')
      = c == c' && sizeEqPi p p' && sizeEq ty ty'
  sizeEqBinder (Let _ c v ty) (Let _ c' v' ty')
      = c == c' && sizeEq v v' && sizeEq ty ty'
  sizeEqBinder (Pi _ c p ty) (Pi _ c' p' ty')
      = c == c' && sizeEqPi p p' && sizeEq ty ty'
  sizeEqBinder (PVar _ c p ty) (PVar _ c' p' ty')
      = c == c' && sizeEqPi p p' && sizeEq ty ty'
  sizeEqBinder (PLet _ c v ty) (PLet _ c' v' ty')
      = c == c' && sizeEq v v' && sizeEq ty ty'
  sizeEqBinder (PVTy _ c ty) (PVTy _ c' ty') = c == c' && sizeEq ty ty'
  sizeEqBinder _ _ = False

  total
  sizeEqTerms : {auto 0 cv : CompatibleVars rhsVars lhsVars} ->
                List (Term rhsVars) -> List (Term lhsVars) -> Bool
  sizeEqTerms (t :: ts) (u :: us) = sizeEq t u && sizeEqTerms ts us
  sizeEqTerms [] [] = True
  sizeEqTerms _ _ = False

  total
  sizeEq : {auto 0 cv : CompatibleVars rhsVars lhsVars} ->
           Term rhsVars -> -- RHS
           Term lhsVars -> -- LHS: may contain dot-patterns, try both sides of as patterns
           Bool
  sizeEq (Local _ _ idx _) (Local _ _ idx' _) = idx == idx'
  sizeEq (Ref _ _ n) (Ref _ _ n') = n == n'
  sizeEq (Meta _ _ i args) (Meta _ _ i' args') = i == i' && sizeEqTerms args args'
  sizeEq (Bind _ _ b sc) (Bind _ _ b' sc') = sizeEqBinder b b' && sizeEq sc sc'
  sizeEq (App _ f a) (App _ f' a') = sizeEq f f' && sizeEq a a'
  sizeEq (As _ _ a p) p' = sizeEq p p'
  sizeEq p (As _ _ a p') = sizeEq p a || sizeEq p p'
  sizeEq (TDelayed _ _ t) (TDelayed _ _ t') = sizeEq t t'
  sizeEq (TDelay _ _ t x) (TDelay _ _ t' x') = sizeEq t t' && sizeEq x x'
  sizeEq (TForce _ _ t) (TForce _ _ t') = sizeEq t t'
  sizeEq (PrimVal _ c) (PrimVal _ c') = c == c'
  -- traverse dotted LHS terms
  sizeEq t (Erased _ (Dotted t')) = eqTerm t t' -- t' is no longer a pattern
  sizeEq (TType {}) (TType {}) = True
  sizeEq _ _ = False

-- Remove every Delay and Force of a Lazy type, so that each one left guards
-- a coinductive call. The type itself stays, since a function may match on
-- it: `foo (Lazy T) (Delay x)` and `foo T x` need not be equal.
delazy : Defs -> Term vars -> Term vars
delazy defs (TDelayed fc r ty) = TDelayed fc r (delazy defs ty)
delazy defs (TDelay fc d@(MkDelaying LInf _) ty tm) = TDelay fc d (delazy defs ty) (delazy defs tm)
delazy defs (TDelay _ _ _ tm) = delazy defs tm
delazy defs (TForce fc LInf t) = TForce fc LInf (delazy defs t)
delazy defs (TForce _ _ t) = delazy defs t
delazy defs (Meta fc n i args) = Meta fc n i (map (delazy defs) args)
-- A written Delay runs nothing at its `let`: that is a quantity of 0.
delazy defs (Bind fc x (Let lfc _ val@(TDelay {}) ty) sc)
    = Bind fc x (Let lfc erased (delazy defs val) (delazy defs ty)) (delazy defs sc)
delazy defs (Bind fc x b sc)
    = Bind fc x (map (delazy defs) b) (delazy defs sc)
delazy defs (App fc f a) = App fc (delazy defs f) (delazy defs a)
delazy defs (As fc s a p) = As fc s (delazy defs a) (delazy defs p)
delazy defs (Erased fc (Dotted t)) = Erased fc (Dotted (delazy defs t))
delazy defs tm = tm

-- A term as deep as `depth`, measured as `unfoldLets` measures, each part
-- below it erased: as much of it as a comparison with a pattern reads.
truncated : Nat -> Term vars -> Term vars
truncated Z tm = Erased (getLoc tm) Placeholder
truncated depth@(S k) (App fc f a) = App fc (truncated depth f) (truncated k a)
truncated depth (As fc s a p) = As fc s (truncated depth a) (truncated depth p)
truncated depth (Meta fc n i args) = Meta fc n i (map (truncated depth) args)
truncated (S k) (Bind fc x b sc) = Bind fc x (map (truncated k) b) (truncated k sc)
truncated (S k) (TDelayed fc r t) = TDelayed fc r (truncated k t)
truncated (S k) (TDelay fc r ty t) = TDelay fc r (truncated k ty) (truncated k t)
truncated (S k) (TForce fc r t) = TForce fc r (truncated k t)
truncated _ tm = tm

-- The normal form the graph is read off shares each `let`'s value, which
-- it reads back once, at the `let`, and refers to by the variable; the
-- term with every such value put in, which a comparison with a pattern
-- reads, is unfolded from it only as deep as the comparison reads: `depth`
-- deep, a function and the head of its application at one depth, each
-- argument one deeper. `inner` counts the normal form's own binders in
-- scope: a `let` of the clause's environment, past them, stays the
-- variable the normal form leaves it.
unfoldLets : {vars : _} -> Env Term vars -> (inner : Nat) -> Nat -> Term vars -> Term vars
unfoldLets env inner Z tm = tm
unfoldLets env inner depth tm@(Local _ _ idx p)
    = if idx >= inner then tm else
        case letValueAt p env of
             Just val => unfoldLets env inner depth val
             Nothing => tm
unfoldLets env inner depth@(S k) (App fc f a)
    = App fc (unfoldLets env inner depth f) (unfoldLets env inner k a)
unfoldLets env inner depth (As fc s a p)
    = As fc s (unfoldLets env inner depth a) (unfoldLets env inner depth p)
-- A metavariable's solution may put its arguments at any depth.
unfoldLets env inner depth (Meta fc n i args)
    = Meta fc n i (map (unfoldLets env inner depth) args)
-- A `let` inside the term: its scope with the value put in, each as deep
-- as it is read.
unfoldLets env inner depth (Bind fc x (Let _ _ v _) sc)
    = unfoldLets env inner depth (subst (truncated depth v) (truncated depth sc))
unfoldLets env inner (S k) (Bind fc x b sc)
    = Bind fc x (map (unfoldLets env inner k) b) (unfoldLets (b :: env) (S inner) k sc)
unfoldLets env inner (S k) (TDelayed fc r t) = TDelayed fc r (unfoldLets env inner k t)
unfoldLets env inner (S k) (TDelay fc r ty t)
    = TDelay fc r (unfoldLets env inner k ty) (unfoldLets env inner k t)
unfoldLets env inner (S k) (TForce fc r t) = TForce fc r (unfoldLets env inner k t)
unfoldLets env inner _ tm = tm

-- How deep a pattern is, measured as `unfoldLets` measures.
patternDepth : Term vars -> Nat
patternDepth (App _ f a) = max (patternDepth f) (S (patternDepth a))
patternDepth (As _ _ a p) = max (patternDepth a) (patternDepth p)
patternDepth (Erased _ (Dotted t)) = patternDepth t
patternDepth (Meta _ _ _ args) = S (foldr (max . patternDepth) Z args)
patternDepth (Bind _ _ b sc)
    = S (max (patternDepth (binderType b)) (patternDepth sc))
patternDepth (TDelayed _ _ t) = S (patternDepth t)
patternDepth (TDelay _ _ ty t) = S (max (patternDepth ty) (patternDepth t))
patternDepth (TForce _ _ t) = S (patternDepth t)
patternDepth _ = Z

-- The depth to which a term compared with the patterns is read: below the
-- deepest, where a comparison finds the term deeper than the pattern.
comparedDepth : List (Term vars) -> Nat
comparedDepth pats = S (S (foldr (max . patternDepth) Z pats))

-- The reads of the values of the `let`s bound below `level`, counted among
-- the normal form's binders: those at it or above were bound by binders
-- the walk has left. Each read is dropped once, so the reads of a
-- right-hand side cost what they are.
below : Nat -> SortedSet (Nat, Guardedness) -> SortedSet (Nat, Guardedness)
below level seen
    = case SortedSet.rightMost seen of
           Just read@(l, _) => if l >= level then below level (SortedSet.delete read seen) else seen
           Nothing => seen

-- The questions asked while one is answered, each a function and the place of
-- an argument. One met again adds no use its first reading does not see.
data Asking : Type where

mutual
  -- Whether a call asks no more of its argument `i` than is asked of its result,
  -- counted in the Delays that get forced: the argument then stands where the
  -- call stands. A constructor asks as much, and so does a type of a parameter
  -- it uses only positively.
  asksNoMore : {auto c : Ref Ctxt Defs} -> {auto asked : Ref Asking (List (Name, Nat))} ->
               Defs -> Name -> Nat -> Core Bool
  asksNoMore defs n_in i
      = do n <- getFullName n_in
           seen <- get Asking
           if (n, i) `elem` seen then pure True else do
             put Asking ((n, i) :: seen)
             case definition <$> !(lookupCtxtExact n (gamma defs)) of
                  Just (DCon {}) => pure True
                  Just (Builtin _) => pure True
                  Just (TCon _ params _ _ _ _ _) =>
                    if NatSet.elem i params then usesPositively n i else pure False
                  Just (PMDef _ args body) =>
                    do tree <- treeOf body
                       if i < length args then inTree defs (== i) tree else do
                         -- `f x = g a` gives an argument past its own to `g`.
                         let STerm _ tm = tree | _ => pure False
                             (Ref _ _ g, given) = getFnArgs tm | _ => pure False
                         asksNoMore defs g (length given + minus i (length args))
                  _ => pure False

  -- The same of the variables `mine` in what a match goes on to. Matching past
  -- a Delay forces it, and an arrow taken apart gives its left side.
  inTree : {vs : _} -> {auto c : Ref Ctxt Defs} -> {auto asked : Ref Asking (List (Name, Nat))} ->
           Defs -> (mine : Nat -> Bool) -> CaseTree vs -> Core Bool
  inTree {vs} defs mine (Case idx _ _ alts) = allM inAlt alts
    where
      binding : Nat -> Bool -> Nat -> Bool
      binding k new j = if j < k then new else mine (minus j k)

      inAlt : CaseAlt vs -> Core Bool
      inAlt (ConCase n _ args sc)
          = if mine idx && n == knownUN KArrow then pure False
               else inTree defs (binding (length args) (mine idx)) sc
      inAlt (DelayCase _ _ sc) = if mine idx then pure False else inTree defs (binding 2 False) sc
      inAlt (ConstCase _ sc) = inTree defs mine sc
      inAlt (DefaultCase sc) = inTree defs mine sc
  inTree {vs} defs mine (STerm _ tm)
      = do rhs <- normaliseOpts tcOnly defs (mkEnv (getLoc tm) vs) tm
           inTerm defs mine (Just 0) (delazy defs rhs)
  inTree _ _ _ = pure True

  -- The same in a term. `over` is how many of the Delays around it no Force has
  -- used up: that much less is asked of it. Nothing where any amount may be.
  inTerm : {auto c : Ref Ctxt Defs} -> {auto asked : Ref Asking (List (Name, Nat))} ->
           Defs -> (mine : Nat -> Bool) -> (over : Maybe Nat) -> Term vs -> Core Bool
  inTerm defs mine over (Bind _ _ b sc)
      = case b of
             Let _ _ val _ =>
               do unused <- inTerm defs mine Nothing val
                  True <- (if unused || not (isJust over) then pure unused else inTerm defs mine (0 <$ over) val)
                    | False => pure False
                  inTerm defs (under (not unused)) over sc
             _ => do True <- allM (inTerm defs mine Nothing) (toList b)
                       | False => pure False
                     inTerm defs (under False) over sc
    where
      under : Bool -> Nat -> Bool
      under new Z = new
      under _ (S j) = mine j
  inTerm defs mine over (TDelay _ _ _ tm) = inTerm defs mine (S <$> over) tm
  inTerm defs mine over (TDelayed _ r ty) = inTerm defs mine (if r == LInf then S <$> over else over) ty
  inTerm defs mine over (TForce _ _ tm)
      = inTerm defs mine (case over of { Just (S k) => Just k; _ => Nothing }) tm
  inTerm defs mine over (Local _ _ i _) = pure (isJust over || not (mine i))
  inTerm defs mine over (Meta _ _ _ args) = allM (inTerm defs mine Nothing) args
  inTerm {vs} defs mine over tm@(App {})
      = do let (fn, args) = getFnArgs tm
           True <- inTerm defs mine over fn | False => pure False
           allM (inArg fn) (zip [0 .. length args] args)
    where
      inArg : Term vs -> (Nat, Term vs) -> Core Bool
      inArg fn (i, arg)
          = do False <- inTerm defs mine Nothing arg | True => pure True
               let (Ref _ _ n, True) = (fn, isJust over) | _ => pure False
               True <- asksNoMore defs n i | False => pure False
               inTerm defs mine over arg
  inTerm _ _ _ _ = pure True

mutual
  -- The calls the RHS makes, after `found`, in the order the walk meets
  -- them. Each is added once, where it is met, so the calls a term makes
  -- cost what they are, however deep the applications they stand in.
  -- `inner` counts the normal form's own binders the walk is under: a
  -- `let`'s place among them, from the outside, names its reads.
  findSC : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto lr : Ref LetsRead (SortedSet (Nat, Guardedness))} ->
           Defs -> Env Term vars -> (inner : Nat) -> Guardedness ->
           List (Term vars) -> -- LHS args
           Term vars -> -- RHS
           SnocList SCCall -> Core (SnocList SCCall)
  -- A `let`'s value runs at the `let`, used or not, so its calls are read
  -- there, and again where its variable is used at another guardedness
  -- (`letCalls`); not so a function, nor a value of quantity 0. A function
  -- that waits for arguments runs only those it has.
  -- The types a function or a function type writes, and a default, are part
  -- of the value: their calls count, and no Delay around them guards them.
  findSC {vars} defs env inner g pats (Bind fc n b sc) found
       = do update LetsRead (below inner)
            met <- atBinder b
            findSC defs (b :: env) (S inner) g (map weaken pats) sc met
    where
      takesMore : Term vars -> Nat -> Core Bool
      takesMore (Ref _ Func fn) given
          = do Just (PMDef _ params _) <- lookupDefExact fn (gamma defs) | _ => pure False
               pure (given < length params)
      takesMore _ _ = pure False

      atBinder : Binder (Term vars) -> Core (SnocList SCCall)
      atBinder (Let _ _ (Bind _ _ (Lam {}) _) _) = pure found
      atBinder (Let _ c val _)
          = if isErased c then pure found else
              do let (fn, args) = getFnArgs val
                 waits <- takesMore fn (length args)
                 met <- if waits then foldlC (\acc, arg => findSC defs env inner Unguarded pats arg acc) found args
                                 else findSC defs env inner g pats val found
                 update LetsRead ((if waits then id else SortedSet.insert (inner, g)) . below inner)
                 pure met
      atBinder b = foldlC (\acc, ty => findSC defs env inner Unguarded pats ty acc) found b
  -- If we're Guarded and find a Delay, continue with the argument as InDelay
  findSC defs env inner g pats (TDelay _ _ _ tm) found
      = findSC defs env inner (if g == Guarded then InDelay else g) pats tm found
  findSC defs env inner g pats (TForce _ _ tm) found
      = findSC defs env inner Unguarded pats tm found
  -- A type under Inf is to a type what a value under Delay is to a value
  findSC defs env inner g pats (TDelayed _ r ty) found
      = findSC defs env inner (if r == LInf && g /= Unguarded then InDelay else g) pats ty found
  findSC {vars} defs env inner g pats tm found
      = do let (fn, args) = getFnArgs tm
           Nothing <- letCalls fn args
               | Just res => pure res
           let Ref fc nt cn = fn
               | Meta _ _ _ held => inArgs Unguarded (held ++ args) found
               | _ => inArgs Unguarded (if isNil args then [] else fn :: args) found
           False <- pure (!(toFullNames cn) == NS builtinNS (knownUN Kassert_total))
               | True => pure found
           case nt of
             DataCon {} => inArgs (inside g) args found
             TyCon {} => argCalls defs env inner g pats cn args found
             Func => findSCcall defs env inner g pats fc cn args found
             _ => inArgs Unguarded args found
      where
        inArgs : Guardedness -> List (Term vars) -> SnocList SCCall -> Core (SnocList SCCall)
        inArgs h args found = foldlC (\acc, arg => findSC defs env inner h pats arg acc) found args

        -- A variable a `let` of the normal form binds stands for its value:
        -- the calls its value makes, read once at each guardedness it is
        -- used at. The normal form refers to a shared value only where it
        -- stands unapplied.
        letCalls : Term vars -> List (Term vars) -> Core (Maybe (SnocList SCCall))
        letCalls (Local fc _ idx p) []
            = if idx >= inner then pure Nothing else
                case letValueAt p env of
                     Just val =>
                       do let key = (minus inner (S idx), g)
                          seen <- get LetsRead
                          if SortedSet.contains key seen
                             then pure (Just found)
                             else do put LetsRead (SortedSet.insert key seen)
                                     Just <$> findSC defs env inner g pats val found
                     Nothing => pure Nothing
        letCalls _ _ = pure Nothing

  -- Where a comparison stands: the steps from the term checked (the RHS)
  -- to the subterm compared, and from the argument it might be smaller
  -- than (the LHS) to its subterm, innermost first. The steps name the
  -- subterms, and a comparison is a function of the two, so each pair is
  -- compared once: the comparisons that descend the argument alone and
  -- those that descend both in step reach the same pair along every
  -- interleaving of the two, exponentially many in the depth of a
  -- constructor matched on both sides, and remembering each pair bounds
  -- the work by the product of the two terms' sizes.

  -- Return whether first argument is structurally smaller than the second.
  sizeCompare : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto env : Env Term vars} ->
                {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                (rhsAt, lhsAt : List Step) ->
                Term vars -> -- RHS: term we're checking
                Term vars -> -- LHS: argument it might be smaller than
                Core SizeChange

  compareNew : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto env : Env Term vars} ->
               {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
               (rhsAt, lhsAt : List Step) -> Term vars -> Term vars -> Core SizeChange
  sizeCompareCon : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto env : Env Term vars} ->
                   {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                   (rhsAt, lhsAt : List Step) -> Term vars -> Term vars -> Core Bool
  sizeCompareTyCon : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto env : Env Term vars} ->
                     {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                     (rhsAt, lhsAt : List Step) -> Term vars -> Term vars -> Core Bool
  sizeCompareProdConArgs : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto env : Env Term vars} ->
                           {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                           (rhsAt, lhsAt : List Step) -> Nat ->
                           List (Term vars) -> List (Term vars) -> Core SizeChange

  sizeCompare rhsAt lhsAt s t
      = case lookup (rhsAt, lhsAt) !(get SizeMemo) of
             Just c => pure c
             Nothing => do c <- compareNew rhsAt lhsAt s t
                           update SizeMemo (insert (rhsAt, lhsAt) c)
                           pure c

  compareNew rs ls s (Erased _ (Dotted t)) = sizeCompare rs (Undotted :: ls) s t
  compareNew rs ls _ (Erased {}) = pure Unknown -- incomparable!
  -- for an as pattern, it's smaller if it's smaller than either part
  compareNew rs ls s (As _ _ p t)
      = pure $ !(sizeCompare rs (AsPattern :: ls) s p) `max` !(sizeCompare rs (AsTerm :: ls) s t)
  compareNew rs ls (As _ _ p s) t
      = pure $ !(sizeCompare (AsPattern :: rs) ls p t) `max` !(sizeCompare (AsTerm :: rs) ls s t)
  -- if they're both metas, let sizeEq check if they're the same
  compareNew rs ls s@(Meta {}) t@(Meta {}) = pure (if sizeEq s t then Same else Unknown)
  -- otherwise try to expand RHS meta
  compareNew rs ls s@(Meta n _ i args) t = do
    Just gdef <- lookupCtxtExact (Resolved i) (gamma defs) | _ => pure Unknown
    let (PMDef _ [] body) = definition gdef | _ => pure Unknown
    STerm _ tm <- treeOf body | _ => pure Unknown
    sizeCompare (Solution :: rs) ls (substMeta (embed tm) args zero Subst.empty) t
    where
      -- The solution applied to the arguments: each one it abstracts
      -- substituted, and the rest applied to what that leaves.
      substMeta : {0 drop, vs : _} ->
                  Term (drop ++ vs) -> List (Term vs) ->
                  SizeOf drop -> SubstEnv drop vs ->
                  Term vs
      substMeta (Bind bfc n (Lam _ c e ty) sc) (a :: as) drop env
          = substMeta sc as (suc drop) (a :: env)
      substMeta (Bind bfc n (Let _ c val ty) sc) as drop env
          = substMeta (subst val sc) as drop env
      substMeta rhs as drop env = apply (getLoc s) (substs drop env rhs) as

  -- Against a closed natural's literal, only a closed natural is smaller
  -- or the same, by its count, read at once (`literalCountIn`,
  -- `writtenCount`): a literal holds no variable, and presented a
  -- successor at a time it would cost its count. Otherwise each side is
  -- read by its constructors: a closed natural's literal as its
  -- outermost constructor over its predecessor (`presentedTerm`).
  compareNew rs ls s t
     = case !(literalCountIn defs t) of
         Just (m, k) => pure (case writtenCount m s of
                                Just j => if j < k then Smaller else if j == k then Same else Unknown
                                Nothing => Unknown)
         Nothing => do
           s <- presentedTerm defs s
           t <- presentedTerm defs t
           if !(sizeCompareTyCon rs ls s t) then pure Same
             else if !(sizeCompareCon rs ls s t)
               then pure Smaller
               else sizeCompareApp s t

  sizeCompareProdConArgs _ _ _ [] [] = pure Same
  sizeCompareProdConArgs rs ls i (x :: xs) (y :: ys) =
    case !(sizeCompare (Argument i :: rs) (Argument i :: ls) x y) of
      Unknown => pure Unknown
      t => (t <+>) <$> sizeCompareProdConArgs rs ls (S i) xs ys
  sizeCompareProdConArgs _ _ _ _ _ = pure Unknown

  sizeCompareTyCon rs ls s t
      = case (getFnArgs t, getFnArgs s) of
             ((Ref _ (TyCon {}) cn, args), (Ref _ (TyCon {}) cn', args')) =>
               if cn == cn' then (Unknown /=) <$> sizeCompareProdConArgs rs ls 0 args' args else pure False
             _ => pure False

  sizeCompareCon rs ls s t
      = case getFnArgs t of
             (Ref _ (DataCon {}) cn, args) =>
                -- if s is smaller or equal to an arg, then it is smaller than t
                if !(anyM (\(i, arg) => (Unknown /=) <$> sizeCompare rs (Argument i :: ls) s arg)
                          (zip [0 .. length args] args)) then pure True
                else case getFnArgs s of
                        -- if s is a matching DataCon, applied to same number of args,
                        -- no Unknown args, and at least one Smaller
                        (Ref _ (DataCon {}) cn', args') =>
                           if cn == cn' && length args == length args'
                              then (Smaller ==) <$> sizeCompareProdConArgs rs ls 0 args' args
                              else pure False
                        _ => pure False
             _ => pure False

  sizeCompareApp : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto env : Env Term vars} ->
                   Term vars -> Term vars -> Core SizeChange
  sizeCompareApp s t =
    let (f, args) = getFnArgs s
        (g, args') = getFnArgs t
    in if sizeEq f g then checkArgs args args' else pure Unknown
    where
      checkArgs : List (Term vars) -> List (Term vars) -> Core SizeChange
      checkArgs Nil Nil = pure Same
      checkArgs rest Nil = case t of
          Local _ _ idx p => do ty <- normalise defs env !(getTerm (gnfLocal p env))
                                pure $ if !(noLarger defs 0 ty rest) then Same else Unknown
          _ => pure Unknown
      checkArgs (s :: ss) (t :: ts) = if sizeEq s t then checkArgs ss ts else pure Unknown
      checkArgs _ (t :: ts) = pure Unknown

  -- Compares a term with an argument it might be smaller than, each pair
  -- of their subterms once.
  compareRoot : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto env : Env Term vars} ->
                Term vars -> Term vars -> Core SizeChange
  compareRoot s t
      = do memo <- newRef SizeMemo empty
           sizeCompare [] [] s t

  -- Calculate the size change for the given argument.  i.e., return the
  -- relative size of the given argument to each entry in 'pats', each
  -- variable a `let` binds read as its value as deep as a pattern is.
  mkChange : {auto c : Ref Ctxt Defs} -> {vars : _} -> Defs -> Env Term vars -> (inner : Nat) -> Name ->
             (pats : List (Term vars)) ->
             (arg : Term vars) ->
             Core (List SizeChange)
  mkChange defs env inner aSmaller pats arg_in
    = let arg = unfoldLets env inner (comparedDepth pats) arg_in in
          case getFnArgs arg of
               -- 'assert_smaller' says it is smaller than its second argument
               (Ref _ _ fn, [_, _, s, _]) =>
                 let said = if fn == aSmaller then compareRoot s else const (pure Unknown) in
                 traverse (\p => case !(said p) of
                                       Unknown => compareRoot arg p
                                       _ => pure Smaller) pats
               _ => traverse (compareRoot arg) pats

  -- Given a name of a case function, and a list of the arguments being
  -- passed to it, update the pattern list so that it's referring to the LHS
  -- of the case block function and return the corresponding RHS.

  -- This way, we can build case blocks directly into the size change graph
  -- rather than treating the definitions separately.
  getCasePats : {auto c : Ref Ctxt Defs} ->
                {vars : _} ->
                Defs -> Name -> List (Term vars) ->
                List (Term vars) ->
                Core (Maybe (List (vs ** (Env Term vs,
                                         List (Term vs), Term vs))))

  getCasePats {vars} defs n pats args
      = do Just (PMDef _ _ body) <- lookupDefExact n (gamma defs)
             | _ => pure Nothing
           let Just pdefs = clausesOf body
             | Nothing => throw (InternalError ("No clauses are stored of " ++ show n))
           log "totality" 20 $
             unwords ["Looking at the", show (length pdefs), "cases of", show  n]
           let pdefs' = map matchArgs pdefs
           logC "totality" 20 $ do
              old <- for pdefs $ \ (_ ** (_, lhs, rhs)) =>
                       pure $ "    " ++ show !(toFullNames lhs) ++ " => " ++ show !(toFullNames rhs)
              new <- for pdefs' $ \ (_ ** (_, lhs, rhs)) =>
                       pure $ "    " ++ show !(traverse toFullNames lhs) ++ " => " ++ show !(toFullNames rhs)
              pure $ unlines $ "Updated" :: old ++ "  to:" :: new
           pure $ Just pdefs'

    where
      updateRHS : {vs, vs' : _} ->
                  List (Term vs, Term vs') -> Term vs -> Term vs'
      updateRHS {vs} {vs'} ms tm
          = case lookupTm tm ms of
                 Nothing => urhs tm
                 Just t => t
        where
          urhs : Term vs -> Term vs'
          urhs (Local fc _ _ _) = Erased fc Placeholder
          urhs (Ref fc nt n) = Ref fc nt n
          urhs (Meta fc m i margs) = Meta fc m i (map (updateRHS ms) margs)
          urhs (App fc f a) = App fc (updateRHS ms f) (updateRHS ms a)
          urhs (As fc s a p) = As fc s (updateRHS ms a) (updateRHS ms p)
          urhs (TDelayed fc r ty) = TDelayed fc r (updateRHS ms ty)
          urhs (TDelay fc r ty tm) = TDelay fc r (updateRHS ms ty) (updateRHS ms tm)
          urhs (TForce fc r tm) = TForce fc r (updateRHS ms tm)
          urhs (Bind fc x b sc)
              = Bind fc x (map (updateRHS ms) b)
                  (updateRHS (map (\vt => (weaken (fst vt), weaken (snd vt))) ms) sc)
          urhs (PrimVal fc c) = PrimVal fc c
          urhs (Erased fc why) = Erased fc (map (updateRHS ms) why)
          urhs (TType fc u) = TType fc u

          lookupTm : Term vs -> List (Term vs, Term vs') -> Maybe (Term vs')
          lookupTm tm [] = Nothing
          -- Two names of one value are found as the inner one, with its shape.
          lookupTm (As _ _ _ tm@(As {})) tms = lookupTm tm tms
          -- An @ in the parent keeps the variable and what its pattern
          -- says of the shape. A pattern that is a variable says nothing,
          -- and its @ compares as the variable alone, so the variable
          -- stands for it: kept, each case block nested in the last would
          -- wrap its own variable in one more @ round it.
          lookupTm (As fc s p tm) tms
              = do tm' <- lookupTm tm tms
                   Just $ case urhs tm of
                               Erased _ Placeholder => tm'
                               pat => As fc s tm' pat
          lookupTm tm ((As fc s p tm', v) :: tms)
              = if tm == p then Just v else
                   case lookupTm tm [(tm', v)] of
                        Just found => Just $ As fc s (urhs p) found
                        Nothing => lookupTm tm tms
          lookupTm tm ((tm', v) :: tms)
              = if tm == tm'
                   then Just v
                   else lookupTm tm tms

      matchArgs : (vs ** (Env Term vs, Term vs, Term vs)) ->
                  (vs ** (Env Term vs, List (Term vs), Term vs))
      matchArgs (_ ** (env', lhs, rhs))
         = let patMatch = reverse (zip args (getArgs (delazy defs lhs))) in
               (_ ** (env', map (updateRHS patMatch) pats, rhs))

  -- A call of a case block is read as the block's own clauses, its
  -- arguments' calls first; any other call is the call, made once its
  -- changes are compared, then its arguments' calls.
  findSCcall : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto lr : Ref LetsRead (SortedSet (Nat, Guardedness))} ->
               Defs -> Env Term vars -> (inner : Nat) -> Guardedness ->
               List (Term vars) ->
               FC -> Name -> List (Term vars) ->
               SnocList SCCall -> Core (SnocList SCCall)
  findSCcall defs env inner g pats fc fn_in args found
      = do fn <- getFullName fn_in
           logC "totality.termination.sizechange" 10 $ do pure $ "Looking under " ++ show !(toFullNames fn)
           aSmaller <- resolved (gamma defs) (NS builtinNS (knownUN Kassert_smaller))
           if caseFn fn
              then do afterArgs <- argCalls defs env inner g pats fn args found
                      mps  <- getCasePats defs fn pats (map (unfoldLets env inner (comparedDepth pats)) args)
                      foldlC (\acc, alt => findInCase defs g alt acc) afterArgs (fromMaybe [] mps)
              else do changes <- traverse (mkChange defs env inner aSmaller pats) args
                      let entries = fromListList ([resultChange g] :: map (Unknown ::) changes)
                      argCalls defs env inner g pats fn args (found :< MkSCCall fn entries fc)

  -- The calls of a call's arguments, after `found`. An argument asked for no
  -- more than the call is stands where it stands, any other anywhere: read so
  -- first, since most make no call that this matters to.
  argCalls : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto lr : Ref LetsRead (SortedSet (Nat, Guardedness))} ->
             Defs -> Env Term vars -> (inner : Nat) -> Guardedness ->
             List (Term vars) -> Name -> List (Term vars) ->
             SnocList SCCall -> Core (SnocList SCCall)
  argCalls defs env inner g pats cn args found
      = foldlC argCall found (zip [0 .. length args] args)
    where
      argCall : SnocList SCCall -> (Nat, Term vars) -> Core (SnocList SCCall)
      argCall acc (i, arg)
          = if g == Unguarded then findSC defs env inner Unguarded pats arg acc else do
               before <- get LetsRead
               met <- findSC defs env inner Unguarded pats arg [<]
               True <- (if g == Unguarded || null met
                          then pure False
                          else do asked <- newRef Asking (the (List (Name, Nat)) [])
                                  asksNoMore defs cn i)
                 | False => pure (acc ++ met)
               put LetsRead before
               findSC defs env inner (inside g) pats arg acc

  findInCase : {auto c : Ref Ctxt Defs} ->
               Defs -> Guardedness ->
               (vs ** (Env Term vs, List (Term vs), Term vs)) ->
               SnocList SCCall -> Core (SnocList SCCall)
  findInCase defs g (_ ** (env, pats, tm)) found
     = do logC "totality" 10 $
                   do ps <- traverse toFullNames pats
                      pure ("Looking in case args " ++ show ps)
          logTermNF "totality" 10 "        =" env tm
          -- a literal is its value, as a pattern holds it
          rhs <- settleLiterals env !(normaliseOpts tcOnly defs env tm)
          lr <- newRef LetsRead SortedSet.empty
          findSC defs env 0 g pats (delazy defs rhs) found

findCalls : {auto c : Ref Ctxt Defs} ->
            Defs -> SnocList SCCall -> (vars ** (Env Term vars, Term vars, Term vars)) ->
            Core (SnocList SCCall)
findCalls defs found (_ ** (env, lhs, rhs))
   = findInCase defs Toplevel (_ ** (env, getArgs (delazy defs lhs), rhs)) found

||| Each call once, the first of those `==` makes one (its callee and its
||| changes), in their order: the pairs met so far are an ordered set, so
||| each call is looked up once, by its callee and its changes.
distinctCalls : List SCCall -> List SCCall
distinctCalls = go empty
  where
    go : SortedSet (Name, Matrix SizeChange) -> List SCCall -> List SCCall
    go seen [] = []
    go seen (call :: calls)
        = let key = (fnCall call, fnArgs call) in
              if contains key seen
                 then go seen calls
                 else call :: go (insert key seen) calls

||| The calls a function's clauses make, found where they are checked: a
||| function read from a file has its size changes from there.
export
calculateSizeChange : {auto c : Ref Ctxt Defs} ->
                      Name -> List Clause -> Core (List SCCall)
calculateSizeChange n clauses
    = do logC "totality.termination.sizechange" 5 $ do pure $ "Calculating Size Change: " ++ show !(toFullNames n)
         defs <- get Ctxt
         found <- foldlC (findCalls defs) [<] (map clauseSides clauses)
         pure $ distinctCalls (found <>> [])
