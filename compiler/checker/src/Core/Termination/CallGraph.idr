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

import Libraries.Data.NatSet
import Libraries.Data.SparseMatrix

import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String

%default covering

-- Whether a normal form mentions one of the `own` innermost variables, or a
-- name of a kind that is `picked`.
mentions : {default (const False) picked : NameType -> Bool} -> (own : Nat) -> Term vars -> Bool
mentions own (Local _ _ idx _) = idx < own
mentions own (Ref _ nt _) = picked nt
mentions own (Meta _ _ _ args) = any (mentions {picked} own) args
mentions own (Bind _ _ b sc) = any (mentions {picked} own) b || mentions {picked} (S own) sc
mentions own (App _ f a) = mentions {picked} own f || mentions {picked} own a
mentions own (As _ _ _ tm) = mentions {picked} own tm
mentions own (Erased _ (Dotted tm)) = mentions {picked} own tm
mentions own (TDelayed _ _ ty) = mentions {picked} own ty
mentions own (TDelay _ _ ty tm) = mentions {picked} own ty || mentions {picked} own tm
mentions own (TForce _ _ tm) = mentions {picked} own tm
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
data Step = Undotted | AsPattern | AsTerm | Solution Int | Argument Nat

stepOrder : Step -> Step -> Ordering
stepOrder (Solution i) (Solution j) = compare i j
stepOrder (Argument i) (Argument j) = compare i j
stepOrder x y = compare (kind x) (kind y)
  where
    kind : Step -> Nat
    kind Undotted = 0
    kind AsPattern = 1
    kind AsTerm = 2
    kind (Solution _) = 3
    kind (Argument _) = 4

Eq Step where
  x == y = stepOrder x y == EQ

Ord Step where
  compare = stepOrder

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

-- The label of the set of the normal form's variables that have been read, by
-- the binder's place among the normal form's binders and the guardedness it was
-- read at: a `let`'s value is read once at each guardedness its variable is
-- used at, however often it is used (`findSC`).
data LetsRead : Type where

-- Remove every Delay and Force of a Lazy type, so that each one left guards
-- a coinductive call. The type itself stays, since a function may match on
-- it: `foo (Lazy T) (Delay x)` and `foo T x` need not be equal.
delazy : {0 vars : Scope} -> Term vars -> Term vars
delazy tm = fromMaybe tm (mapTermOpt step tm)
  where
    step : {0 outer : Scope} -> SizeOf outer -> Term (outer ++ vars) -> Maybe (Term (outer ++ vars))
    step _ (TDelay _ (MkDelaying LInf _) _ _) = Nothing
    step _ (TDelay _ _ _ t) = Just (delazy t)
    step _ (TForce _ LInf _) = Nothing
    step _ (TForce _ _ t) = Just (delazy t)
    step _ (Bind fc x (Let lfc _ val@(TDelay {}) ty) sc)
        = Just (Bind fc x (Let lfc erased (delazy val) (delazy ty)) (delazy sc))
    step _ _ = Nothing

-- The `let`s of the normal form the graph is read off, which shares each
-- `let`'s value: it reads it back once, at the `let`, and refers to it by the
-- variable. `inner` counts the normal form's own binders in scope: a `let` of
-- the clause's environment, past them, stays the variable the normal form
-- leaves it.
record Lets (vars : Scope) where
  constructor MkLets
  env : Env Term vars
  inner : Nat

-- A term with the values of the `let`s put in at its head: where a part is
-- read, not wherever a variable is named, as a case block names all in scope.
-- A `let` inside the term is moved into the head's arguments, not through them.
shown : Lets vars -> Term vars -> Term vars
shown lets tm = fromMaybe tm (changed tm)
  where
    changed : Term vars -> Maybe (Term vars)
    changed (Local _ _ idx p) =
      if idx >= lets.inner then Nothing else do
        val <- letValueAt p lets.env
        Just (shown lets val)
    changed (App fc f a) = case changed f of
      Nothing => Nothing
      Just g => Just (App fc g a)
    changed (Bind fc x b@(Let _ _ v _) sc) =
      Just (within (shown (MkLets (b :: lets.env) (S lets.inner)) sc))
      where
        within : Term (x :: vars) -> Term vars
        within (App afc f a) = App afc (within f) (Bind fc x b a)
        within (Meta mfc n i args) = Meta mfc n i (map (Bind fc x b) args)
        within (As afc s n t) = As afc s (subst v n) (Bind fc x b t)
        within (Erased efc (Dotted t)) = Erased efc (Dotted (Bind fc x b t))
        within (TDelayed dfc r t) = TDelayed dfc r (Bind fc x b t)
        within (TDelay dfc r ty t) = TDelay dfc r (Bind fc x b ty) (Bind fc x b t)
        within (TForce dfc r t) = TForce dfc r (Bind fc x b t)
        within t = subst v t
    changed _ = Nothing

-- A shown term with its number too, if it is a closed natural's literal. Only
-- one argument is looked into: a chain of calls is read a call at a time.
numbered : Lets vars -> Term vars -> Term vars
numbered lets (App fc f@(Ref _ Func _) a) = App fc f (shown lets a)
numbered lets tm = tm

-- A dot's contents and the arguments of a case block are terms. Only a
-- pattern licenses taking either side of an alias as evidence of a match.
data Reading = ByPattern | ByTerm
0 HeadReader : Type
HeadReader = {0 vs : Scope} -> Reading -> Lets vs -> Term vs -> Term vs

-- An application is already exposed. Reading its spine again at each
-- comparison would turn a single walk down the function into a quadratic one.
expose : HeadReader
expose _ _ t@(App {}) = t
expose ByTerm lets t = shown lets t
expose ByPattern lets t = case shown lets t of
  As _ _ _ p => expose ByPattern lets p
  u => u

-- Recurse on the pattern, reading just the corresponding RHS node. Each
-- binder field supplies its own demand, even when its type is a single name.
mutual
  total
  sizeEqPi : {auto 0 cv : CompatibleVars vs ws} -> HeadReader -> Reading -> Lets vs ->
             PiInfo (Term vs) -> PiInfo (Term ws) -> Bool
  sizeEqPi r m l (DefImplicit t) (DefImplicit u) = sizeEq r m l t u
  sizeEqPi _ _ _ p q = eqPiInfoBy (\_, _ => False) p q

  total
  sizeEqBinder : {auto 0 cv : CompatibleVars vs ws} -> HeadReader -> Reading -> Lets vs ->
                 Binder (Term vs) -> Binder (Term ws) -> Bool
  sizeEqBinder r m l (Lam _ c p t) (Lam _ d q u) = c == d && sizeEqPi r m l p q && sizeEq r m l t u
  sizeEqBinder r m l (Pi _ c p t) (Pi _ d q u) = c == d && sizeEqPi r m l p q && sizeEq r m l t u
  sizeEqBinder r m l (PVar _ c p t) (PVar _ d q u) = c == d && sizeEqPi r m l p q && sizeEq r m l t u
  sizeEqBinder r m l (Let _ c a t) (Let _ d b u) = c == d && sizeEq r m l a b && sizeEq r m l t u
  sizeEqBinder r m l (PLet _ c a t) (PLet _ d b u) = c == d && sizeEq r m l a b && sizeEq r m l t u
  sizeEqBinder r m l (PVTy _ c t) (PVTy _ d u) = c == d && sizeEq r m l t u
  sizeEqBinder _ _ _ _ _ = False

  total
  sizeEqTerms : {auto 0 cv : CompatibleVars vs ws} -> HeadReader -> Reading -> Lets vs ->
                List (Term vs) -> List (Term ws) -> Bool
  sizeEqTerms r m l (t :: ts) (u :: us) = sizeEq r m l t u && sizeEqTerms r m l ts us
  sizeEqTerms _ _ _ [] [] = True
  sizeEqTerms _ _ _ _ _ = False

  total
  sizeEq : {auto 0 cv : CompatibleVars vs ws} -> HeadReader -> Reading -> Lets vs ->
           Term vs -> Term ws -> Bool
  sizeEq r m l t u = sameHead r m l (r m l t) u

  total
  sameHead : {auto 0 cv : CompatibleVars vs ws} -> HeadReader -> Reading -> Lets vs ->
             Term vs -> Term ws -> Bool
  sameHead r ByPattern l t (As _ _ a p) = sizeEq r ByPattern l t a || sizeEq r ByPattern l t p
  sameHead r ByPattern l t (Erased _ (Dotted u)) = sizeEq r ByTerm l t u
  sameHead _ ByPattern _ _ (Erased {}) = False
  sameHead r ByTerm l (As _ _ a t) (As _ _ b u) = sizeEq r ByTerm l a b && sizeEq r ByTerm l t u
  sameHead r ByTerm l (Erased _ (Dotted t)) (Erased _ (Dotted u)) = sizeEq r ByTerm l t u
  sameHead r m l (Meta _ _ i ts) (Meta _ _ j us) = i == j && sizeEqTerms r m l ts us
  sameHead r m l (Bind _ _ b t) (Bind _ _ c u)
      = sizeEqBinder r m l b c && sizeEq r m (MkLets (b :: l.env) (S l.inner)) t u
  sameHead r m l (App _ f a) (App _ g b) = sizeEq r m l f g && sizeEq r m l a b
  sameHead r m l (TDelayed _ d t) (TDelayed _ e u) = d == e && sizeEq r m l t u
  sameHead r m l (TDelay _ d a t) (TDelay _ e b u)
      = d.reason == e.reason && sizeEq r m l a b && sizeEq r m l t u
  sameHead r m l (TForce _ _ t) (TForce _ _ u) = sizeEq r m l t u
  sameHead _ _ _ t u = eqTerm t u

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
                  Just (PMDef _ args body) => walkTree body $ \leaf, tree =>
                    if i < length args then inTree defs leaf (== i) tree else do
                        -- `f x = g a` gives an argument past its own to `g`.
                        let STerm _ x = tree | _ => pure False
                        tm <- leafTerm leaf x
                        let (Ref _ _ g, given) = getFnArgs tm | _ => pure False
                        asksNoMore defs g (length given + minus i (length args))
                  _ => pure False

  -- The same of the variables `mine` in what a match goes on to. Matching past
  -- a Delay forces it, and an arrow taken apart gives its left side.
  inTree : {vs : _} -> {auto c : Ref Ctxt Defs} -> {auto asked : Ref Asking (List (Name, Nat))} ->
           {0 t : Scoped} -> Defs -> Leaves t -> (mine : Nat -> Bool) -> CaseTree' t vs -> Core Bool
  inTree {vs} defs leaf mine (Case idx _ _ alts) = allM inAlt alts
    where
      binding : Nat -> Bool -> Nat -> Bool
      binding k new j = if j < k then new else mine (minus j k)

      inAlt : CaseAlt' t vs -> Core Bool
      inAlt (ConCase n _ args sc)
          = if mine idx && n == knownUN KArrow then pure False
               else inTree defs leaf (binding (length args) (mine idx)) sc
      inAlt (DelayCase _ _ sc) = if mine idx then pure False else inTree defs leaf (binding 2 False) sc
      inAlt (ConstCase _ sc) = inTree defs leaf mine sc
      inAlt (DefaultCase sc) = inTree defs leaf mine sc
  inTree {vs} defs leaf mine (STerm _ x) = do
    let tm = Builtin.replace {p = Term} (appendNilRightNeutral vs) !(leafTerm leaf x)
    rhs <- normaliseOpts tcOnly defs (mkEnv (getLoc tm) vs) tm
    inTerm defs mine (Just 0) (delazy rhs)
  inTree _ _ _ _ = pure True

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
  inTerm defs mine over (As _ _ _ tm) = inTerm defs mine over tm
  inTerm defs mine over (Erased _ (Dotted tm)) = inTerm defs mine over tm
  inTerm defs mine over (TDelay _ _ _ tm) = inTerm defs mine (S <$> over) tm
  inTerm defs mine over (TDelayed _ r ty) = inTerm defs mine (if r == LInf then S <$> over else over) ty
  inTerm defs mine over (TForce _ _ tm)
      = inTerm defs mine (case over of { Just (S k) => Just k; _ => Nothing }) tm
  inTerm defs mine over (Local _ _ i _) = pure (isJust over || not (mine i))
  inTerm defs mine over (Meta _ _ _ args) = allM (inTerm defs mine Nothing) args
  inTerm {vs} defs mine over tm@(App {})
      = do let (fn, args) = getFnArgs tm
           True <- inTerm defs mine over fn | False => pure False
           inArgs fn 0 args
    where
      inArgs : Term vs -> Nat -> List (Term vs) -> Core Bool
      inArgs _ _ [] = pure True
      inArgs fn i (arg :: rest)
          = do False <- inTerm defs mine Nothing arg | True => inArgs fn (S i) rest
               let (Ref _ _ n, True) = (fn, isJust over) | _ => pure False
               True <- asksNoMore defs n i | False => pure False
               True <- inTerm defs mine over arg | False => pure False
               inArgs fn (S i) rest
  inTerm _ _ _ _ = pure True

CaseInput : Type
CaseInput = (vs : Scope ** (Env Term vs, List (Term vs), Term vs))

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
  -- there, and again where its variable is used at another guardedness; not so
  -- a function, nor a value of quantity 0. A function that waits for arguments
  -- runs only those it has.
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
      atBinder (Let _ _ (Bind _ _ (Lam {}) _) ty)
          = findSC defs env inner Unguarded pats ty found
      atBinder (Let _ c val ty)
          = do foundTy <- findSC defs env inner Unguarded pats ty found
               if isErased c then pure foundTy else
                 do let (fn, args) = getFnArgs val
                    waits <- takesMore fn (length args)
                    met <- if waits then foldlC (\acc, arg => findSC defs env inner Unguarded pats arg acc) foundTy args
                                    else findSC defs env inner g pats val foundTy
                    update LetsRead ((if waits then id else SortedSet.insert (inner, g)) . below inner)
                    pure met
      atBinder b = foldlC (\acc, ty => findSC defs env inner Unguarded pats ty acc) found b
  -- The totality normal form retains aliases and dots. As in reference
  -- collection the value, not its alias, carries the occurrence.
  findSC defs env inner g pats (As _ _ _ tm) found = findSC defs env inner g pats tm found
  findSC defs env inner g pats (Erased _ (Dotted tm)) found = findSC defs env inner g pats tm found
  -- If we're Guarded and find a Delay, continue with the argument as InDelay
  findSC defs env inner g pats (TDelay _ _ ty tm) found
      = do foundTy <- findSC defs env inner Unguarded pats ty found
           findSC defs env inner (if g == Guarded then InDelay else g) pats tm foundTy
  findSC defs env inner g pats (TForce _ _ tm) found
      = findSC defs env inner Unguarded pats tm found
  -- A type under Inf is to a type what a value under Delay is to a value
  findSC defs env inner g pats (TDelayed _ r ty) found
      = findSC defs env inner (if r == LInf && g == Guarded then InDelay else g) pats ty found
  -- A variable a `let` of the normal form binds stands for its value: the calls
  -- its value makes, read once at each guardedness it is used at, so only the
  -- first use looks for the binder. The normal form refers to a shared value
  -- only where it stands unapplied. Any other variable makes no call.
  findSC defs env inner g pats (Local _ _ idx p) found
      = do let key = (minus inner (S idx), g)
           False <- pure (idx >= inner || contains key !(get LetsRead)) | True => pure found
           update LetsRead (SortedSet.insert key)
           let Just val = letValueAt p env | Nothing => pure found
           findSC defs env inner g pats val found
  findSC defs env inner g pats tm found
      = do let (fn, args) = getFnArgs tm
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

  -- Whether a term is a pattern's.
  equal : {auto lets : Lets vars} -> Term vars -> Term vars -> Bool
  equal s t = sizeEq expose ByPattern lets s t

  -- `writtenCount` of a term whose successors may be `let`s' values.
  counted : {auto lets : Lets vars} -> NaturalMaker -> Term vars -> Maybe Integer
  counted m s = case shown lets s of
    App _ (Ref _ (DataCon _ _) n) a => if n == m.succ then (+ 1) <$> counted m a else Nothing
    t => writtenCount m (numbered lets t)

  -- Where a comparison stands: the steps from the term checked (the RHS)
  -- to the subterm compared, and from the argument it might be smaller
  -- than (the LHS) to its subterm, innermost first. The steps name the
  -- subterms, and a comparison is a function of the two, so each pair is
  -- compared once: the comparisons that descend the argument alone and
  -- those that descend both in step reach the same pair along every
  -- interleaving of the two, exponentially many in the depth of a
  -- constructor matched on both sides, and remembering each pair bounds
  -- the work by the product of the two terms' sizes.

  -- Compare the RHS against the LHS at the two recorded paths.
  sizeCompare : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto lets : Lets vars} ->
                {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                (rhsAt, lhsAt : List Step) -> Term vars -> Term vars -> Core SizeChange

  compareNew : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto lets : Lets vars} ->
               {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
               (rhsAt, lhsAt : List Step) -> Term vars -> Term vars -> Core SizeChange
  compareSpines : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto lets : Lets vars} ->
                  {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                  (rhsAt, lhsAt : List Step) -> Term vars -> Term vars -> Core SizeChange
  sizeCompareProdConArgs : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto lets : Lets vars} ->
                           {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                           (rhsAt, lhsAt : List Step) -> Nat ->
                           List (Term vars) -> List (Term vars) -> Core SizeChange

  sizeCompare rhsAt lhsAt s t
      = case lookup (rhsAt, lhsAt) !(get SizeMemo) of
             Just c => pure c
             Nothing => do c <- compareNew rhsAt lhsAt (shown lets s) t
                           update SizeMemo (insert (rhsAt, lhsAt) c)
                           pure c

  compareNew rs ls s (Erased _ (Dotted t)) = sizeCompare rs (Undotted :: ls) s t
  compareNew rs ls (Erased _ (Dotted s)) t = sizeCompare (Undotted :: rs) ls s t
  compareNew rs ls _ (Erased {}) = pure Unknown -- incomparable!
  -- for an as pattern, it's smaller if it's smaller than either part
  compareNew rs ls s (As _ _ p t)
      = pure $ !(sizeCompare rs (AsPattern :: ls) s p) `max` !(sizeCompare rs (AsTerm :: ls) s t)
  compareNew rs ls (As _ _ p s) t
      = pure $ !(sizeCompare (AsPattern :: rs) ls p t) `max` !(sizeCompare (AsTerm :: rs) ls s t)
  -- if they're both metas, let sizeEq check if they're the same
  compareNew rs ls s@(Meta {}) t@(Meta {}) = pure (if equal s t then Same else Unknown)
  -- otherwise try to expand RHS meta
  compareNew rs ls s@(Meta _ _ i args) t = do
    let False = Solution i `elem` rs | True => pure Unknown
    Just gdef <- lookupCtxtExact (Resolved i) (gamma defs) | _ => pure Unknown
    Just tm <- metaSolution (definition gdef) | _ => pure Unknown
    sizeCompare (Solution i :: rs) ls (expandMeta (getLoc s) tm args) t

  -- Against a closed natural's literal, only a closed natural is smaller
  -- or the same, by its count, read at once (`literalCountIn`,
  -- `writtenCount`): a literal holds no variable, and presented a
  -- successor at a time it would cost its count. Otherwise each side is
  -- read by its constructors: a closed natural's literal as its
  -- outermost constructor over its predecessor (`presentedTerm`).
  compareNew rs ls s t
     = case !(literalCountIn defs t) of
         Just (m, k) => pure (case counted m s of
                                Just j => if j < k then Smaller else if j == k then Same else Unknown
                                Nothing => Unknown)
         Nothing => do
           s <- presentedTerm defs (numbered lets s)
           t <- presentedTerm defs t
           compareSpines rs ls s t

  sizeCompareProdConArgs _ _ _ [] [] = pure Same
  sizeCompareProdConArgs rs ls i (x :: xs) (y :: ys) =
    case !(sizeCompare (Argument i :: rs) (Argument i :: ls) x y) of
      Unknown => pure Unknown
      t => (t <+>) <$> sizeCompareProdConArgs rs ls (S i) xs ys
  sizeCompareProdConArgs _ _ _ _ _ = pure Unknown

  -- Unwind each application once. A type constructor never establishes
  -- strict descent. A data constructor can, by a child or the whole product.
  compareSpines rs ls s t = do
    let (f, xs) = getFnArgs s
    case f of
         Meta _ _ i margs =>
           if Solution i `elem` rs
              then pure Unknown
              else do
                Just gdef <- lookupCtxtExact (Resolved i) (gamma defs) | _ => compareRest f xs
                Just tm <- metaSolution (definition gdef) | _ => compareRest f xs
                sizeCompare (Solution i :: rs) ls (expandMeta (getLoc s) tm (margs ++ xs)) t
         _ => compareRest f xs
    where
      throughChild : Nat -> List (Term vars) -> Core Bool
      throughChild _ [] = pure False
      throughChild i (y :: ys) = case !(sizeCompare rs (Argument i :: ls) s y) of
        Unknown => throughChild (S i) ys
        _ => pure True

      byConstructor : Term vars -> Term vars -> List (Term vars) -> List (Term vars) -> Core SizeChange
      byConstructor (Ref _ (TyCon {}) n) (Ref _ (TyCon {}) m) xs ys =
        if n /= m then pure Unknown else do
          Unknown <- sizeCompareProdConArgs rs ls 0 xs ys | _ => pure Same
          pure Unknown
      byConstructor f (Ref _ (DataCon {}) n) xs ys =
        if !(throughChild 0 ys) then pure Smaller else case f of
          Ref _ (DataCon {}) m =>
            if n /= m || length xs /= length ys then pure Unknown else do
              Smaller <- sizeCompareProdConArgs rs ls 0 xs ys | _ => pure Unknown
              pure Smaller
          _ => pure Unknown
      byConstructor _ _ _ _ = pure Unknown

      checkArgs : List (Term vars) -> List (Term vars) -> Core SizeChange
      checkArgs Nil Nil = pure Same
      checkArgs rest Nil = case t of
          Local _ _ idx p => do ty <- normalise defs lets.env !(getTerm (gnfLocal p lets.env))
                                pure $ if !(noLarger defs 0 ty rest) then Same else Unknown
          _ => pure Unknown
      checkArgs (s :: ss) (t :: ts) = if equal s t then checkArgs ss ts else pure Unknown
      checkArgs _ (t :: ts) = pure Unknown

      compareRest : Term vars -> List (Term vars) -> Core SizeChange
      compareRest f xs = do
        let (g, ys) = getFnArgs t
        case !(byConstructor f g xs ys) of
          Unknown => if equal f g then checkArgs xs ys else pure Unknown
          change => pure change

  -- Compares a term with an argument it might be smaller than, each pair
  -- of their subterms once.
  compareRoot : {auto c : Ref Ctxt Defs} -> {auto defs : Defs} -> {auto lets : Lets vars} ->
                Term vars -> Term vars -> Core SizeChange
  compareRoot s t
      = do memo <- newRef SizeMemo empty
           sizeCompare [] [] s t

  -- Only a saturated assert_smaller changes the comparison. There is no
  -- need to collect an argument list to recognise those four applications.
  mkChange : {auto c : Ref Ctxt Defs} -> Defs -> Lets vars -> Name ->
             List (Term vars) -> Term vars -> Core (List SizeChange)
  mkChange defs lets aSmaller pats raw = case shown lets raw of
    arg@(App _ (App _ (App _ (App _ (Ref _ _ fn) _) _) s) _) =>
      if fn /= aSmaller then traverse (compareRoot arg) pats else
        for pats $ \p => case !(compareRoot s p) of
          Unknown => compareRoot arg p
          _ => pure Smaller
    arg => traverse (compareRoot arg) pats

  -- A case block contributes its clauses directly. Missing clauses must
  -- never be mistaken for a checked block with no reachable calls.
  getCasePats : {auto c : Ref Ctxt Defs} -> {vars : _} -> Defs -> Lets vars ->
                FC -> Name -> List (Term vars) -> List (Term vars) -> Core (List CaseInput)
  getCasePats {vars} defs lets fc n pats args
      = do Just (PMDef _ _ body) <- lookupDefExact n (gamma defs)
             | _ => throw (GenericMsg fc ("Missing case definition for " ++ show n))
           let Just pdefs = clausesOf body
             | Nothing => throw (GenericMsg fc ("No clauses are stored of " ++ show n))
           log "totality" 20 $
             unwords ["Looking at the", show (length pdefs), "cases of", show  n]
           let actuals = map (shown lets) args
           let pdefs' = map (matchArgs actuals) pdefs
           logC "totality" 20 $ do
              old <- for pdefs $ \ (_ ** (_, lhs, rhs)) =>
                       pure $ "    " ++ show !(toFullNames lhs) ++ " => " ++ show !(toFullNames rhs)
              new <- for pdefs' $ \ (_ ** (_, lhs, rhs)) =>
                       pure $ "    " ++ show !(traverse toFullNames lhs) ++ " => " ++ show !(toFullNames rhs)
              pure $ unlines $ "Updated" :: old ++ "  to:" :: new
           pure pdefs'

    where
      updateRHS : {vs, vs' : _} -> Lets vs ->
                  List (Term vs, Term vs') -> Term vs -> Term vs'
      updateRHS {vs} {vs'} lets ms tm
          = case lookupTm tm ms of
                 Nothing => urhs tm
                 Just t => t
        where
          urhs : Term vs -> Term vs'
          urhs (Local fc _ _ _) = Erased fc Placeholder
          urhs (Ref fc nt n) = Ref fc nt n
          urhs (Meta fc m i margs) = Meta fc m i (map (updateRHS lets ms) margs)
          urhs (App fc f a) = App fc (updateRHS lets ms f) (updateRHS lets ms a)
          urhs (As fc s a p) = As fc s (updateRHS lets ms a) (updateRHS lets ms p)
          urhs (TDelayed fc r ty) = TDelayed fc r (updateRHS lets ms ty)
          urhs (TDelay fc r ty tm) = TDelay fc r (updateRHS lets ms ty) (updateRHS lets ms tm)
          urhs (TForce fc r tm) = TForce fc r (updateRHS lets ms tm)
          urhs (Bind fc x b sc)
              = Bind fc x (map (updateRHS lets ms) b)
                  (updateRHS (MkLets (b :: lets.env) (S lets.inner)) (map (\vt => (weaken (fst vt), weaken (snd vt))) ms) sc)
          urhs (PrimVal fc c) = PrimVal fc c
          urhs (Erased fc why) = Erased fc (map (updateRHS lets ms) why)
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
              = if sizeEq expose ByTerm lets p tm then Just v else
                   case lookupTm tm [(tm', v)] of
                        Just found => Just $ As fc s (urhs p) found
                        Nothing => lookupTm tm tms
          lookupTm tm ((tm', v) :: tms)
              = if sizeEq expose ByTerm lets tm' tm
                   then Just v
                   else lookupTm tm tms

      matchArgs : List (Term vars) -> (vs ** (Env Term vs, Term vs, Term vs)) -> CaseInput
      matchArgs actuals (_ ** (env', lhs, rhs))
         = let patMatch = reverse (zip actuals (getArgs (delazy lhs))) in
               (_ ** (env', map (updateRHS lets patMatch) pats, rhs))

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
           if caseFn fn
              then do afterArgs <- argCalls defs env inner g pats fn args found
                      alts <- getCasePats defs (MkLets env inner) fc fn pats args
                      foldlC (\acc, alt => findInCase defs g alt acc) afterArgs alts
              else do aSmaller <- resolved (gamma defs) (NS builtinNS (knownUN Kassert_smaller))
                      changes <- traverse (mkChange defs (MkLets env inner) aSmaller pats) args
                      let entries = fromListList ([resultChange g] :: map (Unknown ::) changes)
                      argCalls defs env inner g pats fn args (found :< MkSCCall fn entries fc)

  -- The calls of a call's arguments, after `found`. An argument asked for no
  -- more than the call is stands where it stands, any other anywhere. It is
  -- asked about only if it may make a call, and before it is walked: in a chain
  -- of calls, each walked again for its place walks all inside it again.
  argCalls : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto lr : Ref LetsRead (SortedSet (Nat, Guardedness))} ->
             Defs -> Env Term vars -> (inner : Nat) -> Guardedness ->
             List (Term vars) -> Name -> List (Term vars) ->
             SnocList SCCall -> Core (SnocList SCCall)
  argCalls defs env inner g pats cn args found = walk 0 args found
    where
      isFunc : NameType -> Bool
      isFunc Func = True
      isFunc _ = False

      walk : Nat -> List (Term vars) -> SnocList SCCall -> Core (SnocList SCCall)
      walk _ [] acc = pure acc
      walk i (arg :: rest) acc = do
        next <- if g == Unguarded then findSC defs env inner Unguarded pats arg acc
                else if not (mentions {picked = isFunc} inner arg) then pure acc
                else do asked <- newRef Asking (the (List (Name, Nat)) [])
                        stands <- asksNoMore defs cn i
                        findSC defs env inner (if stands then inside g else Unguarded) pats arg acc
        walk (S i) rest next

  findInCase : {auto c : Ref Ctxt Defs} -> Defs -> Guardedness -> CaseInput ->
               SnocList SCCall -> Core (SnocList SCCall)
  findInCase defs g (_ ** (env, pats, tm)) found
     = do logC "totality" 10 $
                   do ps <- traverse toFullNames pats
                      pure ("Looking in case args " ++ show ps)
          logTermNF "totality" 10 "        =" env tm
          -- a literal is its value, as a pattern holds it: settled before the
          -- normal form copies it, and after for those that unfolding brings
          rhs <- settleLiterals env !(normaliseOpts tcOnly defs env !(settleLiterals env tm))
          lr <- newRef LetsRead SortedSet.empty
          findSC defs env 0 g pats (delazy rhs) found

findCalls : {auto c : Ref Ctxt Defs} ->
            Defs -> SnocList SCCall -> (vars ** (Env Term vars, Term vars, Term vars)) ->
            Core (SnocList SCCall)
findCalls defs found (_ ** (env, lhs, rhs))
   = findInCase defs Toplevel (_ ** (env, getArgs (delazy lhs), rhs)) found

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
