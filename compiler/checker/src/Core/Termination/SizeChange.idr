-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Termination.SizeChange

import Core.Context.Log

import Core.Termination.References

import Libraries.Data.NameMap

import Libraries.Data.SparseMatrix

import Control.WellFounded

import Data.Fin
import Data.List
import Data.List.Elem
import Data.List1
import Data.SortedMap
import Data.Vect

import Decidable.Equality

import Libraries.Data.List.Finite

%default covering

-- Based on:
-- The Size-Change Principle for Termination
-- by Chin Soon Lee, Neil D. Jones, Amir M. Ben-Amram
-- https://doi.org/10.1145/360204.360210

------------------------------------------------------------------------
-- Basic types

||| A change in (g y₀ ⋯ yₙ) with respect to (f x₀ ⋯ xₙ) is
||| for argument yᵢ in g and xⱼ in f:
|||   Smaller        if yᵢ < xⱼ
|||   Equal          if yᵢ <= xⱼ
|||   Unknown        if yᵢ is not related to xⱼ
Change : {- f g -} Type
Change = Libraries.Data.SparseMatrix.Matrix SizeChange

||| A sequence in the call graph lists the source location of the successive
||| calls and the name of each of the functions being called
public export
CallSeq : {- f g -} Type
CallSeq = List (FC, Name)

||| How the path of a walk was made: one call, or the paths of two walks
||| joined, the first's calls then the second's. Joining two walks makes one
||| step of a path, which shares the two it is made of; listing the calls
||| copies them, and a search joins paths of paths, whose calls can double
||| at each step. Only the loop a failed check reports has its calls listed.
export
data CallPath {- f g -} = Call FC Name | Then CallPath CallPath

||| The calls of a path, in order.
export
callSeq : CallPath {- f g -} -> CallSeq {- f g -}
callSeq p = go p []
  where
    go : CallPath -> CallSeq -> CallSeq
    go (Call l g) seq = (l, g) :: seq
    go (Then p1 p2) seq = go p1 (go p2 seq)

||| What a search finds of the loops through a function: each decreases
||| some argument every time round, or this one, by the calls it makes from
||| the function, goes round for ever without decreasing any.
public export
data Loops = Decreasing | Endless CallPath

||| The calls a check has found, each from a caller to a callee with its
||| graph, once, with the place it is made.
Work : Type
Work = SortedMap (Name, Name, Change) FC

------------------------------------------------------------------------
-- The calls a check reaches

-- find (potential) chain of calls to given function (inclusive)
prefixCallSeq : NameMap (FC, Name) -> (g : Name) -> {- Exists \ f => -} CallSeq {- f g -}
prefixCallSeq pred g = go g []
  where
    go : Name -> CallSeq -> CallSeq
    go g seq
        = let Just (l, f) = lookup g pred
             | Nothing => seq in
          if f == g then -- we've reached the entry point!
            seq
          else
            go f ((l, g) :: seq)

||| Steps in a call sequence leading to a loop are also problematic
setPrefixTerminating : {auto c : Ref Ctxt Defs} ->
                       CallSeq -> Name -> Core ()
setPrefixTerminating [] g = pure ()
setPrefixTerminating (_ :: []) g = pure ()
setPrefixTerminating ((l, f) :: p) g
    = do setReachedTerminating l f (NotTerminating (BadPath p g))
         setPrefixTerminating p g

addFunctions : {auto c : Ref Ctxt Defs} ->
              List GlobalDef -> -- functions we're adding
              NameMap (FC, Name) -> -- functions we've already seen (and their predecessor)
              Work ->
              Core (Either Terminating (Work, NameMap (FC, Name)))
addFunctions [] pred work
    = pure $ Right (work, pred)
addFunctions (d1 :: ds) pred work
    = do calls <- foldlC resolveCall [] d1.sizeChange
         let Nothing = find isNonTerminating calls
            | Just (d2, l, _) =>
              do let g = d2.fullname
                 let init = prefixCallSeq pred d1.fullname ++ [(l, g)]
                 setPrefixTerminating init g
                 pure $ Left (NotTerminating (BadPath init g))
         let (ds, pred, work) = foldl addCall (ds, pred, work) (filter isUnchecked calls)
         addFunctions ds pred work
  where
    -- A call is to a definition, a function, a constructor or a case block,
    -- and the context and the modules its imports reach hold every one a
    -- loaded definition calls: a call to a name neither holds is a context
    -- out of step with its TTCs, and is refused.
    resolveCall : List (GlobalDef, FC, Change) ->
                  SCCall ->
                  Core (List (GlobalDef, FC, Change))
    resolveCall calls (MkSCCall g ch l)
        = do Just d2 <- lookupReached g
                | Nothing => throw (UndefinedName l g)
             pure ((d2, l, ch) :: calls)

    addCall : (List GlobalDef, NameMap (FC, Name), Work) ->
              (GlobalDef, FC, Change) ->
              (List GlobalDef, NameMap (FC, Name), Work)
    addCall (ds, pred, work_in) (d2, l, ch)
        = let work = insert (d1.fullname, d2.fullname, ch) l work_in in
          case lookup d2.fullname pred of
               Just _ =>
                 (ds, pred, work)
               Nothing =>
                 (d2 :: ds, insert d2.fullname (l, d1.fullname) pred, work)

    isNonTerminating : (GlobalDef, _, _) -> Bool
    isNonTerminating (d2, _, _)
        = case d2.totality.isTerminating of
               NotTerminating _ => True
               _ => False

    isUnchecked : (GlobalDef, _, _) -> Bool
    isUnchecked (d2, _, _)
        = case d2.totality.isTerminating of
               Unchecked => True
               _ => False

initWork : {auto c : Ref Ctxt Defs} ->
           GlobalDef -> -- entry
           Core (Either Terminating (Work, NameMap (FC, Name)))
initWork def = addFunctions [def] (insert def.fullname (def.location, def.fullname) empty) empty

------------------------------------------------------------------------
-- Components

||| Tarjan's search for the strongly connected components of the graph of
||| the calls in a work list: each function met gets a number in the order
||| met, and the least number of one still on the stack that it reaches.
record Components where
  constructor MkComponents
  next : Nat
  index : NameMap Nat
  low : NameMap Nat
  stack : List Name
  onStack : NameMap ()
  found : List (List Name)

lowOf : Components -> Name -> Nat
lowOf st v = fromMaybe 0 (lookup v st.low)

||| Pops the component whose first visited function is `v`.
popComponent : Name -> Components -> Components
popComponent v st = go st.stack [] st
  where
    go : List Name -> List Name -> Components -> Components
    go [] members st = { stack := [], found $= (members ::) } st
    go (w :: ws) members st
        = let st' = { onStack $= delete w } st in
          if w == v then { stack := ws, found $= ((w :: members) ::) } st'
                    else go ws (w :: members) st'

mutual
  connect : NameMap (List Name) -> Components -> Name -> Components
  connect calls st v
      = let i = st.next
            st1 = { next $= S, index $= insert v i, low $= insert v i,
                    stack $= (v ::), onStack $= insert v () } st
            st2 = foldl (connectCall calls v) st1 (fromMaybe [] (lookup v calls)) in
        if lowOf st2 v == i then popComponent v st2 else st2

  connectCall : NameMap (List Name) -> Name -> Components -> Name -> Components
  connectCall calls v st w
      = case lookup w st.index of
             Nothing => let st' = connect calls st w in
                        { low $= insert v (min (lowOf st' v) (lowOf st' w)) } st'
             Just j => if isJust (lookup w st.onStack)
                          then { low $= insert v (min (lowOf st v) j) } st
                          else st

||| A strongly connected component of the call graph: its functions, and
||| the calls each makes, in the work list's order.
record Component where
  constructor MkComponent
  members : List Name
  calls : List (Name, SCCall)

||| The components of the graph of a work list's calls. A path from a
||| function back to itself never leaves its component, so the loops of
||| each are searched on its own; a call out of a component is on no loop,
||| and the search drops it.
components : Work -> List Component
components work
    = let out = foldr (\((f, g, ch), l), m => insert f (MkSCCall g ch l :: fromMaybe [] (lookup f m)) m)
                      (the (NameMap (List SCCall)) empty) (sortBy byContent (SortedMap.toList work))
          callees = map (map fnCall) out
          st = foldlNames (\st, v, _ => if isJust (lookup v st.index) then st else connect callees st v)
                          (MkComponents 0 empty empty [] empty []) callees in
      map (\fs => MkComponent fs (fs >>= \f => map (f,) (fromMaybe [] (lookup f out)))) st.found
  where
    -- The calls in the order of their callers' and callees' content, then
    -- of their graphs: the order a function's calls are searched in, and so
    -- which of its loops a failed check reports, the same in every session.
    byContent : ((Name, Name, Change), FC) -> ((Name, Name, Change), FC) -> Ordering
    byContent ((f, g, ch), _) ((f', g', ch'), _)
        = case contentOrder f f' of
               EQ => case contentOrder g g' of
                          EQ => compare ch ch'
                          o => o
               o => o

------------------------------------------------------------------------
-- The loops of a component

||| What a walk says of one argument at its end against one at its start:
||| strictly smaller (`Below`), or no larger (`AtMost`). Of a pair it says
||| nothing of, a graph holds no arc.
data Arc = Below | AtMost

DecEq Arc where
  decEq Below Below = Yes Refl
  decEq AtMost AtMost = Yes Refl
  decEq Below AtMost = No (\case Refl impossible)
  decEq AtMost Below = No (\case Refl impossible)

||| The arc that says more, of two arcs between one pair: along a walk, one
||| strict step makes the whole strict, and of two walks between the same
||| pair, the stronger arc holds; on these two arcs both are this join.
stronger : Arc -> Arc -> Arc
stronger Below _ = Below
stronger AtMost a = a

||| Does `a` say no more than `b`?
atMost : Arc -> Arc -> Bool
atMost AtMost _ = True
atMost Below Below = True
atMost Below AtMost = False

||| The arguments past the one `skip` places on, of `n`.
after : {n : Nat} -> Fin n -> Nat
after {n = S k} FZ = k
after {n = S k} (FS i) = after i

||| The arcs of one argument at a walk's end to the `n` arguments at its
||| start, in order: none, or, past `skip` arguments it says nothing of, an
||| arc to the next, then its arcs to the arguments after that one. So
||| every argument is named at most once and the arcs are in order by
||| construction: a row is its arcs alone, and two rows that say the same
||| are one value.
data Arcs : Nat -> Type where
  None : Arcs n
  Next : (skip : Fin n) -> Arc -> Arcs (after skip) -> Arcs n

||| A row past one more argument it says nothing of.
shiftArcs : Arcs k -> Arcs (S k)
shiftArcs None = None
shiftArcs (Next i a r) = Next (FS i) a r

decEqArcs : (x, y : Arcs n) -> Dec (x = y)
decEqArcs None None = Yes Refl
decEqArcs None (Next _ _ _) = No (\case Refl impossible)
decEqArcs (Next _ _ _) None = No (\case Refl impossible)
decEqArcs (Next i a r) (Next j b s) = case decEq i j of
  No ne => No (\case Refl => ne Refl)
  Yes Refl => case decEq a b of
    No ne => No (\case Refl => ne Refl)
    Yes Refl => case decEqArcs r s of
      No ne => No (\case Refl => ne Refl)
      Yes Refl => Yes Refl

DecEq (Arcs n) where
  decEq = decEqArcs

Finite SizeChange where
  values = [Smaller, Same, Unknown]
  complete Smaller = Here
  complete Same = There Here
  complete Unknown = There (There Here)

||| A row from what it says of each argument, as the size-change semiring
||| writes it: an arc where it says `Smaller` or `Same`, none where it says
||| `Unknown`.
fromChanges : Vect n SizeChange -> Arcs n
fromChanges [] = None
fromChanges (Smaller :: cs) = Next FZ Below (fromChanges cs)
fromChanges (Same :: cs) = Next FZ AtMost (fromChanges cs)
fromChanges (Unknown :: cs) = shiftArcs (fromChanges cs)

-- What a row says of each argument: the form the rows' finiteness is read
-- through.
0 changesOf : {n : Nat} -> Arcs n -> Vect n SizeChange
changesOf {n = Z} None = []
changesOf {n = S k} None = Unknown :: changesOf {n = k} None
changesOf (Next FZ Below r) = Smaller :: changesOf r
changesOf (Next FZ AtMost r) = Same :: changesOf r
changesOf (Next (FS i) a r) = Unknown :: changesOf (Next i a r)

0 fromChangesOf : {n : Nat} -> (x : Arcs n) -> fromChanges (changesOf x) = x
fromChangesOf {n = Z} None = Refl
fromChangesOf {n = S k} None = rewrite fromChangesOf {n = k} None in Refl
fromChangesOf (Next FZ Below r) = cong (Next FZ Below) (fromChangesOf r)
fromChangesOf (Next FZ AtMost r) = cong (Next FZ AtMost) (fromChangesOf r)
fromChangesOf (Next (FS i) a r) = rewrite fromChangesOf (Next i a r) in Refl

{n : Nat} -> Finite (Arcs n) where
  values = map fromChanges (values {a = Vect n SizeChange})
  complete x = rewrite sym (fromChangesOf x) in elemMap fromChanges (complete (changesOf x))

||| Two rows of one argument merged, from two walks to it: each argument at
||| the start that either relates it to, by the stronger arc where both do.
merge : Arcs n -> Arcs n -> Arcs n
merge None y = y
merge x None = x
merge (Next FZ a r) (Next FZ b s) = Next FZ (stronger a b) (merge r s)
merge (Next FZ a r) (Next (FS j) b s) = Next FZ a (merge r (Next j b s))
merge (Next (FS i) a r) (Next FZ b s) = Next FZ b (merge (Next i a r) s)
merge (Next (FS i) a r) (Next (FS j) b s) = shiftArcs (merge (Next i a r) (Next j b s))

||| A row reached through a step `a`: a strict step makes every arc of it
||| strict.
along : Arc -> Arcs n -> Arcs n
along AtMost r = r
along Below None = None
along Below (Next i _ r) = Next i Below (along Below r)

||| The argument one past `i`, then `j` more on, among the `n`.
past : (i : Fin n) -> Fin (after i) -> Fin n
past FZ j = FS j
past (FS i) j = FS (past i j)

||| A row's arcs, each at its argument's place among the `n`.
placed : Arcs n -> List (Fin n, Arc)
placed None = []
placed (Next i a r) = (i, a) :: map (\(j, b) => (past i j, b)) (placed r)

||| Does row `x` say no more of any argument than row `y`: is each arc of
||| `x` one of `y`'s, as strong or stronger?
weakerArcs : Arcs n -> Arcs n -> Bool
weakerArcs None _ = True
weakerArcs (Next _ _ _) None = False
weakerArcs (Next FZ a r) (Next FZ b s) = atMost a b && weakerArcs r s
weakerArcs (Next FZ _ _) (Next (FS _) _ _) = False
weakerArcs (Next (FS i) a r) (Next FZ _ s) = weakerArcs (Next i a r) s
weakerArcs (Next (FS i) a r) (Next (FS j) b s) = weakerArcs (Next i a r) (Next j b s)

||| Is a row's arc to argument `c` strict?
strictAt : Fin n -> Arcs n -> Bool
strictAt _ None = False
strictAt FZ (Next FZ Below _) = True
strictAt FZ (Next FZ AtMost _) = False
strictAt FZ (Next (FS _) _ _) = False
strictAt (FS c) (Next FZ _ r) = strictAt c r
strictAt (FS c) (Next (FS i) a r) = strictAt c (Next i a r)

||| A size-change graph over `n` arguments, by its arcs: for each argument
||| at the walk's end, the arguments at its start it relates to and how.
Graph : Nat -> Type
Graph n = Vect n (Arcs n)

||| A walk of calls from the function `from` to the function `to`, over `n`
||| arguments: its graph, and the calls it makes. The ends are in the type,
||| so that walks join only end to start (`andThen`). The graphs over `n`
||| arguments are finitely many (`Finite`), which is why the searches below
||| end: each keeps every graph it meets once, so it has room for fewer
||| graphs at each step.
data Walk : (n : Nat) -> (from, to : Fin m) -> Type where
  MkWalk : (graph : Graph n) -> (path : CallPath) -> Walk n from to

pathOf : Walk n from to -> CallPath
pathOf (MkWalk _ p) = p

graphOf : Walk n from to -> Graph n
graphOf (MkWalk g _) = g

||| A walk from `a` to `b`, then one from `b` to `c`: the walk from `a` to
||| `c`. An argument at `c` relates to an argument at `a` through every
||| argument at `b` it relates to, by the stronger of those ways: each arc
||| of the later graph's row leads along its step to the earlier graph's
||| row of the argument it names, and those rows merge. The work is the
||| arcs, which a graph has about one of per argument.
andThen : Walk n a b -> Walk n b c -> Walk n a c
andThen (MkWalk ab p) (MkWalk bc q) = MkWalk (map through bc) (Then p q)
  where
    through : Arcs n -> Arcs n
    through row = foldr (\(j, s), acc => merge (along s (index j ab)) acc) None (placed row)

||| `weakerRows x y`: `y` says at least what `x` says of every argument:
||| each arc of `x` is one of `y`'s, as strong or stronger (no arc is the
||| weakest). Of two walks between the same functions, one is weaker when
||| its graph is.
weakerRows : Vect k (Arcs n) -> Vect k (Arcs n) -> Bool
weakerRows [] [] = True
weakerRows (r :: rs) (s :: ss) = weakerArcs r s && weakerRows rs ss

-- `weakerRows` is a preorder, read off its arcs: what the search's end
-- rests on (Dominated), proved, and nothing at run time.

0 bothTrue : {p, q : Bool} -> p = True -> q = True -> (p && q) = True
bothTrue Refl Refl = Refl

0 splitTrue : (p, q : Bool) -> (p && q) = True -> (p = True, q = True)
splitTrue True q prf = (Refl, prf)
splitTrue False _ prf = absurd prf

0 atMostRefl : (a : Arc) -> atMost a a = True
atMostRefl Below = Refl
atMostRefl AtMost = Refl

0 atMostTrans : (a, b, c : Arc) -> atMost a b = True -> atMost b c = True -> atMost a c = True
atMostTrans AtMost _ _ _ _ = Refl
atMostTrans Below Below _ _ bc = bc
atMostTrans Below AtMost _ ab _ = absurd ab

total
0 weakerArcsRefl : (x : Arcs n) -> weakerArcs x x = True
weakerArcsRefl None = Refl
weakerArcsRefl (Next FZ a r) = bothTrue (atMostRefl a) (weakerArcsRefl r)
weakerArcsRefl (Next (FS i) a r) = weakerArcsRefl (Next i a r)

total
0 weakerArcsTrans : (x, y, z : Arcs n) ->
                    weakerArcs x y = True -> weakerArcs y z = True -> weakerArcs x z = True
weakerArcsTrans None _ _ _ _ = Refl
weakerArcsTrans (Next _ _ _) None _ xy _ = absurd xy
weakerArcsTrans (Next _ _ _) (Next _ _ _) None _ yz = absurd yz
weakerArcsTrans (Next FZ a r) (Next FZ b s) (Next FZ c t) xy yz
    = let (ab, rs) = splitTrue (atMost a b) (weakerArcs r s) xy
          (bc, st) = splitTrue (atMost b c) (weakerArcs s t) yz in
          bothTrue (atMostTrans a b c ab bc) (weakerArcsTrans r s t rs st)
weakerArcsTrans (Next FZ _ _) (Next (FS _) _ _) _ xy _ = absurd xy
weakerArcsTrans (Next FZ _ _) (Next FZ _ _) (Next (FS _) _ _) _ yz = absurd yz
weakerArcsTrans (Next (FS i) a r) (Next FZ b s) (Next FZ c t) xy yz
    = weakerArcsTrans (Next i a r) s t xy (snd (splitTrue (atMost b c) (weakerArcs s t) yz))
weakerArcsTrans (Next (FS _) _ _) (Next FZ _ _) (Next (FS _) _ _) _ yz = absurd yz
weakerArcsTrans (Next (FS i) a r) (Next (FS j) b s) (Next FZ c t) xy yz
    = weakerArcsTrans (Next i a r) (Next j b s) t xy yz
weakerArcsTrans (Next (FS i) a r) (Next (FS j) b s) (Next (FS k) c t) xy yz
    = weakerArcsTrans (Next i a r) (Next j b s) (Next k c t) xy yz

total
0 weakerRowsRefl : (x : Vect k (Arcs n)) -> weakerRows x x = True
weakerRowsRefl [] = Refl
weakerRowsRefl (r :: rs) = bothTrue (weakerArcsRefl r) (weakerRowsRefl rs)

total
0 weakerRowsTrans : (x, y, z : Vect k (Arcs n)) ->
                    weakerRows x y = True -> weakerRows y z = True -> weakerRows x z = True
weakerRowsTrans [] [] [] _ _ = Refl
weakerRowsTrans (r :: rs) (s :: ss) (t :: ts) xy yz
    = let (rs', rss) = splitTrue (weakerArcs r s) (weakerRows rs ss) xy
          (st, sst) = splitTrue (weakerArcs s t) (weakerRows ss ts) yz in
          bothTrue (weakerArcsTrans r s t rs' st) (weakerRowsTrans rs ss ts rss sst)

||| Do two walks between the same functions have one graph?
sameGraph : Walk n a b -> Walk n a b -> Bool
sameGraph (MkWalk x _) (MkWalk y _) = case decEq x y of
  Yes _ => True
  No _ => False

||| Does a loop's walk take some argument to a strictly smaller one of
||| itself: does row `i` hold a strict arc to argument `i`?
decreases : {n : Nat} -> Walk n f f -> Bool
decreases (MkWalk g _) = any id (zipWith strictAt (Vect.allFins n) g)

||| Does going round a loop with this walk twice go round as once does,
||| without decreasing any argument? Then it goes round for ever.
endless : {n : Nat} -> Walk n f f -> Bool
endless e = sameGraph (andThen e e) e && not (decreases e)

||| What going round a loop with the walk `g` does, judged by its powers
||| from `p` on, each as it is met. Going round any number of times is a
||| power of `g`, and some power goes round twice as it goes round once:
||| the powers are associative products in a finite set, so they cycle, and
||| the cycle holds one. The loop decreases each time round exactly when
||| that power takes some argument to a strictly smaller one of itself;
||| when it does not, that power's walk is the loop that goes round for
||| ever. Once a power repeats, every power has been met. Each is a graph
||| over the same arguments, met once, so the room for more goes down at
||| each.
total
powers : {n : Nat} -> (g : Walk n f f) ->
         (seen : List (Graph n)) -> (0 nd : NoDup seen) ->
         (0 room : Nat) ->
         (0 fits : length seen + room = length (values {a = Graph n})) ->
         (0 acc : Accessible LT room) -> (p : Walk n f f) -> Loops
powers g seen nd room fits (Access rec) p
    = let key = graphOf p in
      case isElem key seen of
           Yes _ => Decreasing
           No notIn =>
             if endless p then Endless (pathOf p)
             else let 0 next = roomAfter nd notIn room fits in
                  powers g (key :: seen) (notIn :: nd) (fst next) (snd (snd next))
                         (rec (fst next) (rewrite fst (snd next) in reflexive))
                         (andThen p g)

||| What going round a loop with this walk, from a function to itself,
||| does.
total
roundTrip : {n : Nat} -> Walk n f f -> Loops
roundTrip g = powers g [] [] (length (values {a = Graph n})) Refl (wellFounded _) g

||| What the loop a walk from `f` to `h` closes does: a walk closes one when
||| it comes back to `f`, and one that ends elsewhere closes none, so none
||| of its loops fails.
total
closes : {m, n : Nat} -> (f, h : Fin m) -> Walk n f h -> Loops
closes f h x = case decEq h f of
                 Yes back => roundTrip (replace {p = Walk n f} back x)
                 No _ => Decreasing

||| The calls of a component, each from the function it is listed under, to
||| the function it names, with its graph and the call itself. Only
||| `callsFrom` reads it, so a call's walk is typed by its ends.
record Calls (m, n : Nat) where
  constructor MkCalls
  table : Vect m (List (Fin m, Graph n, CallPath))

callsFrom : (h : Fin m) -> Calls m n -> List (k : Fin m ** Walk n h k)
callsFrom h cs = map (\(k, g, p) => (k ** MkWalk g p)) (index h (table cs))

||| The weakest walks from `f` found so far, by the function each ends at,
||| each its graph and its path. Only `keep` writes it, from a walk to `h`,
||| and the search reads only the graphs kept at `h` from it, so no walk is
||| made back from what it holds.
record Kept (m, n : Nat) (f : Fin m) where
  constructor MkKept
  table : Vect m (List (Graph n, CallPath))

-- `e` before `rest`, unless it goes.
keepOrDrop : Bool -> a -> List a -> List a
keepOrDrop True _ rest = rest
keepOrDrop False e rest = e :: rest

-- The entries of `es` whose graphs `g` is not weaker than, in order.
dropCovered : Graph n -> List (Graph n, CallPath) -> List (Graph n, CallPath)
dropCovered g [] = []
dropCovered g (e :: es) = keepOrDrop (weakerRows g (fst e)) e (dropCovered g es)

||| A walk kept at `h`, and the walks there it is weaker than dropped.
keep : (h : Fin m) -> Walk n f h -> Kept m n f -> Kept m n f
keep h (MkWalk g p) k = MkKept (replaceAt h ((g, p) :: dropCovered g (index h (table k))) (table k))

||| A graph of `es` says no more of any argument than `g`: where it is, and
||| the proof.
data Covers : Graph n -> List (Graph n, CallPath) -> Type where
  CoveredAt : {0 e : (Graph n, CallPath)} -> Elem e es -> weakerRows (fst e) g = True -> Covers g es

||| What the search rests its end on, of every pair of a function and a
||| graph it has kept (`seen`): a graph kept at that function covers it, the
||| one kept then or one weaker kept since, which dropped it. So a walk no
||| graph kept at its function covers is no pair seen, which the search's
||| one test, of the walks kept there, decides.
Dominated : {m, n : Nat} -> {f : Fin m} -> List (Fin m, Graph n) -> Kept m n f -> Type
Dominated seen kept = (h : Fin m) -> (g : Graph n) -> Elem (h, g) seen ->
                      Covers g (index h (table kept))

||| Whether a graph of `es` covers `g`: one does, or none does, by proof.
data Dominance : Graph n -> List (Graph n, CallPath) -> Type where
  Covered : Dominance g es
  Uncovered : (0 none : Not (Covers g es)) -> Dominance g es

0 nothingCovers : Not (Covers g [])
nothingCovers (CoveredAt pos _) = absurd pos

0 notCovered : weakerRows (fst e) g = False -> Not (Covers g es) -> Not (Covers g (e :: es))
notCovered w none (CoveredAt Here u) = absurd (trans (sym u) w)
notCovered w none (CoveredAt (There later) u) = none (CoveredAt later u)

dominance : (g : Graph n) -> (es : List (Graph n, CallPath)) -> Dominance g es
dominance g [] = Uncovered nothingCovers
dominance g (e :: es) with (weakerRows (fst e) g) proof w
  _ | True = Covered
  _ | False = case dominance g es of
                Covered => Covered
                Uncovered none => Uncovered (notCovered w none)

-- A graph covered at `h` before a walk to `h` with graph `g0` is kept
-- there is covered after: by the entry that covered it, or, where `g0` is
-- weaker than that entry and dropped it, by `g0`.
0 coverHere : (g0 : Graph n) -> (p0 : CallPath) -> (e : (Graph n, CallPath)) ->
              (rest : List (Graph n, CallPath)) -> (b : Bool) ->
              weakerRows g0 (fst e) = b -> weakerRows (fst e) g = True ->
              Covers g ((g0, p0) :: keepOrDrop b e rest)
coverHere g0 p0 e rest True d u = CoveredAt Here (weakerRowsTrans g0 (fst e) g d u)
coverHere g0 p0 e rest False d u = CoveredAt (There Here) u

0 coverThere : (g0 : Graph n) -> (p0 : CallPath) -> (e : (Graph n, CallPath)) ->
               (rest : List (Graph n, CallPath)) -> (b : Bool) ->
               Covers g ((g0, p0) :: rest) -> Covers g ((g0, p0) :: keepOrDrop b e rest)
coverThere g0 p0 e rest True c = c
coverThere g0 p0 e rest False (CoveredAt Here u) = CoveredAt Here u
coverThere g0 p0 e rest False (CoveredAt (There pos) u) = CoveredAt (There (There pos)) u

total
0 coverKept : (g0 : Graph n) -> (p0 : CallPath) -> (es : List (Graph n, CallPath)) ->
              Covers g es -> Covers g ((g0, p0) :: dropCovered g0 es)
coverKept g0 p0 [] (CoveredAt pos _) = absurd pos
coverKept g0 p0 (e :: es) (CoveredAt Here u)
    = coverHere g0 p0 e (dropCovered g0 es) (weakerRows g0 (fst e)) Refl u
coverKept g0 p0 (e :: es) (CoveredAt (There later) u)
    = coverThere g0 p0 e (dropCovered g0 es) (weakerRows g0 (fst e))
                 (coverKept g0 p0 es (CoveredAt later u))

||| `keep` keeps the search's invariant: the pair kept now is covered by its
||| own graph, and every pair seen before as it was.
0 keepCover : (h : Fin m) -> (g0 : Graph n) -> (p0 : CallPath) -> (kept : Kept m n f) ->
              (seen : List (Fin m, Graph n)) -> Dominated seen kept ->
              (h' : Fin m) -> (g : Graph n) -> Elem (h', g) ((h, g0) :: seen) ->
              Covers g (index h' (table (keep h (MkWalk g0 p0) kept)))
keepCover h g0 p0 kept seen dom _ _ Here
    = replace {p = Covers g0}
              (sym (replaceAtSameIndex (table kept) h ((g0, p0) :: dropCovered g0 (index h (table kept)))))
              (CoveredAt Here (weakerRowsRefl g0))
keepCover h g0 p0 kept seen dom h' g (There e) with (decEq h' h)
  keepCover h g0 p0 kept seen dom _ g (There e) | Yes Refl
    = replace {p = Covers g}
              (sym (replaceAtSameIndex (table kept) h ((g0, p0) :: dropCovered g0 (index h (table kept)))))
              (coverKept g0 p0 (index h (table kept)) (dom h g e))
  keepCover h g0 p0 kept seen dom h' g (There e) | No other
    = replace {p = Covers g}
              (sym (replaceAtDiffIndexPreserves (table kept) h' h other
                                                ((g0, p0) :: dropCovered g0 (index h (table kept)))))
              (dom h' g e)

||| What the loops through `f` do, given the calls of its component. The
||| walks from `f` are extended one call at a time, and each function they
||| reach keeps only the weakest walks to it, those no other walk's graph is
||| weaker than: composition keeps the order (weaker parts make a weaker
||| walk), so a walk no weaker than one kept extends only to walks no
||| weaker than that one's, and what each function keeps in the end are the
||| weakest walks of every walk to it, whatever the order of the search. A
||| loop that fails to decrease still fails when its graph says less, since
||| the powers of a weaker graph are weaker and a strict arc of a weaker
||| graph is one of the stronger's; so a walk dropped for a weaker one kept
||| loses no loop that fails. Each walk back to `f` is judged as it is
||| found, and the first that goes round for ever is the answer; a search
||| that runs out of walks has judged every weakest loop through `f`, and
||| each decreases. The loops through `f` are walks from it: the paths
||| between the other pairs of its component are no part of its answer.
|||
||| The search ends: a walk's graph is kept at a function at most once
||| (once kept, it or a weaker one stays kept, so it is never kept again),
||| every pair of a function and a graph's rows it keeps is in `seen`, which
||| holds each once, and there are finitely many such pairs. Each walk taken
||| from `todo` is either dropped, leaving `todo` shorter, or kept, leaving
||| less room. That a walk kept is no pair seen is proved, not looked up:
||| no graph kept at its function covers it, and every pair seen is covered
||| (Dominated), so `seen` is the proof's alone and nothing at run time.
total
search : {m, n : Nat} -> (f : Fin m) -> (out : Calls m n) ->
         (0 seen : List (Fin m, Graph n)) -> (0 nd : NoDup seen) ->
         (kept : Kept m n f) -> (0 dom : Dominated seen kept) ->
         (0 room : Nat) ->
         (0 fits : length seen + room = length (values {a = (Fin m, Graph n)})) ->
         (0 acc : Accessible LT room) ->
         (todo : List (h : Fin m ** Walk n f h)) -> Loops
search f out seen nd kept dom room fits acc [] = Decreasing
search f out seen nd kept dom room fits (Access rec) ((h ** MkWalk g p) :: todo)
    = case dominance g (index h (table kept)) of
        Covered => search f out seen nd kept dom room fits (Access rec) todo
        Uncovered none =>
          case closes f h (MkWalk g p) of
               Endless loop => Endless loop
               Decreasing =>
                 let 0 notIn : Not (Elem (h, g) seen) = \e => none (dom h g e)
                     0 next = roomAfter nd notIn room fits in
                 search f out ((h, g) :: seen) (notIn :: nd) (keep h (MkWalk g p) kept)
                        (keepCover h g p kept seen dom)
                        (fst next) (snd (snd next))
                        (rec (fst next) (rewrite fst (snd next) in reflexive))
                        (map (\(k ** z) => (k ** andThen (MkWalk g p) z)) (callsFrom h out) ++ todo)

||| The arguments the graphs of a component's calls speak of: one past the
||| largest position any of them names.
argCount : List (Name, SCCall) -> Nat
argCount calls = foldr (\(_, call), acc => max acc (width (fnArgs call))) 0 calls
  where
    width : Change -> Nat
    width x = foldr (\(i, row), acc => max acc (max (S i) (S (Vector1.maxIndex row)))) 0 x

||| A call's graph over `n` arguments, from the sparse matrix its
||| definition keeps (a row for each of the callee's arguments, an entry
||| for each of the caller's it relates to): read at each pair once, where
||| the search starts, so that an entry the matrix lacks, or that says
||| `Unknown`, is no arc.
arcsOf : {n : Nat} -> Change -> Graph n
arcsOf x = map row (Vect.allFins n)
  where
    row : Fin n -> Arcs n
    row i = case Vector.lookupOrd (finToNat i) x of
      Nothing => None
      Just entries => fromChanges (map (\j => fromMaybe Unknown (Vector1.lookupOrd (finToNat j) entries)) (Vect.allFins n))

||| For each function of a strongly connected component of the call graph,
||| given the calls its functions make (the caller, and the call: the
||| callee, how each argument of the callee relates to the caller's, and
||| where it is made), what the loops through it do. A loop never leaves
||| its component, so a call out of it is no part of the answer.
export total
loopsTerminate : List (Name, SCCall) -> List Name -> List (Name, Loops)
loopsTerminate calls members
    = let n = argCount calls
          out = MkCalls (foldr (add {n}) (replicate (length members) []) calls) in
      zip members (map (\f => search f out [] [] (MkKept (replicate (length members) []))
                                         (\_, _, e => absurd e) _ Refl
                                         (wellFounded _) (callsFrom f out))
                       (toList (Vect.allFins (length members))))
  where
    add : {n : Nat} -> (Name, SCCall) ->
          Vect (length members) (List (Fin (length members), Graph n, CallPath)) ->
          Vect (length members) (List (Fin (length members), Graph n, CallPath))
    add (f, call) out
        = case (findIndex (== f) members, findIndex (== fnCall call) members) of
               (Just i, Just j) => updateAt i ((j, arcsOf (fnArgs call), Call (fnLoc call) (fnCall call)) ::) out
               _ => out

||| What the search finds of the loops through each function of a
||| component.
componentLoops : Component -> List (Name, Loops)
componentLoops comp = loopsTerminate comp.calls comp.members

||| The function a failed check reports, and its loop that goes round for
||| ever: of every function with such a loop, the greatest by its name's
||| content, so that the report depends neither on the order the components
||| are searched in nor on the session.
reported : List (Name, Loops) -> Maybe (Name, CallPath)
reported = foldl pick Nothing
  where
    pick : Maybe (Name, CallPath) -> (Name, Loops) -> Maybe (Name, CallPath)
    pick found (_, Decreasing) = found
    pick Nothing (g, Endless loop) = Just (g, loop)
    pick (Just (h, other)) (g, Endless loop)
        = case contentOrder g h of
               GT => Just (g, loop)
               _ => Just (h, other)

------------------------------------------------------------------------
-- The check

||| The names references hold outside `assert_total`. An expression under
||| it is asserted to terminate, so what it names is no reason for its
||| function not to, as a call there is none (`findSC`), and as the
||| coverage check reads references (`Coverage.getNonCoveringRefs`).
unasserted : NameMap Bool -> List Name
unasserted = foldlNames (\acc, n, underAssert => if underAssert then acc else n :: acc) []

||| The names a definition refers to outside `assert_total`, with those of
||| its case blocks, which are checked as part of it.
addCases : {auto c : Ref Ctxt Defs} -> List Name -> Core (List Name)
addCases ns = go empty ns
  where
    go : NameMap () -> List Name -> Core (List Name)
    go all [] = pure (keys all)
    go all (n :: ns)
        = case lookup n all of
             Just _ => go all ns
             Nothing =>
               if caseFn !(getFullName n)
                  then case !(lookupReached n) of
                            Just def => go (insert n () all) (unasserted (refersTo def) ++ ns)
                            Nothing => go (insert n () all) ns
                  else go (insert n () all) ns

||| Records as terminating the functions a successful search visited whose
||| verdict no later check could change, so that no later check searches
||| them again. A visited function's own check would search a part of this
||| search's graph, which has no loop, and would find each name it refers
||| to as it is then. That is the same verdict when every such name is
||| settled: terminating already, a primitive, which has no body to call
||| from, or settled here. Settled here are the visited functions, and the
||| functions they refer to that make no call of their own, whose names are
||| all settled: a function no call leaves has its own check follow none,
||| so that check meets no loop and no path, and finds it terminating
||| exactly when what it refers to is. Such are a case block, which is
||| checked inline, as part of the function that matches, and a solved
||| metavariable, whose solution is read where its term stands. A function
||| that is not defined yet, a constructor whose type's positivity is not
||| checked yet, or a reference to an unchecked function that makes calls,
||| outside the search (in a binder's type, under `assert_total`, or a
||| guarded `Delay`) may still become non-terminating, and so does
||| everything that refers to one.
settle : {auto c : Ref Ctxt Defs} -> List Name -> Core ()
settle visited
    = do let seen = Libraries.Data.NameMap.fromList (map (\n => (n, ())) visited)
         deps <- explore seen visited empty
         let users = foldlNames (\m, n, ds => foldl (\m, d => insert d (n :: fromMaybe [] (lookup d m)) m) m
                                                    (fromMaybe [] ds))
                                (the (NameMap (List Name)) empty) deps
         let unsettled = spread users empty (keys (filterBy (\n => maybe False isNothing (lookup n deps)) deps))
         traverse_ (\n => when (isNothing (lookup n unsettled)) $
                             setReachedTerminating EmptyFC n IsTerminating)
                   (keys deps)
  where
    -- A definition outside Idris: a builtin, an `%extern` or a `%foreign`
    -- one. It is that from its declaration on, and has no body, so its own
    -- check reads no call and no reference.
    primitive : Def -> Bool
    primitive (Builtin _) = True
    primitive (ExternDef _) = True
    primitive (ForeignDef _ _) = True
    primitive _ = False

    -- A function whose own check follows no call: one whose size-change
    -- graph holds none. A case block's calls are its parent's, read into
    -- the parent's graph, and a metavariable's are never read into one, so
    -- neither has a graph of its own.
    callFree : GlobalDef -> Bool
    callFree d = case definition d of
      PMDef {} => isNil d.sizeChange
      _ => False

    -- The functions and case blocks a function's verdict depends on, or
    -- Nothing when it depends on a name that is not settled: those it
    -- names itself. A case block it names is one of them, explored with
    -- its own (`explore`), so what a nest of blocks reaches is read once,
    -- a block at a time, and is unsettled for the function through the
    -- block (`spread`), however deep the nest.
    dependencies : NameMap () -> Name -> Core (Maybe (List Name))
    dependencies seen n
        = do Just def <- lookupReached n
               | Nothing => pure Nothing
             let PMDef {} = definition def
               | d => pure (if primitive d then Just [] else Nothing)
             go (keys (refersTo def) ++ map (\(MkSCCall g _ _) => g) def.sizeChange) []
      where
        go : List Name -> List Name -> Core (Maybe (List Name))
        go [] acc = pure (Just acc)
        go (r :: rs) acc
            = do -- A name that is no definition, a variable, waits on
                 -- nothing.
                 Just d <- lookupReached r
                   | Nothing => go rs acc
                 case isTerminating (totality d) of
                      IsTerminating => go rs acc
                      NotTerminating _ => pure Nothing
                      Unchecked =>
                        if isJust (lookup d.fullname seen) || callFree d
                           then go rs (d.fullname :: acc)
                           else if primitive (definition d)
                                   then go rs acc
                                   else pure Nothing

    -- Every function and case block reached, with what it depends on.
    explore : NameMap () -> List Name -> NameMap (Maybe (List Name)) ->
              Core (NameMap (Maybe (List Name)))
    explore seen [] acc = pure acc
    explore seen (n :: ns) acc
        = case lookup n acc of
               Just _ => explore seen ns acc
               Nothing => do
                 ds <- dependencies seen n
                 explore seen (fromMaybe [] ds ++ ns) (insert n ds acc)

    spread : NameMap (List Name) -> NameMap () -> List Name -> NameMap ()
    spread users acc [] = acc
    spread users acc (n :: ns)
        = case lookup n acc of
               Just _ => spread users acc ns
               Nothing => spread users (insert n () acc) (fromMaybe [] (lookup n users) ++ ns)

||| Whether a function terminates: every function it reaches that is not
||| checked yet is searched, each component on its own, for a loop that
||| goes round for ever. One through the function itself is its own; one
||| elsewhere is that function's, and the function is not terminating for
||| reaching it.
export
calcTerminating : {auto c : Ref Ctxt Defs} ->
                  FC -> Name -> Core Terminating
calcTerminating loc n
    = do defs <- get Ctxt
         logC "totality.termination.calc" 7 $ do pure $ "Calculating termination: " ++ show !(toFullNames n)
         Just def <- lookupCtxtExact n (gamma defs)
           | Nothing => throw (UndefinedName loc n)
         -- The names a map holds, so each once; those outside
         -- `assert_total`, whose expression is asserted to terminate.
         IsTerminating <- totRefs !(addCases (unasserted (refersTo def)))
           | bad => pure bad
         Right (work, pred) <- initWork def
           | Left bad => pure bad
         let Nothing = reported (components work >>= componentLoops)
           | Just (g, loop) =>
               let loopSeq = callSeq loop in
               ifThenElse (def.fullname == g)
                 (pure $ NotTerminating (RecPath loopSeq))
                 (do setReachedTerminating EmptyFC g (NotTerminating (RecPath loopSeq))
                     let init = prefixCallSeq pred g
                     setPrefixTerminating init g
                     pure $ NotTerminating (BadPath init g))
         settle (keys pred)
         pure IsTerminating
