-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| A stored definition's terms: columns in preorder, frozen arrays of
||| `idris-array`, so that every read of one is a pure read of an immutable
||| value.
|||
||| A definition's terms (its type, its case tree's, its clauses' and their
||| environments', its clause patterns') are frozen once, where its
||| module's TTC is written, into one arena, in which every distinct
||| subterm is one node, shared by each of its occurrences, its children
||| the nodes made before it; the TTC holds the arena's columns, and a
||| definition read from it is stored as they are. A shared node has no one
||| location, so the locations stand beside the nodes: each distinct
||| location of the definition once, made where the arena is read, and a
||| column with a row for each occurrence in the preorder of each term's
||| unfolding, the terms in the order they were frozen, naming its location
||| by number. No location is lost and no node needs one, and a decode makes
||| none: every node a decode makes holds the arena's own location, one value
||| however many occurrences and decodes name it. Definitions refer to one
||| another by name, never by a node of another arena, so nothing is shared
||| across definitions and no column grows under a read.
|||
||| A read relies on facts of the nodes and the locations: how many slots a
||| node's unfolding has, how many variables bound its locals, that a slot
||| names one of the locations, and that a root's slots are among them and its
||| scope holds its locals. The first two are worked out of each node from its
||| children's as it is linked to them (`link`), a slot is read as a place in
||| the table, and the last two are decided by `rootIn`, once, where the file
||| is read. Every read after takes them, erased or in its type, and checks
||| nothing.
module Core.TT.Stored

import Core.TT

import Array

import Data.DPair
import Data.Fin
import Data.List
import Data.List.HasLength
import Data.Maybe
import Data.Nat
import Data.So

import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap

%default total

------------------------------------------------------------------------------
-- Nodes
------------------------------------------------------------------------------

||| A binder of a stored term without its location, its terms the nodes
||| below it.
public export
data SBinderOf : Type -> Type where
  BLam : RigCount -> PiInfo c -> (ty : c) -> SBinderOf c
  BLet : RigCount -> (val : c) -> (ty : c) -> SBinderOf c
  BPi : RigCount -> PiInfo c -> (ty : c) -> SBinderOf c
  BPVar : RigCount -> PiInfo c -> (ty : c) -> SBinderOf c
  BPLet : RigCount -> (val : c) -> (ty : c) -> SBinderOf c
  BPVTy : RigCount -> (ty : c) -> SBinderOf c

||| A node of a stored term without its location, its children by id while a
||| definition is frozen, and the nodes themselves once it is read.
public export
data NodeOf : Type -> Type where
  SLocal : (isLet : Maybe Bool) -> (idx : Nat) -> NodeOf c
  SRef : NameType -> Name -> NodeOf c
  SMeta : Name -> (heldAt : Maybe Int) -> List c -> NodeOf c
  SBind : Name -> SBinderOf c -> (scope : c) -> NodeOf c
  SApp : (fn : c) -> (arg : c) -> NodeOf c
  SAs : UseSide -> (as : c) -> (pat : c) -> NodeOf c
  SDelayed : LazyReason -> c -> NodeOf c
  SDelay : Delaying -> (ty : c) -> (arg : c) -> NodeOf c
  SForce : LazyReason -> c -> NodeOf c
  SPrim : Constant -> NodeOf c
  SErased : WhyErased c -> NodeOf c
  SType : Name -> NodeOf c

-- Hash-consing table for freezing one definition's terms: 60-bit structural
-- hash over a node's fields (its children by id) paired with exact structural
-- equality `eqNode`. Two nodes `eqNode` calls equal are one node; the table,
-- the nodes of each hash with their ids, is private to `Freezing` and
-- discarded once `frozenArena` returns.

rigTag : RigCount -> Bits64
rigTag Rig0 = 0
rigTag Rig1 = 1
rigTag RigW = 2

useTag : UseSide -> Bits64
useTag UseLeft = 0
useTag UseRight = 1

lazyTag : LazyReason -> Bits64
lazyTag LInf = 0
lazyTag LLazy = 1
lazyTag LUnknown = 2

originTag : DelayOrigin -> Bits64
originTag InSource = 0
originTag ByElaborator = 1

eqNameType : NameType -> NameType -> Bool
eqNameType Bound Bound = True
eqNameType Func Func = True
eqNameType (DataCon t a) (DataCon t' a') = t == t' && a == a'
eqNameType (TyCon a) (TyCon a') = a == a'
eqNameType _ _ = False

eqBinder : SBinderOf Nat -> SBinderOf Nat -> Bool
eqBinder (BLam c p ty) (BLam c' p' ty') = ty == ty' && c == c' && p == p'
eqBinder (BLet c v ty) (BLet c' v' ty') = v == v' && ty == ty' && c == c'
eqBinder (BPi c p ty) (BPi c' p' ty') = ty == ty' && c == c' && p == p'
eqBinder (BPVar c p ty) (BPVar c' p' ty') = ty == ty' && c == c' && p == p'
eqBinder (BPLet c v ty) (BPLet c' v' ty') = v == v' && ty == ty' && c == c'
eqBinder (BPVTy c ty) (BPVTy c' ty') = ty == ty' && c == c'
eqBinder _ _ = False

-- Two constants are one where conversion finds them one
-- (`identicalConstants`): by `==` 0.0 is -0.0, and a definition that holds
-- both would be stored with one in the other's place.
eqNode : NodeOf Nat -> NodeOf Nat -> Bool
eqNode (SApp f a) (SApp f' a') = f == f' && a == a'
eqNode (SLocal l i) (SLocal l' i') = i == i' && l == l'
eqNode (SRef nt n) (SRef nt' n') = eqNameType nt nt' && n == n'
eqNode (SBind x b s) (SBind x' b' s') = s == s' && eqBinder b b' && x == x'
eqNode (SMeta n i xs) (SMeta n' i' xs') = i == i' && n == n' && xs == xs'
eqNode (SAs u a p) (SAs u' a' p') = p == p' && a == a' && useTag u == useTag u'
eqNode (SDelayed r t) (SDelayed r' t') = t == t' && r == r'
eqNode (SDelay d ty t) (SDelay d' ty' t')
    = t == t' && ty == ty' && d.reason == d'.reason && d.origin == d'.origin
eqNode (SForce r t) (SForce r' t') = t == t' && r == r'
eqNode (SPrim k) (SPrim k') = k == k'
eqNode (SErased w) (SErased w') = w == w'
eqNode (SType u) (SType u') = u == u'
eqNode _ _ = False

mixNodeConst : Bits64
mixNodeConst = 0x9E3779B97F4A7C15

%inline
stepNodeHash : Bits64 -> Bits64 -> Bits64
stepNodeHash h x =
  let z = prim__xor_Bits64 h (x + mixNodeConst + prim__shl_Bits64 h 6 + prim__shr_Bits64 h 2)
  in z * mixNodeConst

%inline
fmixNode64 : Bits64 -> Bits64
fmixNode64 z0 =
  let z1 = prim__xor_Bits64 z0 (prim__shr_Bits64 z0 30) * 0xBF58476D1CE4E5B9
      z2 = prim__xor_Bits64 z1 (prim__shr_Bits64 z1 27) * 0x94D049BB133111EB
  in prim__xor_Bits64 z2 (prim__shr_Bits64 z2 31)

hashNameType : NameType -> Bits64
hashNameType Bound = 0
hashNameType Func = 1
hashNameType (DataCon t a) = stepNodeHash (stepNodeHash 2 (cast t)) (cast a)
hashNameType (TyCon a) = stepNodeHash 3 (cast a)

hashPiInfo : PiInfo Nat -> Bits64
hashPiInfo Implicit = 0
hashPiInfo Explicit = 1
hashPiInfo AutoImplicit = 2
hashPiInfo (DefImplicit x) = stepNodeHash 3 (cast x)

hashBinder : SBinderOf Nat -> Bits64
hashBinder (BLam c p ty) = stepNodeHash (stepNodeHash (stepNodeHash 0 (cast ty)) (rigTag c)) (hashPiInfo p)
hashBinder (BLet c v ty) = stepNodeHash (stepNodeHash (stepNodeHash 1 (cast v)) (cast ty)) (rigTag c)
hashBinder (BPi c p ty) = stepNodeHash (stepNodeHash (stepNodeHash 2 (cast ty)) (rigTag c)) (hashPiInfo p)
hashBinder (BPVar c p ty) = stepNodeHash (stepNodeHash (stepNodeHash 3 (cast ty)) (rigTag c)) (hashPiInfo p)
hashBinder (BPLet c v ty) = stepNodeHash (stepNodeHash (stepNodeHash 4 (cast v)) (cast ty)) (rigTag c)
hashBinder (BPVTy c ty) = stepNodeHash (stepNodeHash 5 (cast ty)) (rigTag c)

hashConstant : Constant -> Bits64
hashConstant (I x) = stepNodeHash 100 (cast x)
hashConstant (I8 x) = stepNodeHash 101 (cast x)
hashConstant (I16 x) = stepNodeHash 102 (cast x)
hashConstant (I32 x) = stepNodeHash 103 (cast x)
hashConstant (I64 x) = stepNodeHash 104 (cast x)
hashConstant (BI x) = stepNodeHash 105 (cast x)
hashConstant (B8 x) = stepNodeHash 106 (cast x)
hashConstant (B16 x) = stepNodeHash 107 (cast x)
hashConstant (B32 x) = stepNodeHash 108 (cast x)
hashConstant (B64 x) = stepNodeHash 109 x
hashConstant (Str s) = stepNodeHash 110 (cast (prim__strLength s))
hashConstant (Ch c) = stepNodeHash 111 (cast (ord c))
hashConstant (Db _) = 112
hashConstant (PrT pt) = stepNodeHash 113 (cast (ordinal (primTypeKnown pt)))
hashConstant WorldVal = 114

hashNatList : Bits64 -> List Nat -> Bits64
hashNatList h [] = h
hashNatList h (x :: xs) = hashNatList (stepNodeHash h (cast x)) xs

hashNodeRaw : NodeOf Nat -> Bits64
hashNodeRaw (SApp f a) = stepNodeHash (stepNodeHash 4 (cast f)) (cast a)
hashNodeRaw (SLocal Nothing i) = stepNodeHash (stepNodeHash 0 (cast i)) 0
hashNodeRaw (SLocal (Just False) i) = stepNodeHash (stepNodeHash 0 (cast i)) 1
hashNodeRaw (SLocal (Just True) i) = stepNodeHash (stepNodeHash 0 (cast i)) 2
hashNodeRaw (SRef nt n) = stepNodeHash (stepNodeHash 1 (cast (hashName n))) (hashNameType nt)
hashNodeRaw (SBind x b s) = stepNodeHash (stepNodeHash (stepNodeHash 3 (cast s)) (hashBinder b)) (cast (hashName x))
hashNodeRaw (SMeta n _ xs) = hashNatList (stepNodeHash 2 (cast (hashName n))) xs
hashNodeRaw (SAs u a p) = stepNodeHash (stepNodeHash (stepNodeHash 5 (cast p)) (cast a)) (useTag u)
hashNodeRaw (SDelayed r t) = stepNodeHash (stepNodeHash 6 (cast t)) (lazyTag r)
hashNodeRaw (SDelay d ty t) = stepNodeHash (stepNodeHash (stepNodeHash (stepNodeHash 7 (cast t)) (cast ty)) (lazyTag d.reason)) (originTag d.origin)
hashNodeRaw (SForce r t) = stepNodeHash (stepNodeHash 8 (cast t)) (lazyTag r)
hashNodeRaw (SPrim k) = stepNodeHash 9 (hashConstant k)
hashNodeRaw (SErased Placeholder) = 10
hashNodeRaw (SErased Impossible) = 11
hashNodeRaw (SErased (Dotted x)) = stepNodeHash 12 (cast x)
hashNodeRaw (SType u) = stepNodeHash 13 (cast (hashName u))

%inline
hashNode : NodeOf Nat -> Int
hashNode n = cast (prim__and_Bits64 (fmixNode64 (hashNodeRaw n)) 0x0FFFFFFFFFFFFFFF)

------------------------------------------------------------------------------
-- What a stored node holds
------------------------------------------------------------------------------

-- What a node holds, in the preorder `freeze` lays its location slots: a
-- local; a location beside its own, which a binder has; or a child, in a
-- scope so many variables deeper.
data Held : Type -> Type where
  AVar : Nat -> Held c
  ALoc : Held c
  AChild : (deeper : Nat) -> c -> Held c

piHeld : PiInfo c -> List (Held c) -> List (Held c)
piHeld (DefImplicit d) hs = AChild 0 d :: hs
piHeld _ hs = hs

binderHeld : SBinderOf c -> List (Held c) -> List (Held c)
binderHeld (BLam _ p ty) hs = piHeld p (AChild 0 ty :: hs)
binderHeld (BLet _ v ty) hs = AChild 0 v :: AChild 0 ty :: hs
binderHeld (BPi _ p ty) hs = piHeld p (AChild 0 ty :: hs)
binderHeld (BPVar _ p ty) hs = piHeld p (AChild 0 ty :: hs)
binderHeld (BPLet _ v ty) hs = AChild 0 v :: AChild 0 ty :: hs
binderHeld (BPVTy _ ty) hs = AChild 0 ty :: hs

heldBy : NodeOf c -> List (Held c)
heldBy (SLocal _ idx) = [AVar idx]
heldBy (SMeta _ _ cs) = map (AChild 0) cs
heldBy (SBind _ b sc) = ALoc :: binderHeld b [AChild 1 sc]
heldBy (SApp f x) = [AChild 0 f, AChild 0 x]
heldBy (SAs _ a p) = [AChild 0 a, AChild 0 p]
heldBy (SDelayed _ t) = [AChild 0 t]
heldBy (SDelay _ ty t) = [AChild 0 ty, AChild 0 t]
heldBy (SForce _ t) = [AChild 0 t]
heldBy (SErased (Dotted t)) = [AChild 0 t]
heldBy _ = []

||| A stored term without its locations: a node that holds its children,
||| each shared by its every occurrence.
export
data Stored : Type where
  Link : (node : NodeOf Stored) -> Stored

-- What reading found of a node: the location slots of its unfolding, its
-- own and its parts', and a bound, a number of variables that is enough for
-- a scope it is read in, not always the fewest: a local is below it, and a
-- child's is at most it, and one more in a binder's scope.
mutual
  data Laid : Stored -> (slots, bound : Nat) -> Type where
    IsLaid : AllLaid (heldBy node) m b -> Laid (Link node) (S m) b

  data AllLaid : List (Held Stored) -> (slots, bound : Nat) -> Type where
    LNil : AllLaid [] 0 b
    LVar : LT i b -> AllLaid hs m b -> AllLaid (AVar i :: hs) m b
    LLoc : AllLaid hs m b -> AllLaid (ALoc :: hs) (S m) b
    LChild : Laid c k e -> LTE e (d + b) -> AllLaid hs m b -> AllLaid (AChild d c :: hs) (k + m) b

||| A node while its arena is read, with its slots and its bound.
export
record Linked where
  constructor MkLinked
  stored : Stored
  slots : Nat
  bound : Nat
  0 laid : Laid stored slots bound

------------------------------------------------------------------------------
-- The arena
------------------------------------------------------------------------------

||| The locations of one definition's terms: each distinct one once, made
||| where the arena is read, each in its own locale, since a definition's
||| terms are not all its module's: the elaborator puts in terms made in
||| another module (an interface's default, an inlined solution), with their
||| locations there; and, for each slot, in the preorder of each term's
||| unfolding, the terms in the order they were frozen, which of them is
||| its, by its type, so a read of one checks nothing.
public export
record Places where
  constructor MkPlaces
  locationCount : Nat
  locations : Vector locationCount FC
  locCount : Nat
  locationAt : Vector locCount (Fin locationCount)

||| The location of a slot: the one the slot names.
locAt : (a : Places) -> (slot : Nat) -> (0 _ : LT slot (locCount a)) -> FC
locAt a slot below = index1 (locations a) (index1 (locationAt a) (natToFinLT slot))

||| A stored term in scope `vars`: its definition's locations, its node, the
||| slot its first location is at, and, as reading found them, that its
||| unfolding's locations are among them and that the scope bounds its
||| locals. Only `rootIn` makes one.
export
data Root : Scoped where
  MkRoot : (places : Places) -> (node : Stored) -> (slot : Nat) -> (0 laid : Laid node m b) ->
           (0 fits : LTE (slot + m) (locCount places)) -> (0 scoped : LTE b (length vars)) -> Root vars


------------------------------------------------------------------------------
-- Deciding what a file holds
------------------------------------------------------------------------------

-- A fact decided at run time, its proof erased.
data Holds : Type -> Type where
  Holding : (0 _ : p) -> Holds p

atMost : (x, y : Nat) -> Maybe (Holds (LTE x y))
atMost x y = case choose (x < S y) of
  Left below => Just (Holding (fromLteSucc (ltOpReflectsLT x (S y) below)))
  Right _ => Nothing

0 notBelow : (x, y : Nat) -> So (not (x < y)) -> LTE y x
notBelow _ Z _ = LTEZero
notBelow Z (S _) Oh impossible
notBelow (S x) (S y) above = LTESucc (notBelow x y above)

larger : (x, y : Nat) -> Subset Nat (\m => (LTE x m, LTE y m))
larger x y = case choose (x < y) of
  Left below => Element y (lteSuccLeft (ltOpReflectsLT x y below), reflexive)
  Right above => Element x (reflexive, notBelow x y above)

0 beyond : (d, e : Nat) -> LTE e (d + minus e d)
beyond Z e = rewrite minusZeroRight e in reflexive
beyond (S d) Z = LTEZero
beyond (S d) (S e) = LTESucc (beyond d e)

0 roomier : LTE b c -> AllLaid hs m b -> AllLaid hs m c
roomier more LNil = LNil
roomier more (LVar below hs) = LVar (transitive below more) (roomier more hs)
roomier more (LLoc hs) = LLoc (roomier more hs)
roomier more (LChild {d} laid within hs)
    = LChild laid (transitive within (plusLteMonotoneLeft d _ _ more)) (roomier more hs)

-- The slots and the bound of what a node holds.
record Sum (hs : List (Held Stored)) where
  constructor MkSum
  slots : Nat
  bound : Nat
  0 laid : AllLaid hs slots bound

nothing : Sum []
nothing = MkSum 0 0 LNil

child : (d : Nat) -> (c : Linked) -> Sum hs -> Sum (AChild d c.stored :: hs)
child d c (MkSum slots bound laid)
    = let Element b enough = larger (minus c.bound d) bound in
          MkSum (c.slots + slots) b
                (LChild c.laid (transitive (beyond d c.bound) (plusLteMonotoneLeft d _ _ (fst enough)))
                        (roomier (snd enough) laid))

children : (cs : List Linked) -> Sum (map (AChild 0) (map Linked.stored cs))
children [] = nothing
children (c :: cs) = child 0 c (children cs)

piSum : (p : PiInfo Linked) -> Sum hs -> Sum (piHeld (map Linked.stored p) hs)
piSum Implicit s = s
piSum Explicit s = s
piSum AutoImplicit s = s
piSum (DefImplicit d) s = child 0 d s

binderSum : SBinderOf Linked -> Sum hs -> (bnd : SBinderOf Stored ** Sum (binderHeld bnd hs))
binderSum (BLam c p ty) s = (BLam c (map stored p) ty.stored ** piSum p (child 0 ty s))
binderSum (BLet c v ty) s = (BLet c v.stored ty.stored ** child 0 v (child 0 ty s))
binderSum (BPi c p ty) s = (BPi c (map stored p) ty.stored ** piSum p (child 0 ty s))
binderSum (BPVar c p ty) s = (BPVar c (map stored p) ty.stored ** piSum p (child 0 ty s))
binderSum (BPLet c v ty) s = (BPLet c v.stored ty.stored ** child 0 v (child 0 ty s))
binderSum (BPVTy c ty) s = (BPVTy c ty.stored ** child 0 ty s)

whole : (nd : NodeOf Stored) -> Sum (heldBy nd) -> Linked
whole nd (MkSum m b laid) = MkLinked (Link nd) (S m) b (IsLaid laid)

linked : NodeOf Linked -> Linked
linked (SLocal l i) = whole (SLocal l i) (MkSum 0 (S i) (LVar reflexive LNil))
linked (SRef nt n) = whole (SRef nt n) nothing
linked (SMeta n i cs) = whole (SMeta n i (map stored cs)) (children cs)
linked (SBind x bnd sc)
    = let (bnd ** MkSum m b laid) = binderSum bnd (child 1 sc nothing) in
          whole (SBind x bnd sc.stored) (MkSum (S m) b (LLoc laid))
linked (SApp f x) = whole (SApp f.stored x.stored) (child 0 f (child 0 x nothing))
linked (SAs u a p) = whole (SAs u a.stored p.stored) (child 0 a (child 0 p nothing))
linked (SDelayed r t) = whole (SDelayed r t.stored) (child 0 t nothing)
linked (SDelay d ty t) = whole (SDelay d ty.stored t.stored) (child 0 ty (child 0 t nothing))
linked (SForce r t) = whole (SForce r t.stored) (child 0 t nothing)
linked (SPrim k) = whole (SPrim k) nothing
linked (SErased Placeholder) = whole (SErased Placeholder) nothing
linked (SErased Impossible) = whole (SErased Impossible) nothing
linked (SErased (Dotted t)) = whole (SErased (Dotted t.stored)) (child 0 t nothing)
linked (SType u) = whole (SType u) nothing

||| A node linked to its children, its slots and its bound worked out from
||| theirs. Nothing when it has more slots than its definition, which only a
||| damaged file's has: a child held twice counts twice, so without the limit
||| the count could double at each node.
export
link : (locCount : Nat) -> NodeOf Linked -> Maybe Linked
link locCount nd = let l = linked nd in if l.slots <= locCount then Just l else Nothing

------------------------------------------------------------------------------
-- Freezing
------------------------------------------------------------------------------

||| What freezing one definition has made so far: the nodes, by id; the table
||| that finds a node already made; and the locations, in preorder.
record Freezing where
  constructor MkFreezing
  made : Nat
  built : SnocList (NodeOf Nat)
  seen : IntMap (List (NodeOf Nat, Nat))
  located : Nat
  locations : SnocList FC

initial : Freezing
initial = MkFreezing Z [<] IntMap.empty Z [<]

||| Freezing one definition's terms into one arena.
export
record Freeze (a : Type) where
  constructor MkFreeze
  step : Freezing -> (Freezing, a)

export
Functor Freeze where
  map f (MkFreeze g) = MkFreeze (\st => let (st', x) = g st in (st', f x))

export
Applicative Freeze where
  pure x = MkFreeze (\st => (st, x))
  MkFreeze f <*> MkFreeze g
      = MkFreeze (\st => let (st1, h) = f st
                             (st2, x) = g st1 in
                             (st2, h x))

export
Monad Freeze where
  MkFreeze g >>= k = MkFreeze (\st => let (st1, x) = g st in step (k x) st1)

%prefix_record_projections off

||| A frozen term's place in its arena, as its TTC holds it: its node's id
||| and its first location's slot. A reader makes it a root of the arena it
||| reads (`rootIn`).
public export
record Pos (vars : Scope) where
  constructor MkPos
  node : Nat
  slot : Nat

%prefix_record_projections on

-- The node's id: the one already made if there is one, or a new one.
intern : NodeOf Nat -> Freezing -> (Freezing, Nat)
intern n st
    = let h = hashNode n
          alike = fromMaybe [] (IntMap.lookup h st.seen) in
      case lookupBy eqNode n alike of
           Just i => (st, i)
           Nothing => ({ made $= S, built $= (:< n), seen $= IntMap.insert h ((n, st.made) :: alike) } st, st.made)

-- An occurrence's location, the next in preorder.
locate : FC -> Freezing -> Freezing
locate fc = { located $= S, locations $= (:< fc) }

-- Each kind of node that holds terms is frozen by a function of its own,
-- so that every recursive call is on a part of its argument. A node's
-- location is recorded before its children's, and a binder's after its
-- node's, which is the preorder `decode` reads.
mutual
  frozenPi : PiInfo (Term vars) -> Freezing -> (Freezing, PiInfo Nat)
  frozenPi Implicit st = (st, Implicit)
  frozenPi Explicit st = (st, Explicit)
  frozenPi AutoImplicit st = (st, AutoImplicit)
  frozenPi (DefImplicit t) st = DefImplicit <$> frozenTerm t st

  frozenBinder : Binder (Term vars) -> Freezing -> (Freezing, SBinderOf Nat)
  frozenBinder (Lam fc c p ty) st
      = let (st, p) = frozenPi p (locate fc st) in BLam c p <$> frozenTerm ty st
  frozenBinder (Let fc c v ty) st
      = let (st, v) = frozenTerm v (locate fc st) in BLet c v <$> frozenTerm ty st
  frozenBinder (Pi fc c p ty) st
      = let (st, p) = frozenPi p (locate fc st) in BPi c p <$> frozenTerm ty st
  frozenBinder (PVar fc c p ty) st
      = let (st, p) = frozenPi p (locate fc st) in BPVar c p <$> frozenTerm ty st
  frozenBinder (PLet fc c v ty) st
      = let (st, v) = frozenTerm v (locate fc st) in BPLet c v <$> frozenTerm ty st
  frozenBinder (PVTy fc c ty) st = BPVTy c <$> frozenTerm ty (locate fc st)

  frozenTerms : List (Term vars) -> Freezing -> (Freezing, List Nat)
  frozenTerms [] st = (st, [])
  frozenTerms (t :: ts) st = let (st, i) = frozenTerm t st in (i ::) <$> frozenTerms ts st

  frozenTerm : Term vars -> Freezing -> (Freezing, Nat)
  frozenTerm (Local fc l idx _) st = intern (SLocal l idx) (locate fc st)
  frozenTerm (Ref fc nt n) st = intern (SRef nt n) (locate fc st)
  frozenTerm (Meta fc n i args) st
      = let (st, is) = frozenTerms args (locate fc st) in intern (SMeta n (Just i) is) st
  frozenTerm (Bind fc x b sc) st
      = let (st, b) = frozenBinder b (locate fc st)
            (st, s) = frozenTerm sc st in intern (SBind x b s) st
  frozenTerm (App fc f a) st
      = let (st, i) = frozenTerm f (locate fc st)
            (st, j) = frozenTerm a st in intern (SApp i j) st
  -- A hole its clause has bound names nothing outside the clause.
  frozenTerm (As _ _ (Meta _ (PV _ _) _ _) p) st = frozenTerm p st
  frozenTerm (As fc u a p) st
      = let (st, i) = frozenTerm a (locate fc st)
            (st, j) = frozenTerm p st in intern (SAs u i j) st
  frozenTerm (TDelayed fc r t) st
      = let (st, i) = frozenTerm t (locate fc st) in intern (SDelayed r i) st
  frozenTerm (TDelay fc d ty t) st
      = let (st, i) = frozenTerm ty (locate fc st)
            (st, j) = frozenTerm t st in intern (SDelay d i j) st
  frozenTerm (TForce fc r t) st
      = let (st, i) = frozenTerm t (locate fc st) in intern (SForce r i) st
  frozenTerm (PrimVal fc k) st = intern (SPrim k) (locate fc st)
  frozenTerm (Erased fc Placeholder) st = intern (SErased Placeholder) (locate fc st)
  frozenTerm (Erased fc Impossible) st = intern (SErased Impossible) (locate fc st)
  frozenTerm (Erased fc (Dotted t)) st
      = let (st, i) = frozenTerm t (locate fc st) in intern (SErased (Dotted i)) st
  frozenTerm (TType fc u) st = intern (SType u) (locate fc st)

||| A term frozen into the definition's arena, every subterm the arena
||| already holds shared: its place there.
export
freeze : Term vars -> Freeze (Pos vars)
freeze tm = MkFreeze (\st => (\i => MkPos i st.located) <$> frozenTerm tm st)

%prefix_record_projections off

||| What freezing a definition's terms made, as its TTC holds it: the nodes,
||| by id, each after its children; and the locations, one for each slot, in
||| preorder.
public export
record FrozenTerms where
  constructor MkFrozenTerms
  nodeCount : Nat
  nodes : List (NodeOf Nat)
  locCount : Nat
  locations : List FC

%prefix_record_projections on

||| A definition's terms frozen into one arena: the arena's columns, and
||| the places in it of the terms.
export
frozenArena : Freeze a -> (FrozenTerms, a)
frozenArena (MkFreeze run)
    = let (st, x) = run initial in
          (MkFrozenTerms st.made (st.built <>> []) st.located (st.locations <>> []), x)

------------------------------------------------------------------------------
-- Reading an arena
------------------------------------------------------------------------------

0 atLength : (s : SizeOf vars) -> size s = length vars
atLength {vars} (MkSizeOf _ h) = hasLengthUnique h (hasLength vars)

||| The root of a node, its first location at a slot, in a scope of `s`
||| variables. Nothing when the locations or the scope do not hold its term's,
||| which only a file this compiler did not write gives.
export
rootIn : Places -> Linked -> SizeOf vars -> (slot : Nat) -> Maybe (Root vars)
rootIn places (MkLinked node slots bound laid) s slot
    = do Holding fits <- atMost (slot + slots) (locCount places)
         Holding scoped <- atMost bound (size s)
         pure (MkRoot places node slot laid fits (rewrite sym (atLength s) in scoped))

------------------------------------------------------------------------------
-- Decoding
------------------------------------------------------------------------------

-- The name at a place below the length of a scope. The bound is the
-- evidence `LT`, whose steps follow the place down the scope.
0 nameBelow : {0 vars : List a} -> {0 idx : Nat} -> HasLength n vars -> LT idx n -> a
nameBelow Z LTEZero impossible
nameBelow Z (LTESucc _) impossible
nameBelow {vars = x :: _} {idx = Z} (S _) _ = x
nameBelow {idx = S k} (S p) (LTESucc lt) = nameBelow p lt

-- A place below the length of a scope is a variable of it.
0 inScope : {0 idx : Nat} -> (h : HasLength n vars) -> (lt : LT idx n) ->
            IsVar (nameBelow h lt) idx vars
inScope Z LTEZero impossible
inScope Z (LTESucc _) impossible
inScope {idx = Z} (S _) _ = First
inScope {idx = S k} (S p) (LTESucc lt) = Later (inScope p lt)

-- Where a decode stands in a node of bound `b`: the slot of the next thing
-- the node holds, and, erased, what was found of those left (`hs`): that
-- they and the `r` slots after the node are among the locations.
record Rest (a : Places) (b : Nat) (hs : List (Held Stored)) (r : Nat) where
  constructor MkRest
  slot : Nat
  0 m : Nat
  0 laid : AllLaid hs m b
  0 fits : LTE (slot + (m + r)) (locCount a)

-- The slot after a node, the `r` slots from it among the locations.
After : Places -> Nat -> Type
After a r = Subset Nat (\slot => LTE (slot + r) (locCount a))

0 noneLeft : AllLaid [] m b -> m = 0
noneLeft LNil = Refl

past : Rest a b [] r -> After a r
past (MkRest slot m laid fits) = Element slot (replace {p = \k => LTE (slot + (k + r)) (locCount a)} (noneLeft laid) fits)

0 ownSlot : LTE (slot + S r) l -> (LT slot l, LTE (S slot + r) l)
ownSlot fits = let fits' = replace {p = \k => LTE k l} (sym (plusSuccRightSucc slot r)) fits in
                   (transitive (LTESucc (lteAddRight slot)) fits', fits')

-- What was found of a list's first part, and of the rest.
0 firstVar : AllLaid (AVar i :: hs) m b -> LT i b
firstVar (LVar below _) = below

0 afterVar : AllLaid (AVar i :: hs) m b -> AllLaid hs m b
afterVar (LVar _ hs) = hs

0 afterLoc : AllLaid (ALoc :: hs) m b -> (k ** (AllLaid hs k b, m = S k))
afterLoc (LLoc hs) = (_ ** (hs, Refl))

record Front (d : Nat) (c : Stored) (hs : List (Held Stored)) (m, b : Nat) where
  constructor MkFront
  {k, e, rest : Nat}
  laid : Laid c k e
  within : LTE e (d + b)
  others : AllLaid hs rest b
  whole : m = k + rest

0 front : AllLaid (AChild d c :: hs) m b -> Front d c hs m b
front (LChild c within hs) = MkFront c within hs Refl

-- Decoding a stored term is a recursion over its nodes, the slots in
-- preorder, so that each decode gives, with its term, the slot after it,
-- where the next one starts; each location read is there, and each local is
-- in its scope, as reading found.
mutual
  decodeChild : (a : Places) -> {0 hs : List (Held Stored)} -> (0 vars : Scope) -> (d : Nat) -> (c : Stored) ->
          (0 _ : LTE (d + b) (length vars)) -> Rest a b (AChild d c :: hs) r -> (Term vars, Rest a b hs r)
  decodeChild a vars d c scoped (MkRest slot m laid fits)
      = let 0 f = front laid
            (t, Element next left) = decodeNode a vars c f.laid (transitive f.within scoped) slot
                                                (replace {p = \j => LTE (slot + j) (locCount a)}
                                                         (trans (cong (+ r) f.whole) (sym (plusAssociative f.k f.rest r))) fits) in
            (t, MkRest next f.rest f.others left)

  -- A list's terms, the ones before them in `ts`, last first.
  decodeAll : (a : Places) -> (0 vars : Scope) -> (cs : List Stored) -> (0 _ : LTE b (length vars)) ->
              (ts : List (Term vars)) -> Rest a b (map (AChild 0) cs) r -> (List (Term vars), Rest a b [] r)
  decodeAll a vars [] scoped ts l = (reverse ts, l)
  decodeAll a vars (c :: cs) scoped ts l
      = let (t, l) = decodeChild a vars 0 c scoped l in decodeAll a vars cs scoped (t :: ts) l

  decodePi : (a : Places) -> {0 hs : List (Held Stored)} -> (0 vars : Scope) -> (p : PiInfo Stored) ->
             (0 _ : LTE b (length vars)) -> Rest a b (piHeld p hs) r -> (PiInfo (Term vars), Rest a b hs r)
  decodePi a vars Implicit scoped l = (Implicit, l)
  decodePi a vars Explicit scoped l = (Explicit, l)
  decodePi a vars AutoImplicit scoped l = (AutoImplicit, l)
  decodePi a vars (DefImplicit d) scoped l = let (t, l) = decodeChild a vars 0 d scoped l in (DefImplicit t, l)

  decodeBinder : (a : Places) -> {0 hs : List (Held Stored)} -> (0 vars : Scope) -> FC -> (bnd : SBinderOf Stored) ->
                 (0 _ : LTE b (length vars)) -> Rest a b (binderHeld bnd hs) r -> (Binder (Term vars), Rest a b hs r)
  decodeBinder a vars fc (BLam c p ty) scoped l
      = let (p, l) = decodePi a vars p scoped l
            (ty, l) = decodeChild a vars 0 ty scoped l in (Lam fc c p ty, l)
  decodeBinder a vars fc (BLet c v ty) scoped l
      = let (v, l) = decodeChild a vars 0 v scoped l
            (ty, l) = decodeChild a vars 0 ty scoped l in (Let fc c v ty, l)
  decodeBinder a vars fc (BPi c p ty) scoped l
      = let (p, l) = decodePi a vars p scoped l
            (ty, l) = decodeChild a vars 0 ty scoped l in (Pi fc c p ty, l)
  decodeBinder a vars fc (BPVar c p ty) scoped l
      = let (p, l) = decodePi a vars p scoped l
            (ty, l) = decodeChild a vars 0 ty scoped l in (PVar fc c p ty, l)
  decodeBinder a vars fc (BPLet c v ty) scoped l
      = let (v, l) = decodeChild a vars 0 v scoped l
            (ty, l) = decodeChild a vars 0 ty scoped l in (PLet fc c v ty, l)
  decodeBinder a vars fc (BPVTy c ty) scoped l
      = let (ty, l) = decodeChild a vars 0 ty scoped l in (PVTy fc c ty, l)

  decodeNode : (a : Places) -> (0 vars : Scope) -> (c : Stored) -> (0 _ : Laid c m b) -> (0 _ : LTE b (length vars)) ->
               (slot : Nat) -> (0 _ : LTE (slot + (m + r)) (locCount a)) -> (Term vars, After a r)
  decodeNode a vars (Link nd) (IsLaid laid) scoped slot fits
      = let 0 own = ownSlot fits in
            decodeAt a vars scoped (locAt a slot (fst own)) nd (MkRest (S slot) _ laid (snd own))

  decodeAt : (a : Places) -> (0 vars : Scope) -> (0 _ : LTE b (length vars)) ->
             FC -> (nd : NodeOf Stored) -> Rest a b (heldBy nd) r -> (Term vars, After a r)
  decodeAt a vars scoped fc (SLocal l idx) l'
      = let 0 below = transitive (firstVar l'.laid) scoped in
            (Local {name = nameBelow (hasLength vars) below} fc l idx (inScope (hasLength vars) below), past (MkRest l'.slot l'.m (afterVar l'.laid) l'.fits))
  decodeAt a vars scoped fc (SRef nt n) l = (Ref fc nt n, past l)
  decodeAt a vars scoped fc (SMeta n i cs) l
      = let (args, l) = decodeAll a vars cs scoped [] l in
            (maybe (apply fc (Ref fc Func n) args) (\at => Meta fc n at args) i, past l)
  decodeAt a vars scoped fc (SBind x bnd sc) (MkRest slot m laid fits)
      = let 0 rest = afterLoc laid
            0 own = ownSlot (replace {p = \k => LTE (slot + (k + r)) (locCount a)} (snd (snd rest)) fits)
            (b, l) = decodeBinder a vars (locAt a slot (fst own)) bnd scoped (MkRest (S slot) (fst rest) (fst (snd rest)) (snd own))
            (t, l) = decodeChild a (x :: vars) 1 sc (LTESucc scoped) l in (Bind fc x b t, past l)
  decodeAt a vars scoped fc (SApp f x) l
      = let (f, l) = decodeChild a vars 0 f scoped l
            (x, l) = decodeChild a vars 0 x scoped l in (App fc f x, past l)
  decodeAt a vars scoped fc (SAs u p t) l
      = let (p, l) = decodeChild a vars 0 p scoped l
            (t, l) = decodeChild a vars 0 t scoped l in (As fc u p t, past l)
  decodeAt a vars scoped fc (SDelayed r t) l = let (t, l) = decodeChild a vars 0 t scoped l in (TDelayed fc r t, past l)
  decodeAt a vars scoped fc (SDelay d ty t) l
      = let (ty, l) = decodeChild a vars 0 ty scoped l
            (t, l) = decodeChild a vars 0 t scoped l in (TDelay fc d ty t, past l)
  decodeAt a vars scoped fc (SForce r t) l = let (t, l) = decodeChild a vars 0 t scoped l in (TForce fc r t, past l)
  decodeAt a vars scoped fc (SPrim k) l = (PrimVal fc k, past l)
  decodeAt a vars scoped fc (SErased Placeholder) l = (Erased fc Placeholder, past l)
  decodeAt a vars scoped fc (SErased Impossible) l = (Erased fc Impossible, past l)
  decodeAt a vars scoped fc (SErased (Dotted t)) l = let (t, l) = decodeChild a vars 0 t scoped l in (Erased fc (Dotted t), past l)
  decodeAt a vars scoped fc (SType u) l = (TType fc u, past l)

||| The term a root stands for, with its locations, in its own scope.
export
decode : (0 _ : SizeOf vars) -> Root vars -> Term vars
decode {vars} _ (MkRoot a c slot laid fits scoped)
    = fst (decodeNode {r = 0} a vars c laid scoped slot
                      (replace {p = \k => LTE (slot + k) (locCount a)} (sym (plusZeroRightNeutral _)) fits))

export
{vars : _} -> Show (Root vars) where
  show r = show (decode (mkSizeOf vars) r)

------------------------------------------------------------------------------
-- What a type computes
------------------------------------------------------------------------------

||| What a type computes once its arguments are given, as far as normalising
||| a type asks of it: a universe; a function of no arguments, which may
||| stand for a type; an application of a type constructor; or anything
||| else.
public export
data ResultHead = HeadUniverse | HeadAlias Name | HeadFamily Name | HeadOther

||| What a live type computes: the head of its result, once every
||| Π-binder is gone.
export
resultHead : Term vars -> ResultHead
resultHead (Bind _ _ (Pi {}) sc) = resultHead sc
resultHead (TType {}) = HeadUniverse
resultHead (Ref _ Func n) = HeadAlias n
resultHead tm = case getFn tm of
                     Ref _ (TyCon _) tn => HeadFamily tn
                     _ => HeadOther

-- The head of an application's spine and of a type's result, read off the
-- nodes without decoding them.
spineHead : Stored -> ResultHead
spineHead (Link (SApp f _)) = spineHead f
spineHead (Link (SRef (TyCon _) tn)) = HeadFamily tn
spineHead _ = HeadOther

afterPis : Stored -> ResultHead
afterPis (Link (SBind _ (BPi _ _ _) sc)) = afterPis sc
afterPis (Link (SType _)) = HeadUniverse
afterPis (Link (SRef Func n)) = HeadAlias n
afterPis c = spineHead c

||| What a stored type computes, as `resultHead` says of the live one, read
||| off its nodes without decoding it.
export
storedHead : Root vars -> ResultHead
storedHead (MkRoot _ c _ _ _ _) = afterPis c
