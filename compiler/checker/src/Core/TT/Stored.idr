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
||| the nodes made before it. A shared node can have many locations. The
||| reader makes each distinct location once and resolves the TTC's row
||| numbers to those shared values in occurrence order. Each decoded node
||| takes its location directly from that column. Definitions refer to one
||| another by name, never by a node of another arena, so nothing is shared
||| across definitions and no column grows under a read.
|||
||| A linked node keeps how many location slots its unfolding takes and how
||| many variables bound its locals, both worked out of its children's as it
||| is linked to them (`link`). `rootIn` checks the two, once, where the file
||| is read: a root's slots are among the locations, and its scope holds its
||| locals. A decode then takes exactly the slots counted, which its type
||| says, and checks nothing.
module Core.TT.Stored

import Core.TT

import Array

import Data.Fin
import Data.List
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

||| Kind of a Pi-shaped binder (`Lam`, `Pi`, `PVar`).
public export
data PiKind = KLam | KPi | KPVar

||| Kind of a Let-shaped binder (`Let`, `PLet`).
public export
data LetKind = KLet | KPLet

public export
piKindTag : PiKind -> Int
piKindTag KLam  = 0
piKindTag KPi   = 2
piKindTag KPVar = 3

public export
letKindTag : LetKind -> Int
letKindTag KLet  = 1
letKindTag KPLet = 4

||| A binder of a stored term without its location, collapsed to its 3
||| structural shapes; its terms are the nodes below it.
public export
data SBinderOf : Type -> Type where
  BPiLike  : PiKind  -> RigCount -> PiInfo c -> (ty : c) -> SBinderOf c
  BLetLike : LetKind -> RigCount -> (val : c) -> (ty : c) -> SBinderOf c
  BPVTy    : RigCount -> (ty : c) -> SBinderOf c

public export
splitBinder : Binder c -> (FC, SBinderOf c)
splitBinder (Lam fc c p ty)  = (fc, BPiLike KLam c p ty)
splitBinder (Let fc c v ty)  = (fc, BLetLike KLet c v ty)
splitBinder (Pi fc c p ty)   = (fc, BPiLike KPi c p ty)
splitBinder (PVar fc c p ty) = (fc, BPiLike KPVar c p ty)
splitBinder (PLet fc c v ty) = (fc, BLetLike KPLet c v ty)
splitBinder (PVTy fc c ty)   = (fc, BPVTy c ty)

public export
joinBinder : FC -> SBinderOf c -> Binder c
joinBinder fc (BPiLike KLam c p ty)  = Lam fc c p ty
joinBinder fc (BPiLike KPi c p ty)   = Pi fc c p ty
joinBinder fc (BPiLike KPVar c p ty) = PVar fc c p ty
joinBinder fc (BLetLike KLet c v ty)  = Let fc c v ty
joinBinder fc (BLetLike KPLet c v ty) = PLet fc c v ty
joinBinder fc (BPVTy c ty)            = PVTy fc c ty

||| A node of a stored term without its location, its children by id while a
||| definition is frozen, and the nodes themselves once it is read.
public export
data NodeOf : Type -> Type where
  SLocal : (isLet : Maybe Bool) -> (ix : Ix) -> NodeOf c
  SRef : NameType -> Name -> NodeOf c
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
eqBinder (BPiLike k c p ty) (BPiLike k' c' p' ty') = ty == ty' && piKindTag k == piKindTag k' && c == c' && p == p'
eqBinder (BLetLike k c v ty) (BLetLike k' c' v' ty') = v == v' && ty == ty' && letKindTag k == letKindTag k' && c == c'
eqBinder (BPVTy c ty) (BPVTy c' ty') = ty == ty' && c == c'
eqBinder _ _ = False

-- Two constants are one where conversion finds them one: `==` on constants
-- tells 0.0 from -0.0, so neither is stored in the other's place.
eqNode : NodeOf Nat -> NodeOf Nat -> Bool
eqNode (SApp f a) (SApp f' a') = f == f' && a == a'
eqNode (SLocal l i) (SLocal l' i') = i == i' && l == l'
eqNode (SRef nt n) (SRef nt' n') = eqNameType nt nt' && n == n'
eqNode (SBind x b s) (SBind x' b' s') = s == s' && eqBinder b b' && x == x'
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
hashBinder (BPiLike k c p ty) = stepNodeHash (stepNodeHash (stepNodeHash (cast (piKindTag k)) (cast ty)) (rigTag c)) (hashPiInfo p)
hashBinder (BLetLike k c v ty) = stepNodeHash (stepNodeHash (stepNodeHash (cast (letKindTag k)) (cast v)) (cast ty)) (rigTag c)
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

hashNodeRaw : NodeOf Nat -> Bits64
hashNodeRaw (SApp f a) = stepNodeHash (stepNodeHash 4 (cast f)) (cast a)
hashNodeRaw (SLocal Nothing (MkIx i)) = stepNodeHash (stepNodeHash 0 (cast i)) 0
hashNodeRaw (SLocal (Just False) (MkIx i)) = stepNodeHash (stepNodeHash 0 (cast i)) 1
hashNodeRaw (SLocal (Just True) (MkIx i)) = stepNodeHash (stepNodeHash 0 (cast i)) 2
hashNodeRaw (SRef nt n) = stepNodeHash (stepNodeHash 1 (cast (hashName n))) (hashNameType nt)
hashNodeRaw (SBind x b s) = stepNodeHash (stepNodeHash (stepNodeHash 3 (cast s)) (hashBinder b)) (cast (hashName x))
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

mutual
  -- An admitted child keeps just its node. Its counted slots remain available
  -- to prove decoding fits, even after the loader's running counts are gone.
  data Child : Type where
    Keep : (node : NodeOf Child) -> (0 slots : Nat) ->
           (0 counted : slots = S (onto (parts node) 0)) -> Child

  0 slotsOf : Child -> Nat
  slotsOf (Keep _ s _) = s

  0 parts : NodeOf Child -> List Nat
  parts (SBind _ b sc) = 1 :: binderParts b [slotsOf sc]
  parts (SApp f x) = [slotsOf f, slotsOf x]
  parts (SAs _ a p) = [slotsOf a, slotsOf p]
  parts (SDelayed _ t) = [slotsOf t]
  parts (SDelay _ ty t) = [slotsOf ty, slotsOf t]
  parts (SForce _ t) = [slotsOf t]
  parts (SErased (Dotted t)) = [slotsOf t]
  parts _ = []

  0 binderParts : SBinderOf Child -> List Nat -> List Nat
  binderParts (BPiLike _ _ p ty) ps = piParts p (slotsOf ty :: ps)
  binderParts (BLetLike _ _ v ty) ps = slotsOf v :: slotsOf ty :: ps
  binderParts (BPVTy _ ty) ps = slotsOf ty :: ps

  0 piParts : PiInfo Child -> List Nat -> List Nat
  piParts (DefImplicit d) ps = slotsOf d :: ps
  piParts _ ps = ps

  0 onto : List Nat -> (after : Nat) -> Nat
  onto [] after = after
  onto (slots :: ps) after = slots + onto ps after

export
record Linked where
  constructor MkLinked
  node : NodeOf Child
  slots : Nat
  bound : Nat
  0 counted : slots = S (onto (parts node) 0)

child : Linked -> Child
child c = Keep c.node c.slots c.counted

packNode : NodeOf Linked -> Linked
packNode (SLocal l ix) = MkLinked (SLocal l ix) 1 (S (ixNat ix)) Refl
packNode (SRef t n) = MkLinked (SRef t n) 1 0 Refl
packNode (SPrim k) = MkLinked (SPrim k) 1 0 Refl
packNode (SType n) = MkLinked (SType n) 1 0 Refl
packNode (SErased Placeholder) = MkLinked (SErased Placeholder) 1 0 Refl
packNode (SErased Impossible) = MkLinked (SErased Impossible) 1 0 Refl
packNode (SApp f x) = MkLinked (SApp (child f) (child x)) (S (f.slots + (x.slots + 0))) (max f.bound x.bound) Refl
packNode (SAs u f x) = MkLinked (SAs u (child f) (child x)) (S (f.slots + (x.slots + 0))) (max f.bound x.bound) Refl
packNode (SDelay d f x) = MkLinked (SDelay d (child f) (child x)) (S (f.slots + (x.slots + 0))) (max f.bound x.bound) Refl
packNode (SDelayed r x) = MkLinked (SDelayed r (child x)) (S (x.slots + 0)) x.bound Refl
packNode (SForce r x) = MkLinked (SForce r (child x)) (S (x.slots + 0)) x.bound Refl
packNode (SErased (Dotted x)) = MkLinked (SErased (Dotted (child x))) (S (x.slots + 0)) x.bound Refl
packNode (SBind x b sc) = bindNode b
  where
    bindNode : SBinderOf Linked -> Linked
    bindNode (BPiLike k c (DefImplicit d) ty) =
      MkLinked (SBind x (BPiLike k c (DefImplicit (child d)) (child ty)) (child sc)) (S (S (d.slots + (ty.slots + (sc.slots + 0))))) (max d.bound (max ty.bound (minus sc.bound 1))) Refl
    bindNode (BLetLike k c v ty) =
      MkLinked (SBind x (BLetLike k c (child v) (child ty)) (child sc)) (S (S (v.slots + (ty.slots + (sc.slots + 0))))) (max v.bound (max ty.bound (minus sc.bound 1))) Refl
    bindNode (BPVTy c ty) =
      MkLinked (SBind x (BPVTy c (child ty)) (child sc)) (S (S (ty.slots + (sc.slots + 0)))) (max ty.bound (minus sc.bound 1)) Refl
    bindNode (BPiLike k c Implicit ty) =
      MkLinked (SBind x (BPiLike k c Implicit (child ty)) (child sc)) (S (S (ty.slots + (sc.slots + 0)))) (max ty.bound (minus sc.bound 1)) Refl
    bindNode (BPiLike k c Explicit ty) =
      MkLinked (SBind x (BPiLike k c Explicit (child ty)) (child sc)) (S (S (ty.slots + (sc.slots + 0)))) (max ty.bound (minus sc.bound 1)) Refl
    bindNode (BPiLike k c AutoImplicit ty) =
      MkLinked (SBind x (BPiLike k c AutoImplicit (child ty)) (child sc)) (S (S (ty.slots + (sc.slots + 0)))) (max ty.bound (minus sc.bound 1)) Refl

||| A repeated child consumes its slots on each occurrence.
export
link : (locCount : Nat) -> NodeOf Linked -> Maybe Linked
link locCount nd = let l = packNode nd in if l.slots <= locCount then Just l else Nothing

------------------------------------------------------------------------------
-- The arena
------------------------------------------------------------------------------

||| One location per occurrence, in preorder across the frozen terms.
||| Each retains its own locale, including imported defaults and solutions.
public export
record Places where
  constructor MkPlaces
  locCount : Nat
  locations : Vector locCount FC

-- A place among the locations, with `left` more of them from it.
record At (a : Places) (left : Nat) where
  constructor MkAt
  slot : Nat
  0 fits : LTE (slot + left) (locCount a)

next : (a : Places) -> At a (S left) -> (FC, At a left)
next {left} a (MkAt slot fits)
    = let 0 past : LTE (S slot + left) (locCount a) = rewrite plusSuccRightSucc slot left in fits in
          (index1 (locations a) (natToFinLT slot {prf = transitive (lteAddRight (S slot)) past}), MkAt (S slot) past)

||| A stored term in scope `vars`: its definition's locations, its node, and
||| the place its first location is at. Only `rootIn` makes one, which checks
||| that the scope bounds the node's locals.
export
data Root : Scoped where
  MkRoot : (places : Places) -> (node : Child) -> At places (slotsOf node) -> Root vars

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
      = let (st, p) = frozenPi p (locate fc st) in BPiLike KLam c p <$> frozenTerm ty st
  frozenBinder (Let fc c v ty) st
      = let (st, v) = frozenTerm v (locate fc st) in BLetLike KLet c v <$> frozenTerm ty st
  frozenBinder (Pi fc c p ty) st
      = let (st, p) = frozenPi p (locate fc st) in BPiLike KPi c p <$> frozenTerm ty st
  frozenBinder (PVar fc c p ty) st
      = let (st, p) = frozenPi p (locate fc st) in BPiLike KPVar c p <$> frozenTerm ty st
  frozenBinder (PLet fc c v ty) st
      = let (st, v) = frozenTerm v (locate fc st) in BLetLike KPLet c v <$> frozenTerm ty st
  frozenBinder (PVTy fc c ty) st = BPVTy c <$> frozenTerm ty (locate fc st)

  -- A function's node applied to its arguments, their applications located.
  frozenSpine : (fn : Nat) -> List (Term vars) -> Freezing -> (Freezing, Nat)
  frozenSpine fn [] st = (st, fn)
  frozenSpine fn (t :: ts) st
      = let (st, i) = frozenTerm t st
            (st, fn) = intern (SApp fn i) st in frozenSpine fn ts st

  frozenTerm : Term vars -> Freezing -> (Freezing, Nat)
  frozenTerm (Local fc l ix) st = intern (SLocal l ix) (locate fc st)
  frozenTerm (Ref fc nt n) st = intern (SRef nt n) (locate fc st)
  -- What a definition leaves unsolved is a name it is applied to, as
  -- `apply` builds the application.
  frozenTerm (Meta fc n _ args) st
      = let (st, fn) = intern (SRef Func n) (locate fc (foldl (\st, _ => locate fc st) st args)) in
            frozenSpine fn args st
  frozenTerm (Bind fc x b sc) st
      = let (st, b) = frozenBinder b (locate fc st)
            (st, s) = frozenTerm sc st in intern (SBind x b s) st
  frozenTerm (App fc f a) st
      = let (st, i) = frozenTerm f (locate fc st)
            (st, j) = frozenTerm a st in intern (SApp i j) st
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

export
rootIn : Places -> Linked -> SizeOf vars -> (slot : Nat) -> Maybe (Root vars)
rootIn places node s slot = case choose (slot + node.slots < S (locCount places)) of
  Left fits => if node.bound <= s.sizeNat
                  then Just (MkRoot places (child node) (MkAt slot (fromLteSucc (ltOpReflectsLT _ _ fits))))
                  else Nothing
  Right _ => Nothing

------------------------------------------------------------------------------
-- Decoding
------------------------------------------------------------------------------

0 ontoMore : (ps : List Nat) -> onto ps 0 + r = onto ps r
ontoMore [] = Refl
ontoMore (n :: ps) = trans (sym (plusAssociative n (onto ps 0) r)) (cong (n +) (ontoMore ps))

-- Decoding a stored term is a recursion over its nodes, the slots in
-- preorder: each decode takes its own slots off the front, and gives, with its
-- term, the place after them, where the next one starts.
mutual
  decodeNode : (a : Places) -> (0 vars : Scope) -> (c : Child) -> At a (slotsOf c + r) -> (Term vars, At a r)
  decodeNode a vars (Keep nd _ counted) at
      = let (fc, at) = next a (replace {p = At a} (trans (cong (+ r) counted) (cong S (ontoMore (parts nd)))) at) in
            decodeAt a vars fc nd at

  decodePi : (a : Places) -> (0 vars : Scope) -> (p : PiInfo Child) ->
             At a (onto (piParts p ps) r) -> (PiInfo (Term vars), At a (onto ps r))
  decodePi a vars Implicit at = (Implicit, at)
  decodePi a vars Explicit at = (Explicit, at)
  decodePi a vars AutoImplicit at = (AutoImplicit, at)
  decodePi a vars (DefImplicit d) at = let (t, at) = decodeNode a vars d at in (DefImplicit t, at)

  decodeBinder : (a : Places) -> (0 vars : Scope) -> (bnd : SBinderOf Child) ->
                 At a (onto (binderParts bnd ps) r) -> (SBinderOf (Term vars), At a (onto ps r))
  decodeBinder a vars (BPiLike k c p ty) at
      = let (p, at) = decodePi a vars p at
            (ty, at) = decodeNode a vars ty at in (BPiLike k c p ty, at)
  decodeBinder a vars (BLetLike k c v ty) at
      = let (v, at) = decodeNode a vars v at
            (ty, at) = decodeNode a vars ty at in (BLetLike k c v ty, at)
  decodeBinder a vars (BPVTy c ty) at = let (ty, at) = decodeNode a vars ty at in (BPVTy c ty, at)

  decodeAt : (a : Places) -> (0 vars : Scope) -> FC -> (nd : NodeOf Child) ->
             At a (onto (parts nd) r) -> (Term vars, At a r)
  decodeAt a vars fc (SLocal l ix) at = (Local fc l ix, at)
  decodeAt a vars fc (SRef nt n) at = (Ref fc nt n, at)
  decodeAt a vars fc (SBind x bnd sc) at
      = let (bfc, at) = next a at
            (b, at) = decodeBinder a vars bnd at
            (t, at) = decodeNode a (x :: vars) sc at in (Bind fc x (joinBinder bfc b) t, at)
  decodeAt a vars fc (SApp f x) at
      = let (f, at) = decodeNode a vars f at
            (x, at) = decodeNode a vars x at in (App fc f x, at)
  decodeAt a vars fc (SAs u p t) at
      = let (p, at) = decodeNode a vars p at
            (t, at) = decodeNode a vars t at in (As fc u p t, at)
  decodeAt a vars fc (SDelayed r t) at = let (t, at) = decodeNode a vars t at in (TDelayed fc r t, at)
  decodeAt a vars fc (SDelay d ty t) at
      = let (ty, at) = decodeNode a vars ty at
            (t, at) = decodeNode a vars t at in (TDelay fc d ty t, at)
  decodeAt a vars fc (SForce r t) at = let (t, at) = decodeNode a vars t at in (TForce fc r t, at)
  decodeAt a vars fc (SPrim k) at = (PrimVal fc k, at)
  decodeAt a vars fc (SErased Placeholder) at = (Erased fc Placeholder, at)
  decodeAt a vars fc (SErased Impossible) at = (Erased fc Impossible, at)
  decodeAt a vars fc (SErased (Dotted t)) at = let (t, at) = decodeNode a vars t at in (Erased fc (Dotted t), at)
  decodeAt a vars fc (SType u) at = (TType fc u, at)

||| The term a root stands for, with its locations, in its own scope.
export
decode : (0 _ : SizeOf vars) -> Root vars -> Term vars
decode {vars} _ (MkRoot a c at)
    = fst (decodeNode {r = 0} a vars c (replace {p = At a} (sym (plusZeroRightNeutral _)) at))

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
