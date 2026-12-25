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
||| node's unfolding has, how many variables bound its locals, that a
||| location's locale is in the table, that a slot names one of the
||| locations, and that a root's slots are among them and its scope holds its
||| locals. The numbers are the file's. The first two are decided of each node
||| as it is linked to its children (`link`), the others by `placesOf` and
||| `rootIn`, once, where the file is read. Every read after takes them,
||| erased or in its type, and checks nothing.
module Core.TT.Stored

import Core.TT
import Core.Binary.Tables

import Array

import Data.DPair
import Data.Fin
import Data.Fin.Properties
import Data.List
import Data.List.HasLength
import Data.Nat
import Data.So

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
||| definition is frozen and while a file is read, and the nodes themselves
||| once it is linked.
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

||| A binder of an arena of `n` nodes, as a file holds it.
public export
SBinder : Nat -> Type
SBinder n = SBinderOf (Fin n)

||| A node of an arena of `n` nodes, as a file holds it: each child is one of
||| them.
public export
Node : Nat -> Type
Node n = NodeOf (Fin n)

-- Hash-consing table for freezing one definition's terms: 60-bit structural
-- hash over a node's fields (its children by id) paired with exact structural
-- equality `eqNode`. Two nodes `eqNode` calls equal are one node; the table
-- is private to `Freezing` and discarded once `frozenArena` returns.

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

eqMaybeBool : Maybe Bool -> Maybe Bool -> Bool
eqMaybeBool Nothing Nothing = True
eqMaybeBool (Just True) (Just True) = True
eqMaybeBool (Just False) (Just False) = True
eqMaybeBool _ _ = False

eqNameType : NameType -> NameType -> Bool
eqNameType Bound Bound = True
eqNameType Func Func = True
eqNameType (DataCon t a) (DataCon t' a') = t == t' && a == a'
eqNameType (TyCon a) (TyCon a') = a == a'
eqNameType _ _ = False

eqPiInfo : PiInfo Nat -> PiInfo Nat -> Bool
eqPiInfo Implicit Implicit = True
eqPiInfo Explicit Explicit = True
eqPiInfo AutoImplicit AutoImplicit = True
eqPiInfo (DefImplicit x) (DefImplicit y) = x == y
eqPiInfo _ _ = False

eqBinder : SBinderOf Nat -> SBinderOf Nat -> Bool
eqBinder (BLam c p ty) (BLam c' p' ty') = ty == ty' && rigTag c == rigTag c' && eqPiInfo p p'
eqBinder (BLet c v ty) (BLet c' v' ty') = v == v' && ty == ty' && rigTag c == rigTag c'
eqBinder (BPi c p ty) (BPi c' p' ty') = ty == ty' && rigTag c == rigTag c' && eqPiInfo p p'
eqBinder (BPVar c p ty) (BPVar c' p' ty') = ty == ty' && rigTag c == rigTag c' && eqPiInfo p p'
eqBinder (BPLet c v ty) (BPLet c' v' ty') = v == v' && ty == ty' && rigTag c == rigTag c'
eqBinder (BPVTy c ty) (BPVTy c' ty') = ty == ty' && rigTag c == rigTag c'
eqBinder _ _ = False

eqErased : WhyErased Nat -> WhyErased Nat -> Bool
eqErased Placeholder Placeholder = True
eqErased Impossible Impossible = True
eqErased (Dotted x) (Dotted y) = x == y
eqErased _ _ = False

eqNatList : List Nat -> List Nat -> Bool
eqNatList [] [] = True
eqNatList (x :: xs) (y :: ys) = x == y && eqNatList xs ys
eqNatList _ _ = False

eqNode : NodeOf Nat -> NodeOf Nat -> Bool
eqNode (SApp f a) (SApp f' a') = f == f' && a == a'
eqNode (SLocal l i) (SLocal l' i') = i == i' && eqMaybeBool l l'
eqNode (SRef nt n) (SRef nt' n') = eqNameType nt nt' && n == n'
eqNode (SBind x b s) (SBind x' b' s') = s == s' && eqBinder b b' && x == x'
eqNode (SMeta n i xs) (SMeta n' i' xs') = i == i' && n == n' && eqNatList xs xs'
eqNode (SAs u a p) (SAs u' a' p') = p == p' && a == a' && useTag u == useTag u'
eqNode (SDelayed r t) (SDelayed r' t') = t == t' && lazyTag r == lazyTag r'
eqNode (SDelay d ty t) (SDelay d' ty' t')
    = t == t' && ty == ty' && lazyTag d.reason == lazyTag d'.reason && originTag d.origin == originTag d'.origin
eqNode (SForce r t) (SForce r' t') = t == t' && lazyTag r == lazyTag r'
eqNode (SPrim k) (SPrim k') = identicalConstants k k'
eqNode (SErased w) (SErased w') = eqErased w w'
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

%inline
ntHighestBit : Int -> Int
ntHighestBit x0 =
  let x1 = prim__or_Int x0 (prim__shr_Int x0 1)
      x2 = prim__or_Int x1 (prim__shr_Int x1 2)
      x3 = prim__or_Int x2 (prim__shr_Int x2 4)
      x4 = prim__or_Int x3 (prim__shr_Int x3 8)
      x5 = prim__or_Int x4 (prim__shr_Int x4 16)
      x6 = prim__or_Int x5 (prim__shr_Int x5 32)
  in prim__xor_Int x6 (prim__shr_Int x6 1)

%inline
ntMaskPrefix : Int -> Int -> Int
ntMaskPrefix h b = prim__and_Int h (prim__xor_Int (b + (b - 1)) (-1))

%inline
ntMatchPrefix : Int -> Int -> Int -> Bool
ntMatchPrefix h p b = prim__shr_Int (prim__xor_Int h p) 1 < b

data NTNode : Type where
  NTLeaf1    : (h : Int) -> (key : NodeOf Nat) -> Nat -> NTNode
  NTLeafMany : (h : Int) -> (k1 : NodeOf Nat) -> Nat -> (k2 : NodeOf Nat) -> Nat -> List (NodeOf Nat, Nat) -> NTNode
  NTBranch   : (prefixBits : Int) -> (branchBit : Int) -> NTNode -> NTNode -> NTNode

data NodeTable : Type where
  NTEmpty : NodeTable
  NT      : NTNode -> NodeTable

%inline
ntJoin : Int -> NTNode -> Int -> NTNode -> NTNode
ntJoin p1 t1 p2 t2 =
  let b = ntHighestBit (prim__xor_Int p1 p2)
      p = ntMaskPrefix p1 b
  in if prim__and_Int p1 b == 0
       then NTBranch p b t1 t2
       else NTBranch p b t2 t1

ntListLookup : NodeOf Nat -> List (NodeOf Nat, Nat) -> Maybe Nat
ntListLookup _ [] = Nothing
ntListLookup k ((k', v) :: rest) = if eqNode k k' then Just v else ntListLookup k rest

ntNodeLookup : Int -> NodeOf Nat -> NTNode -> Maybe Nat
ntNodeLookup h k (NTLeaf1 ch k1 v1) =
  if h == ch && eqNode k k1 then Just v1 else Nothing
ntNodeLookup h k (NTLeafMany ch k1 v1 k2 v2 rest) =
  if h /= ch then Nothing
  else if eqNode k k1 then Just v1
  else if eqNode k k2 then Just v2
  else ntListLookup k rest
ntNodeLookup h k (NTBranch p b l r) =
  if ntMatchPrefix h p b
    then if prim__and_Int h b == 0
           then ntNodeLookup h k l
           else ntNodeLookup h k r
    else Nothing

ntLookup : Int -> NodeOf Nat -> NodeTable -> Maybe Nat
ntLookup _ _ NTEmpty = Nothing
ntLookup h k (NT root) = ntNodeLookup h k root

-- `ntInsert` is called only after `ntLookup` returned `Nothing`, so `k` is
-- absent from the table and needs no duplicate overwrite scan.
ntNodeInsert : Int -> NodeOf Nat -> Nat -> NTNode -> NTNode
ntNodeInsert h k val leaf@(NTLeaf1 ch k1 v1) =
  if h == ch
    then NTLeafMany ch k val k1 v1 []
    else ntJoin h (NTLeaf1 h k val) ch leaf
ntNodeInsert h k val node@(NTLeafMany ch k1 v1 k2 v2 rest) =
  if h == ch
    then NTLeafMany ch k1 v1 k2 v2 ((k, val) :: rest)
    else ntJoin h (NTLeaf1 h k val) ch node
ntNodeInsert h k val node@(NTBranch p b l r) =
  if ntMatchPrefix h p b
    then if prim__and_Int h b == 0
           then NTBranch p b (ntNodeInsert h k val l) r
           else NTBranch p b l (ntNodeInsert h k val r)
    else ntJoin h (NTLeaf1 h k val) p node

ntInsert : Int -> NodeOf Nat -> Nat -> NodeTable -> NodeTable
ntInsert h k val NTEmpty = NT (NTLeaf1 h k val)
ntInsert h k val (NT root) = NT (ntNodeInsert h k val root)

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

-- A node while its arena is read, with the slots and the bound the file
-- gives it.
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
export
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

0 equalReflects : (x, y : Nat) -> So (x == y) -> x = y
equalReflects Z Z _ = Refl
equalReflects (S x) (S y) same = cong S (equalReflects x y same)
equalReflects Z (S _) Oh impossible
equalReflects (S _) Z Oh impossible

-- One comparison each, the program's own, its proof erased.

sameAs : (x, y : Nat) -> Maybe (Holds (x = y))
sameAs x y = case choose (x == y) of
  Left same => Just (Holding (equalReflects x y same))
  Right _ => Nothing

atMost : (x, y : Nat) -> Maybe (Holds (LTE x y))
atMost x y = case choose (x < S y) of
  Left below => Just (Holding (fromLteSucc (ltOpReflectsLT x (S y) below)))
  Right _ => Nothing

-- The slots of what a node of bound `b` holds.
record Sum (b : Nat) (hs : List (Held Stored)) where
  constructor MkSum
  slots : Nat
  0 laid : AllLaid hs slots b

nothing : Maybe (Sum b [])
nothing = Just (MkSum 0 LNil)

-- A child before the rest, when the node's bound, as the file gives it, is
-- enough for the child's. The two are compared, and no bound is worked out:
-- a damaged file's may be too large to count to.
child : {b : Nat} -> (d : Nat) -> (c : Linked) -> Maybe (Sum b hs) -> Maybe (Sum b (AChild d c.stored :: hs))
child d c rest
    = do MkSum slots laid <- rest
         Holding within <- atMost c.bound (d + b)
         pure (MkSum (c.slots + slots) (LChild c.laid within laid))

children : {b : Nat} -> (cs : List Linked) -> Maybe (Sum b (map (AChild 0) (map Linked.stored cs)))
children [] = nothing
children (c :: cs) = child 0 c (children cs)

piSum : {b : Nat} -> (p : PiInfo Linked) -> Maybe (Sum b hs) -> Maybe (Sum b (piHeld (map Linked.stored p) hs))
piSum Implicit s = s
piSum Explicit s = s
piSum AutoImplicit s = s
piSum (DefImplicit d) s = child 0 d s

binderSum : {b : Nat} -> SBinderOf Linked -> Maybe (Sum b hs) -> (bnd : SBinderOf Stored ** Maybe (Sum b (binderHeld bnd hs)))
binderSum (BLam c p ty) s = (BLam c (map stored p) ty.stored ** piSum p (child 0 ty s))
binderSum (BLet c v ty) s = (BLet c v.stored ty.stored ** child 0 v (child 0 ty s))
binderSum (BPi c p ty) s = (BPi c (map stored p) ty.stored ** piSum p (child 0 ty s))
binderSum (BPVar c p ty) s = (BPVar c (map stored p) ty.stored ** piSum p (child 0 ty s))
binderSum (BPLet c v ty) s = (BPLet c v.stored ty.stored ** child 0 v (child 0 ty s))
binderSum (BPVTy c ty) s = (BPVTy c ty.stored ** child 0 ty s)

-- The node, when the file's numbers are its own: its slots exactly, and a
-- bound that is enough.
counted : (slots, bound : Nat) -> (nd : NodeOf Stored) -> Maybe (Sum bound (heldBy nd)) -> Maybe Linked
counted slots bound nd held
    = do MkSum m laid <- held
         Holding same <- sameAs slots (S m)
         pure (MkLinked (Link nd) slots bound (replace {p = \k => Laid (Link nd) k bound} (sym same) (IsLaid laid)))

||| A node of the children linked before it, with the slots and the bound a
||| file gives it. Nothing when they are not the node's. What is counted here
||| is a sum of numbers the file gives the children, so it is never longer
||| than they are, however often a child is held.
export
link : (slots, bound : Nat) -> NodeOf Linked -> Maybe Linked
link s b (SLocal l i)
    = do Holding below <- atMost (S i) b
         counted s b (SLocal l i) (Just (MkSum 0 (LVar below LNil)))
link s b (SRef nt n) = counted s b (SRef nt n) nothing
link s b (SMeta n i cs) = counted s b (SMeta n i (map stored cs)) (children cs)
link s b (SBind x bnd sc)
    = let (bnd ** held) = binderSum {b} bnd (child 1 sc nothing) in
          counted s b (SBind x bnd sc.stored) (map (\(MkSum m laid) => MkSum (S m) (LLoc laid)) held)
link s b (SApp f x) = counted s b (SApp f.stored x.stored) (child 0 f (child 0 x nothing))
link s b (SAs u a p) = counted s b (SAs u a.stored p.stored) (child 0 a (child 0 p nothing))
link s b (SDelayed r t) = counted s b (SDelayed r t.stored) (child 0 t nothing)
link s b (SDelay d ty t) = counted s b (SDelay d ty.stored t.stored) (child 0 ty (child 0 t nothing))
link s b (SForce r t) = counted s b (SForce r t.stored) (child 0 t nothing)
link s b (SPrim k) = counted s b (SPrim k) nothing
link s b (SErased Placeholder) = counted s b (SErased Placeholder) nothing
link s b (SErased Impossible) = counted s b (SErased Impossible) nothing
link s b (SErased (Dotted t)) = counted s b (SErased (Dotted t.stored)) (child 0 t nothing)
link s b (SType u) = counted s b (SType u) nothing

0 finToNatSame : (c, d : Fin n) -> finToNat c = finToNat d -> c = d
finToNatSame FZ FZ _ = Refl
finToNatSame (FS c) (FS d) same = cong FS (finToNatSame c d (injective same))
finToNatSame FZ (FS _) Refl impossible
finToNatSame (FS _) FZ Refl impossible

0 natToFinToNat : (i : Nat) -> (0 below : LT i n) -> finToNat (natToFinLT i {prf = below}) = i
natToFinToNat Z (LTESucc _) = Refl
natToFinToNat (S k) (LTESucc below) = cong S (natToFinToNat k below)

0 atOrAbove : LTE i m -> Either (i = m) (LTE (S i) m)
atOrAbove {m = Z} LTEZero = Left Refl
atOrAbove {m = S _} LTEZero = Right (LTESucc LTEZero)
atOrAbove (LTESucc le) = case atOrAbove le of
  Left same => Left (cong S same)
  Right above => Right (LTESucc above)

-- `p` at each position, decided at each from `i` down, the positions from
-- `i` up already decided (`above`): one pass over the positions.
everyBelow : {0 p : Fin n -> Type} -> ((c : Fin n) -> Maybe (Holds (p c))) ->
             (i : Nat) -> (0 _ : LTE i n) ->
             (0 above : (c : Fin n) -> LTE i (finToNat c) -> p c) ->
             Maybe (Holds ((c : Fin n) -> p c))
everyBelow decide Z _ above = Just (Holding (\c => above c LTEZero))
everyBelow decide (S i) fits above
    = case decide (natToFinLT i {prf = fits}) of
           Nothing => Nothing
           Just (Holding here) =>
             everyBelow decide i (lteSuccLeft fits) (\c, le => case atOrAbove le of
               Left same =>
                 replace {p} (finToNatSame _ c (trans (natToFinToNat i fits) same)) here
               Right higher => above c higher)

------------------------------------------------------------------------------
-- Freezing
------------------------------------------------------------------------------

||| What freezing one definition has made so far: the nodes, by id, each
||| with the location slots of its unfolding and its bound; the table that
||| finds a node already made; and the locations, in preorder.
record Freezing where
  constructor MkFreezing
  made : Nat
  built : SnocList (NodeOf Nat)
  sizes : SnocList Nat
  bounds : SnocList Nat
  seen : NodeTable
  located : Nat
  locations : SnocList FC

initial : Freezing
initial = MkFreezing Z [<] [<] [<] NTEmpty Z [<]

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

-- What freezing a part of a term gives: the state after it, the part, the
-- location slots of its unfolding, and its bound: the fewest variables a
-- scope it is read in has.
record Part (a : Type) where
  constructor MkPart
  after : Freezing
  part : a
  extent : Nat
  bound : Nat

-- The node's id: the one already made if there is one, or a new one.
intern : NodeOf Nat -> Nat -> Nat -> Freezing -> Part Nat
intern n sz bd st@(MkFreezing made built sizes bounds seen located locations)
    = let h = hashNode n in
      case ntLookup h n seen of
           Just i => MkPart st i sz bd
           Nothing =>
             MkPart (MkFreezing (S made) (built :< n) (sizes :< sz) (bounds :< bd)
                                (ntInsert h n made seen)
                                located locations)
                    made sz bd

-- An occurrence's location, the next in preorder.
locate : FC -> Freezing -> Freezing
locate fc st
    = MkFreezing st.made st.built st.sizes st.bounds st.seen (S st.located) (st.locations :< fc)

-- Each kind of node that holds terms is frozen by a function of its own,
-- so that every recursive call is on a part of its argument. A node's
-- location is recorded before its children's, and a binder's after its
-- node's, which is the preorder `decode` reads. A node's bound is the
-- most its parts need, a local's one past its index, and a scope's one
-- less than its body's, which counts its binder's variable.
mutual
  frozenPi : PiInfo (Term vars) -> Freezing -> Part (PiInfo Nat)
  frozenPi Implicit st = MkPart st Implicit 0 0
  frozenPi Explicit st = MkPart st Explicit 0 0
  frozenPi AutoImplicit st = MkPart st AutoImplicit 0 0
  frozenPi (DefImplicit t) st
      = let MkPart st1 i n b = frozenTerm t st in MkPart st1 (DefImplicit i) n b

  frozenBinder : Binder (Term vars) -> Freezing -> Part (SBinderOf Nat)
  frozenBinder (Lam fc c p ty) st
      = let MkPart st1 p' np bp = frozenPi p (locate fc st)
            MkPart st2 ty' nt bt = frozenTerm ty st1 in
            MkPart st2 (BLam c p' ty') (S (np + nt)) (maximum bp bt)
  frozenBinder (Let fc c v ty) st
      = let MkPart st1 v' nv bv = frozenTerm v (locate fc st)
            MkPart st2 ty' nt bt = frozenTerm ty st1 in
            MkPart st2 (BLet c v' ty') (S (nv + nt)) (maximum bv bt)
  frozenBinder (Pi fc c p ty) st
      = let MkPart st1 p' np bp = frozenPi p (locate fc st)
            MkPart st2 ty' nt bt = frozenTerm ty st1 in
            MkPart st2 (BPi c p' ty') (S (np + nt)) (maximum bp bt)
  frozenBinder (PVar fc c p ty) st
      = let MkPart st1 p' np bp = frozenPi p (locate fc st)
            MkPart st2 ty' nt bt = frozenTerm ty st1 in
            MkPart st2 (BPVar c p' ty') (S (np + nt)) (maximum bp bt)
  frozenBinder (PLet fc c v ty) st
      = let MkPart st1 v' nv bv = frozenTerm v (locate fc st)
            MkPart st2 ty' nt bt = frozenTerm ty st1 in
            MkPart st2 (BPLet c v' ty') (S (nv + nt)) (maximum bv bt)
  frozenBinder (PVTy fc c ty) st
      = let MkPart st1 ty' nt bt = frozenTerm ty (locate fc st) in
            MkPart st1 (BPVTy c ty') (S nt) bt

  frozenTerms : List (Term vars) -> Freezing -> Part (List Nat)
  frozenTerms [] st = MkPart st [] 0 0
  frozenTerms (t :: ts) st
      = let MkPart st1 i n b = frozenTerm t st
            MkPart st2 is ns bs = frozenTerms ts st1 in
            MkPart st2 (i :: is) (n + ns) (maximum b bs)

  frozenTerm : Term vars -> Freezing -> Part Nat
  frozenTerm (Local fc l idx _) st = intern (SLocal l idx) 1 (S idx) (locate fc st)
  frozenTerm (Ref fc nt n) st = intern (SRef nt n) 1 0 (locate fc st)
  frozenTerm (Meta fc n i args) st
      = let MkPart st1 is ns bs = frozenTerms args (locate fc st) in
            intern (SMeta n (Just i) is) (S ns) bs st1
  frozenTerm (Bind fc x b sc) st
      = let MkPart st1 b' nb bb = frozenBinder b (locate fc st)
            MkPart st2 s ns bs = frozenTerm sc st1 in
            intern (SBind x b' s) (S (nb + ns)) (maximum bb (pred bs)) st2
  frozenTerm (App fc f a) st
      = let MkPart st1 i n b = frozenTerm f (locate fc st)
            MkPart st2 j m c = frozenTerm a st1 in
            intern (SApp i j) (S (n + m)) (maximum b c) st2
  -- A hole its clause has bound names nothing outside the clause.
  frozenTerm (As _ _ (Meta _ (PV _ _) _ _) p) st = frozenTerm p st
  frozenTerm (As fc u a p) st
      = let MkPart st1 i n b = frozenTerm a (locate fc st)
            MkPart st2 j m c = frozenTerm p st1 in
            intern (SAs u i j) (S (n + m)) (maximum b c) st2
  frozenTerm (TDelayed fc r t) st
      = let MkPart st1 i n b = frozenTerm t (locate fc st) in
            intern (SDelayed r i) (S n) b st1
  frozenTerm (TDelay fc d ty t) st
      = let MkPart st1 i n b = frozenTerm ty (locate fc st)
            MkPart st2 j m c = frozenTerm t st1 in
            intern (SDelay d i j) (S (n + m)) (maximum b c) st2
  frozenTerm (TForce fc r t) st
      = let MkPart st1 i n b = frozenTerm t (locate fc st) in
            intern (SForce r i) (S n) b st1
  frozenTerm (PrimVal fc k) st = intern (SPrim k) 1 0 (locate fc st)
  frozenTerm (Erased fc Placeholder) st = intern (SErased Placeholder) 1 0 (locate fc st)
  frozenTerm (Erased fc Impossible) st = intern (SErased Impossible) 1 0 (locate fc st)
  frozenTerm (Erased fc (Dotted t)) st
      = let MkPart st1 i n b = frozenTerm t (locate fc st) in
            intern (SErased (Dotted i)) (S n) b st1
  frozenTerm (TType fc u) st = intern (SType u) 1 0 (locate fc st)

||| A term frozen into the definition's arena, every subterm the arena
||| already holds shared: its place there.
export
freeze : Term vars -> Freeze (Pos vars)
freeze tm = MkFreeze (\st => let MkPart st' i _ _ = frozenTerm tm st in
                                (st', MkPos i st.located))

%prefix_record_projections off

||| What freezing a definition's terms made, as its TTC holds it: each
||| node, by id, its children before it, with the location slots of its
||| unfolding and its bound; and the locations, one for each slot, in
||| preorder.
public export
record FrozenTerms where
  constructor MkFrozenTerms
  nodeCount : Nat
  nodes : List (NodeOf Nat)
  sizes : List Nat
  bounds : List Nat
  locCount : Nat
  locations : List FC

%prefix_record_projections on

||| A definition's terms frozen into one arena: the arena's columns, and
||| the places in it of the terms.
export
frozenArena : Freeze a -> (FrozenTerms, a)
frozenArena (MkFreeze run)
    = let (st, x) = run initial in
          (MkFrozenTerms st.made (st.built <>> []) (st.sizes <>> []) (st.bounds <>> [])
                         st.located (st.locations <>> []), x)

------------------------------------------------------------------------------
-- Reading an arena
------------------------------------------------------------------------------

0 atLength : (s : SizeOf vars) -> size s = length vars
atLength {vars} (MkSizeOf _ h) = hasLengthUnique h (hasLength vars)

-- Every position below a count has the fact `above` gives at each
-- position from the count up, of which there is none.
0 noneAbove : {0 p : Fin n -> Type} -> (c : Fin n) -> LTE n (finToNat c) -> p c
noneAbove c above = void (succNotLTEpred (transitive (elemSmallerThanBound c) above))

-- The next position of a count of `n`, `left` more after it.
export
0 nextBelow : (left, i : Nat) -> S left + i = n -> LT i n
nextBelow left i Refl = LTESucc (rewrite plusCommutative left i in lteAddRight i)

||| The locations a TTC's columns hold: a row for each distinct location, its
||| locale a number into the module's table of locales, and, for each slot,
||| the number of its location's row. Each location is made here, once, so
||| that every decode shares it. Nothing when a row's locale is not in the
||| table or a slot names no row, which only a file this compiler did not
||| write gives.
export
placesOf : {k, d, l : Nat} -> (locales : Vector k Locale) -> (atLocale : Vector d Nat) ->
           (startLines, startCols, endLines, endCols : Vector d Int) -> (rows : Vector l Nat) -> Maybe Places
placesOf locales atLocale sls scs els ecs rows
    = do Holding inLocales <- everyBelow {p = \r => LTE (index1 atLocale r) k}
                                         (\r => atMost (index1 atLocale r) k) d reflexive noneAbove
         Holding named <- everyBelow {p = \s => LT (index1 rows s) d}
                                     (\s => atMost (S (index1 rows s)) d) l reflexive noneAbove
         pure (MkPlaces d (tabulate [<d] (located inLocales)) l
                        (tabulate [<l] (\[<s] => natToFinLT (index1 rows s) {prf = named s})))
  where
    -- The location a row holds, made of its numbers: none, or one in its
    -- locale, from its start to its end.
    located : (0 _ : (r : Fin d) -> LTE (index1 atLocale r) k) -> Index [<d] -> FC
    located inLocales [<r] with (index1 atLocale r) proof at
      _ | Z = EmptyFC
      _ | S j = locatedAt (index1 locales (natToFinLT j {prf = replace {p = \c => LTE c k} at (inLocales r)}))
                          (index1 sls r, index1 scs r)
                          (index1 els r, index1 ecs r)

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
