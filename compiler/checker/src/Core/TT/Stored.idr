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
||| A read relies on facts of the columns: a child is a node of the arena,
||| a node's slots are its own and its parts', its bound bounds its locals,
||| a location's locale is in the table, a row names one of the locations,
||| and a root's slots are in the column and its scope holds its locals.
||| Freezing lays every one, but the columns are `idris-array`'s arrays, of
||| which a type knows nothing element by element, and a TTC is bytes, so
||| `arenaOf` and `rootIn` decide them, once, where the columns are read,
||| and every read after takes them, erased or in its type, and checks
||| nothing.
module Core.TT.Stored

import Core.TT
import Core.Binary.Tables

import Array

import Control.WellFounded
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

||| A node of a stored term without its location, its children the nodes
||| below it: by id while a definition is frozen, by position in its arena
||| once it is.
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

||| A binder of an arena of `n` nodes.
public export
SBinder : Nat -> Type
SBinder n = SBinderOf (Fin n)

||| A node of an arena of `n` nodes: each child is one of them.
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
eqNode (SPrim k) (SPrim k') = k == k'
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
-- What an arena holds of each node
------------------------------------------------------------------------------

-- A node's location slots beyond its own, in the preorder `freeze` lays
-- them, given each child's (`sz`): a part's slots are a child's, and a
-- binder's own location is one more.

public export
piSlots : (Fin n -> Nat) -> PiInfo (Fin n) -> Nat
piSlots sz Implicit = 0
piSlots sz Explicit = 0
piSlots sz AutoImplicit = 0
piSlots sz (DefImplicit d) = sz d

public export
binderSlots : (Fin n -> Nat) -> SBinder n -> Nat
binderSlots sz (BLam _ p ty) = S (piSlots sz p + sz ty)
binderSlots sz (BLet _ v ty) = S (sz v + sz ty)
binderSlots sz (BPi _ p ty) = S (piSlots sz p + sz ty)
binderSlots sz (BPVar _ p ty) = S (piSlots sz p + sz ty)
binderSlots sz (BPLet _ v ty) = S (sz v + sz ty)
binderSlots sz (BPVTy _ ty) = S (sz ty)

public export
listSlots : (Fin n -> Nat) -> List (Fin n) -> Nat
listSlots sz [] = 0
listSlots sz (c :: cs) = sz c + listSlots sz cs

partSlots : (Fin n -> Nat) -> Node n -> Nat
partSlots sz (SLocal _ _) = 0
partSlots sz (SRef _ _) = 0
partSlots sz (SMeta _ _ xs) = listSlots sz xs
partSlots sz (SBind _ b sc) = binderSlots sz b + sz sc
partSlots sz (SApp f x) = sz f + sz x
partSlots sz (SAs _ a p) = sz a + sz p
partSlots sz (SDelayed _ t) = sz t
partSlots sz (SDelay _ ty t) = sz ty + sz t
partSlots sz (SForce _ t) = sz t
partSlots sz (SPrim _) = 0
partSlots sz (SErased Placeholder) = 0
partSlots sz (SErased Impossible) = 0
partSlots sz (SErased (Dotted t)) = sz t
partSlots sz (SType _) = 0

-- What a node's bound says of it, given each child's (`bd`): every local
-- it holds is below the number of variables of any scope at least that
-- long. A local is below it, a child's bound is at most it, and a
-- binder's scope, one variable deeper, is bound by one more.

public export
piBounded : (Fin n -> Nat) -> PiInfo (Fin n) -> Nat -> Type
piBounded bd Implicit b = ()
piBounded bd Explicit b = ()
piBounded bd AutoImplicit b = ()
piBounded bd (DefImplicit d) b = LTE (bd d) b

public export
binderBounded : (Fin n -> Nat) -> SBinder n -> Nat -> Type
binderBounded bd (BLam _ p ty) b = (piBounded bd p b, LTE (bd ty) b)
binderBounded bd (BLet _ v ty) b = (LTE (bd v) b, LTE (bd ty) b)
binderBounded bd (BPi _ p ty) b = (piBounded bd p b, LTE (bd ty) b)
binderBounded bd (BPVar _ p ty) b = (piBounded bd p b, LTE (bd ty) b)
binderBounded bd (BPLet _ v ty) b = (LTE (bd v) b, LTE (bd ty) b)
binderBounded bd (BPVTy _ ty) b = LTE (bd ty) b

public export
listBounded : (Fin n -> Nat) -> List (Fin n) -> Nat -> Type
listBounded bd [] b = ()
listBounded bd (c :: cs) b = (LTE (bd c) b, listBounded bd cs b)

public export
bounded : (Fin n -> Nat) -> Node n -> Nat -> Type
bounded bd (SLocal _ idx) b = LT idx b
bounded bd (SRef _ _) b = ()
bounded bd (SMeta _ _ xs) b = listBounded bd xs b
bounded bd (SBind _ bnd sc) b = (binderBounded bd bnd b, LTE (bd sc) (S b))
bounded bd (SApp f x) b = (LTE (bd f) b, LTE (bd x) b)
bounded bd (SAs _ a p) b = (LTE (bd a) b, LTE (bd p) b)
bounded bd (SDelayed _ t) b = LTE (bd t) b
bounded bd (SDelay _ ty t) b = (LTE (bd ty) b, LTE (bd t) b)
bounded bd (SForce _ t) b = LTE (bd t) b
bounded bd (SPrim _) b = ()
bounded bd (SErased Placeholder) b = ()
bounded bd (SErased Impossible) b = ()
bounded bd (SErased (Dotted t)) b = LTE (bd t) b
bounded bd (SType _) b = ()

-- What a read arena holds of its node at `c`: its slots are its own and
-- its parts', and its bound bounds its locals and its children's.
0 Laid : Vector n (Node n) -> Vector n Nat -> Vector n Nat -> Fin n -> Type
Laid nodes slots bounds c
    = (index1 slots c = S (partSlots (index1 slots) (index1 nodes c)),
       bounded (index1 bounds) (index1 nodes c) (index1 bounds c))

------------------------------------------------------------------------------
-- The arena
------------------------------------------------------------------------------

||| One definition's terms. `nodes` holds each distinct subterm once, a
||| child before every node above it; `slots` holds, for each node, the
||| location slots of its unfolding (one for each occurrence of a node in
||| it, and one more for each binder, which has a location of its own);
||| `bounds` holds, for each node, the fewest variables a scope it is read
||| in has; `locations` holds each distinct location of the definition
||| once, made where the arena is read, each in its own locale, since a
||| definition's terms are not all its module's: the elaborator puts in
||| terms made in another module (an interface's default, an inlined
||| solution), with their locations there; and `locationAt` holds, for each
||| slot, in the preorder of each term's unfolding, the terms in the order
||| they were frozen, which of them is its. What it holds of each node
||| (`Laid`) is decided once, as it is read, and a slot's location is one
||| of the locations by its type, so a read through it checks nothing and a
||| decode makes no location.
export
record Arena where
  constructor MkArena
  nodeCount : Nat
  nodes : Vector nodeCount (Node nodeCount)
  slots : Vector nodeCount Nat
  bounds : Vector nodeCount Nat
  locationCount : Nat
  locations : Vector locationCount FC
  locCount : Nat
  locationAt : Vector locCount (Fin locationCount)
  0 laid : (c : Fin nodeCount) -> Laid nodes slots bounds c

nodeAt : (a : Arena) -> Fin (nodeCount a) -> Node (nodeCount a)
nodeAt a = index1 (nodes a)

sizeAt : (a : Arena) -> Fin (nodeCount a) -> Nat
sizeAt a = index1 (slots a)

boundAt : (a : Arena) -> Fin (nodeCount a) -> Nat
boundAt a = index1 (bounds a)

||| The location of a slot: the arena's own, which the slot names.
locAt : (a : Arena) -> Fin (locCount a) -> FC
locAt a r = index1 (locations a) (index1 (locationAt a) r)

0 sized : (a : Arena) -> (c : Fin (nodeCount a)) ->
          sizeAt a c = S (partSlots (sizeAt a) (nodeAt a c))
sized a c = fst (laid a c)

0 boundedAt : (a : Arena) -> (c : Fin (nodeCount a)) ->
              bounded (boundAt a) (nodeAt a c) (boundAt a c)
boundedAt a c = snd (laid a c)

||| A stored term in scope `vars`: its arena, its node, the slot its first
||| location is at, and, as reading found them, that its unfolding's
||| locations are in the arena and that the scope bounds its locals. Only
||| `rootIn` makes one.
export
data Root : Scoped where
  MkRoot : (arena : Arena) -> (node : Fin (nodeCount arena)) -> (slot : Nat) ->
           (0 fits : LTE (slot + sizeAt arena node) (locCount arena)) ->
           (0 scoped : LTE (boundAt arena node) (length vars)) -> Root vars

------------------------------------------------------------------------------
-- Deciding what an arena holds
------------------------------------------------------------------------------

-- A fact decided at run time, its proof erased.
data Holds : Type -> Type where
  Holding : (0 _ : p) -> Holds p

both : Maybe (Holds p) -> Maybe (Holds q) -> Maybe (Holds (p, q))
both (Just (Holding x)) (Just (Holding y)) = Just (Holding (x, y))
both _ _ = Nothing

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

piHolds : (bd : Fin n -> Nat) -> (p : PiInfo (Fin n)) -> (b : Nat) -> Maybe (Holds (piBounded bd p b))
piHolds bd Implicit b = Just (Holding ())
piHolds bd Explicit b = Just (Holding ())
piHolds bd AutoImplicit b = Just (Holding ())
piHolds bd (DefImplicit d) b = atMost (bd d) b

binderHolds : (bd : Fin n -> Nat) -> (bnd : SBinder n) -> (b : Nat) -> Maybe (Holds (binderBounded bd bnd b))
binderHolds bd (BLam _ p ty) b = both (piHolds bd p b) (atMost (bd ty) b)
binderHolds bd (BLet _ v ty) b = both (atMost (bd v) b) (atMost (bd ty) b)
binderHolds bd (BPi _ p ty) b = both (piHolds bd p b) (atMost (bd ty) b)
binderHolds bd (BPVar _ p ty) b = both (piHolds bd p b) (atMost (bd ty) b)
binderHolds bd (BPLet _ v ty) b = both (atMost (bd v) b) (atMost (bd ty) b)
binderHolds bd (BPVTy _ ty) b = atMost (bd ty) b

listHolds : (bd : Fin n -> Nat) -> (cs : List (Fin n)) -> (b : Nat) -> Maybe (Holds (listBounded bd cs b))
listHolds bd [] b = Just (Holding ())
listHolds bd (c :: cs) b = both (atMost (bd c) b) (listHolds bd cs b)

boundHolds : (bd : Fin n -> Nat) -> (nd : Node n) -> (b : Nat) -> Maybe (Holds (bounded bd nd b))
boundHolds bd (SLocal _ idx) b = atMost (S idx) b
boundHolds bd (SRef _ _) b = Just (Holding ())
boundHolds bd (SMeta _ _ xs) b = listHolds bd xs b
boundHolds bd (SBind _ bnd sc) b = both (binderHolds bd bnd b) (atMost (bd sc) (S b))
boundHolds bd (SApp f x) b = both (atMost (bd f) b) (atMost (bd x) b)
boundHolds bd (SAs _ a p) b = both (atMost (bd a) b) (atMost (bd p) b)
boundHolds bd (SDelayed _ t) b = atMost (bd t) b
boundHolds bd (SDelay _ ty t) b = both (atMost (bd ty) b) (atMost (bd t) b)
boundHolds bd (SForce _ t) b = atMost (bd t) b
boundHolds bd (SPrim _) b = Just (Holding ())
boundHolds bd (SErased Placeholder) b = Just (Holding ())
boundHolds bd (SErased Impossible) b = Just (Holding ())
boundHolds bd (SErased (Dotted t)) b = atMost (bd t) b
boundHolds bd (SType _) b = Just (Holding ())

laidHolds : (nodes : Vector n (Node n)) -> (slots, bounds : Vector n Nat) -> (c : Fin n) ->
            Maybe (Holds (Laid nodes slots bounds c))
laidHolds nodes slots bounds c
    = both (sameAs (index1 slots c) (S (partSlots (index1 slots) (index1 nodes c))))
           (boundHolds (index1 bounds) (index1 nodes c) (index1 bounds c))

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

0 sizeSuc : {0 x : t} -> {0 vars : List t} -> (s : SizeOf vars) -> size (suc {a = x} s) = S (size s)
sizeSuc (MkSizeOf _ _) = Refl

0 atLength : (s : SizeOf vars) -> size s = length vars
atLength {vars} (MkSizeOf _ h) = hasLengthUnique h (hasLength vars)

-- Every position below a count has the fact `above` gives at each
-- position from the count up, of which there is none.
0 noneAbove : {0 p : Fin n -> Type} -> (c : Fin n) -> LTE n (finToNat c) -> p c
noneAbove c above = void (succNotLTEpred (transitive (elemSmallerThanBound c) above))

||| The arena a TTC's columns hold: the nodes, by id, each with the
||| location slots of its unfolding and its bound; a row of the location
||| columns for each distinct location, its locale a number into the
||| module's table of locales; and, for each slot, the number of its
||| location's row. Each location is made here, once, so the arena holds it
||| and every decode of its terms shares it. Nothing when a node's slots or
||| bound are not what its parts make them, a row's locale is not in the
||| table, or a slot names no row: the writer froze the columns, interning
||| a child before its parent, counting each node's slots and bound from
||| its children's and each location once, so only a file this compiler
||| did not write gives nothing.
export
arenaOf : {n, k, d, l : Nat} -> (nodes : Vector n (Node n)) -> (slots, bounds : Vector n Nat) ->
          (locales : Vector k Locale) -> (atLocale : Vector d Nat) ->
          (startLines, startCols, endLines, endCols : Vector d Int) -> (rows : Vector l Nat) -> Maybe Arena
arenaOf nodes slots bounds locales atLocale sls scs els ecs rows
    = do Holding laid <- everyBelow (laidHolds nodes slots bounds) n reflexive noneAbove
         Holding inLocales <- everyBelow {p = \r => LTE (index1 atLocale r) k}
                                         (\r => atMost (index1 atLocale r) k) d reflexive noneAbove
         Holding named <- everyBelow {p = \s => LT (index1 rows s) d}
                                     (\s => atMost (S (index1 rows s)) d) l reflexive noneAbove
         pure (MkArena n nodes slots bounds d (tabulate [<d] (located inLocales)) l
                       (tabulate [<l] (\[<s] => natToFinLT (index1 rows s) {prf = named s})) laid)
  where
    -- The location a row holds, made of its numbers: none, or one in its
    -- locale, from its start to its end.
    located : (0 _ : (r : Fin d) -> LTE (index1 atLocale r) k) -> Index [<d] -> FC
    located inLocales [<r] with (index1 atLocale r) proof at
      _ | Z = EmptyFC
      _ | S j = locatedAt (index1 locales (natToFinLT j {prf = replace {p = \c => LTE c k} at (inLocales r)}))
                          (index1 sls r, index1 scs r)
                          (index1 els r, index1 ecs r)

||| The root of an arena at a term's place in it, in a scope of `s`
||| variables. Nothing for a place outside the arena, or whose term's
||| locations or locals the arena does not hold as the scope needs, which
||| only a file this compiler did not write gives.
export
rootIn : (a : Arena) -> SizeOf vars -> Pos vars -> Maybe (Root vars)
rootIn a s (MkPos n slot)
    = do c <- checkIndex (nodeCount a) n
         Holding fits <- atMost (slot + sizeAt a c) (locCount a)
         Holding scoped <- atMost (boundAt a c) (size s)
         pure (MkRoot a c slot fits (replace {p = LTE (boundAt a c)} (atLength s) scoped))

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

-- A local variable, below the length of its scope, as the arena's bounds
-- say: its proof is that bound, erased.
decodeLocal : FC -> Maybe Bool -> (idx : Nat) -> (0 s : SizeOf vars) -> (0 _ : LT idx (size s)) ->
              Term vars
decodeLocal fc l idx s below
    = Local {name = nameBelow (hasLength s) below} fc l idx (inScope (hasLength s) below)

-- How a node's location slots sit in the column. A node of `S r` slots at
-- `slot` has its own slot inside the column, and its parts' after it; two
-- parts laid one after the other from `o` are each inside what both fill;
-- and each part of a node has fewer slots than the node.

0 ownSlot : LTE (slot + S r) l -> (LT slot l, LTE (S slot + r) l)
ownSlot fits = let fits' = replace {p = \k => LTE k l} (sym (plusSuccRightSucc slot r)) fits in
                   (transitive (LTESucc (lteAddRight slot)) fits', fits')

0 twoParts : LTE (o + (x + y)) l -> (LTE (o + x) l, LTE ((o + x) + y) l)
twoParts fits = let fits' = replace {p = \k => LTE k l} (plusAssociative o x y) fits in
                    (transitive (lteAddRight (o + x)) fits', fits')

0 firstSmaller : m = S (x + y) -> LT x m
firstSmaller same = replace {p = LT x} (sym same) (LTESucc (lteAddRight x))

0 secondSmaller : m = S (x + y) -> LT y m
secondSmaller same
    = replace {p = LT y} (sym same) (LTESucc (replace {p = LTE y} (plusCommutative y x) (lteAddRight y)))

0 onlySmaller : m = S x -> LT x m
onlySmaller same = replace {p = LT x} (sym same) reflexive

0 inside : LT x y -> LT y m -> LT x m
inside lt lt' = transitive lt (lteSuccLeft lt')

0 partOf : LTE x y -> LT y m -> LT x m
partOf le lt = transitive (LTESucc le) lt

-- Decoding a stored term is a recursion over the location slots of the
-- unfolding left to decode: each child has fewer than the node above it,
-- as the arena holds, so the recursion descends a measure. A child's first
-- location follows the locations of the children before it, whose counts
-- the slots column gives; each location read is in the column, and each
-- local is in its scope, as the arena and the root hold.
mutual
  decodeChild : (a : Arena) -> (0 s : SizeOf vars) -> (0 m : Nat) -> (0 _ : Accessible LT m) ->
                (c : Fin (nodeCount a)) -> (0 _ : LT (sizeAt a c) m) -> (slot : Nat) ->
                (0 _ : LTE (slot + sizeAt a c) (locCount a)) ->
                (0 _ : LTE (boundAt a c) (size s)) -> Term vars
  decodeChild a s m (Access rec) c lt slot fits within
      = decodeNode a s c (rec (sizeAt a c) lt) slot fits within

  decodeAll : (a : Arena) -> (0 s : SizeOf vars) -> (0 m : Nat) -> (0 _ : Accessible LT m) ->
              (0 b : Nat) -> (0 _ : LTE b (size s)) ->
              (cs : List (Fin (nodeCount a))) -> (0 _ : LT (listSlots (sizeAt a) cs) m) ->
              (0 _ : listBounded (boundAt a) cs b) -> (slot : Nat) ->
              (0 _ : LTE (slot + listSlots (sizeAt a) cs) (locCount a)) ->
              List (Term vars)
  decodeAll a s m acc b within [] _ _ slot _ = []
  decodeAll a s m acc b within (c :: cs) lt held slot fits
      = let 0 ps = twoParts fits
            0 ltc = partOf (lteAddRight (sizeAt a c)) lt
            0 ltcs = partOf (replace {p = LTE (listSlots (sizeAt a) cs)}
                                     (plusCommutative (listSlots (sizeAt a) cs) (sizeAt a c))
                                     (lteAddRight (listSlots (sizeAt a) cs))) lt in
            decodeChild a s m acc c ltc slot (fst ps) (transitive (fst held) within)
              :: decodeAll a s m acc b within cs ltcs (snd held) (slot + sizeAt a c) (snd ps)

  decodePi : (a : Arena) -> (0 s : SizeOf vars) -> (0 m : Nat) -> (0 _ : Accessible LT m) ->
             (0 b : Nat) -> (0 _ : LTE b (size s)) ->
             (p : PiInfo (Fin (nodeCount a))) -> (0 _ : LT (piSlots (sizeAt a) p) m) ->
             (0 _ : piBounded (boundAt a) p b) -> (slot : Nat) ->
             (0 _ : LTE (slot + piSlots (sizeAt a) p) (locCount a)) ->
             PiInfo (Term vars)
  decodePi a s m acc b within Implicit _ _ slot _ = Implicit
  decodePi a s m acc b within Explicit _ _ slot _ = Explicit
  decodePi a s m acc b within AutoImplicit _ _ slot _ = AutoImplicit
  decodePi a s m acc b within (DefImplicit d) lt held slot fits
      = DefImplicit (decodeChild a s m acc d lt slot fits (transitive held within))

  -- A binder from its own location's slot, its parts after it.
  decodeBinder : (a : Arena) -> (0 s : SizeOf vars) -> (0 m : Nat) -> (0 _ : Accessible LT m) ->
                 (0 b : Nat) -> (0 _ : LTE b (size s)) ->
                 (bnd : SBinder (nodeCount a)) -> (0 _ : LT (binderSlots (sizeAt a) bnd) m) ->
                 (0 _ : binderBounded (boundAt a) bnd b) -> (slot : Nat) ->
                 (0 _ : LTE (slot + binderSlots (sizeAt a) bnd) (locCount a)) ->
                 Binder (Term vars)
  decodeBinder a s m acc b within (BLam c p ty) lt held slot fits
      = let 0 own = ownSlot fits
            0 ps = twoParts {o = S slot} (snd own) in
            Lam (locAt a (natToFinLT slot {prf = fst own})) c
                (decodePi a s m acc b within p (inside (firstSmaller Refl) lt) (fst held) (S slot) (fst ps))
                (decodeChild a s m acc ty (inside (secondSmaller Refl) lt) (S slot + piSlots (sizeAt a) p)
                             (snd ps) (transitive (snd held) within))
  decodeBinder a s m acc b within (BLet c v ty) lt held slot fits
      = let 0 own = ownSlot fits
            0 ps = twoParts {o = S slot} (snd own) in
            Let (locAt a (natToFinLT slot {prf = fst own})) c
                (decodeChild a s m acc v (inside (firstSmaller Refl) lt) (S slot) (fst ps)
                             (transitive (fst held) within))
                (decodeChild a s m acc ty (inside (secondSmaller Refl) lt) (S slot + sizeAt a v)
                             (snd ps) (transitive (snd held) within))
  decodeBinder a s m acc b within (BPi c p ty) lt held slot fits
      = let 0 own = ownSlot fits
            0 ps = twoParts {o = S slot} (snd own) in
            Pi (locAt a (natToFinLT slot {prf = fst own})) c
               (decodePi a s m acc b within p (inside (firstSmaller Refl) lt) (fst held) (S slot) (fst ps))
               (decodeChild a s m acc ty (inside (secondSmaller Refl) lt) (S slot + piSlots (sizeAt a) p)
                            (snd ps) (transitive (snd held) within))
  decodeBinder a s m acc b within (BPVar c p ty) lt held slot fits
      = let 0 own = ownSlot fits
            0 ps = twoParts {o = S slot} (snd own) in
            PVar (locAt a (natToFinLT slot {prf = fst own})) c
                 (decodePi a s m acc b within p (inside (firstSmaller Refl) lt) (fst held) (S slot) (fst ps))
                 (decodeChild a s m acc ty (inside (secondSmaller Refl) lt) (S slot + piSlots (sizeAt a) p)
                              (snd ps) (transitive (snd held) within))
  decodeBinder a s m acc b within (BPLet c v ty) lt held slot fits
      = let 0 own = ownSlot fits
            0 ps = twoParts {o = S slot} (snd own) in
            PLet (locAt a (natToFinLT slot {prf = fst own})) c
                 (decodeChild a s m acc v (inside (firstSmaller Refl) lt) (S slot) (fst ps)
                              (transitive (fst held) within))
                 (decodeChild a s m acc ty (inside (secondSmaller Refl) lt) (S slot + sizeAt a v)
                              (snd ps) (transitive (snd held) within))
  decodeBinder a s m acc b within (BPVTy c ty) lt held slot fits
      = let 0 own = ownSlot fits in
            PVTy (locAt a (natToFinLT slot {prf = fst own})) c
                 (decodeChild a s m acc ty (inside (onlySmaller Refl) lt) (S slot) (snd own)
                              (transitive held within))

  decodeNode : (a : Arena) -> (0 s : SizeOf vars) -> (c : Fin (nodeCount a)) ->
               (0 _ : Accessible LT (sizeAt a c)) -> (slot : Nat) ->
               (0 _ : LTE (slot + sizeAt a c) (locCount a)) ->
               (0 _ : LTE (boundAt a c) (size s)) -> Term vars
  decodeNode a s c acc slot fits within
      = decodeAt a s (sizeAt a c) acc (boundAt a c) within slot fits (nodeAt a c) (sized a c) (boundedAt a c)

  -- A node, at its first location's slot, of `m` slots and bound `b`.
  decodeAt : (a : Arena) -> (0 s : SizeOf vars) -> (0 m : Nat) -> (0 _ : Accessible LT m) ->
             (0 b : Nat) -> (0 _ : LTE b (size s)) -> (slot : Nat) ->
             (0 _ : LTE (slot + m) (locCount a)) ->
             (nd : Node (nodeCount a)) -> (0 _ : m = S (partSlots (sizeAt a) nd)) ->
             (0 _ : bounded (boundAt a) nd b) -> Term vars
  decodeAt a s m acc b within slot fits (SLocal l idx) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits) in
            decodeLocal (locAt a (natToFinLT slot {prf = fst own})) l idx s (transitive held within)
  decodeAt a s m acc b within slot fits (SRef nt n) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits) in
            Ref (locAt a (natToFinLT slot {prf = fst own})) nt n
  decodeAt a s m acc b within slot fits (SMeta n i xs) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits)
            loc = locAt a (natToFinLT slot {prf = fst own})
            args = decodeAll a s m acc b within xs (onlySmaller laid) held (S slot) (snd own) in
            maybe (apply loc (Ref loc Func n) args) (\at => Meta loc n at args) i
  decodeAt a s m acc b within slot fits (SBind x bnd sc) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits)
            0 ps = twoParts {o = S slot} (snd own) in
            Bind (locAt a (natToFinLT slot {prf = fst own})) x
                 (decodeBinder a s m acc b within bnd (firstSmaller laid) (fst held) (S slot) (fst ps))
                 (decodeChild {vars = x :: vars} a (suc s) m acc sc (secondSmaller laid)
                              (S slot + binderSlots (sizeAt a) bnd) (snd ps)
                              (replace {p = LTE (boundAt a sc)} (sym (sizeSuc {x} s))
                                       (transitive (snd held) (LTESucc within))))
  decodeAt a s m acc b within slot fits (SApp f x) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits)
            0 ps = twoParts {o = S slot} (snd own) in
            App (locAt a (natToFinLT slot {prf = fst own}))
                (decodeChild a s m acc f (firstSmaller laid) (S slot) (fst ps) (transitive (fst held) within))
                (decodeChild a s m acc x (secondSmaller laid) (S slot + sizeAt a f) (snd ps)
                             (transitive (snd held) within))
  decodeAt a s m acc b within slot fits (SAs u p t) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits)
            0 ps = twoParts {o = S slot} (snd own) in
            As (locAt a (natToFinLT slot {prf = fst own})) u
               (decodeChild a s m acc p (firstSmaller laid) (S slot) (fst ps) (transitive (fst held) within))
               (decodeChild a s m acc t (secondSmaller laid) (S slot + sizeAt a p) (snd ps)
                            (transitive (snd held) within))
  decodeAt a s m acc b within slot fits (SDelayed r t) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits) in
            TDelayed (locAt a (natToFinLT slot {prf = fst own})) r
                     (decodeChild a s m acc t (onlySmaller laid) (S slot) (snd own) (transitive held within))
  decodeAt a s m acc b within slot fits (SDelay d ty t) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits)
            0 ps = twoParts {o = S slot} (snd own) in
            TDelay (locAt a (natToFinLT slot {prf = fst own})) d
                   (decodeChild a s m acc ty (firstSmaller laid) (S slot) (fst ps) (transitive (fst held) within))
                   (decodeChild a s m acc t (secondSmaller laid) (S slot + sizeAt a ty) (snd ps)
                                (transitive (snd held) within))
  decodeAt a s m acc b within slot fits (SForce r t) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits) in
            TForce (locAt a (natToFinLT slot {prf = fst own})) r
                   (decodeChild a s m acc t (onlySmaller laid) (S slot) (snd own) (transitive held within))
  decodeAt a s m acc b within slot fits (SPrim k) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits) in
            PrimVal (locAt a (natToFinLT slot {prf = fst own})) k
  decodeAt a s m acc b within slot fits (SErased Placeholder) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits) in
            Erased (locAt a (natToFinLT slot {prf = fst own})) Placeholder
  decodeAt a s m acc b within slot fits (SErased Impossible) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits) in
            Erased (locAt a (natToFinLT slot {prf = fst own})) Impossible
  decodeAt a s m acc b within slot fits (SErased (Dotted t)) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits) in
            Erased (locAt a (natToFinLT slot {prf = fst own}))
                   (Dotted (decodeChild a s m acc t (onlySmaller laid) (S slot) (snd own)
                                        (transitive held within)))
  decodeAt a s m acc b within slot fits (SType u) laid held
      = let 0 own = ownSlot (replace {p = \k => LTE (slot + k) (locCount a)} laid fits) in
            TType (locAt a (natToFinLT slot {prf = fst own})) u

||| The term a root stands for, with its locations, in its own scope.
export
decode : (0 _ : SizeOf vars) -> Root vars -> Term vars
decode s (MkRoot a c slot fits scoped)
    = decodeNode a s c (wellFounded (sizeAt a c)) slot fits
                 (replace {p = LTE (boundAt a c)} (sym (atLength s)) scoped)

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
-- nodes without decoding them, each step to a child with fewer location
-- slots, as the arena holds.
mutual
  spineHead : (a : Arena) -> (c : Fin (nodeCount a)) -> (0 _ : Accessible LT (sizeAt a c)) -> ResultHead
  spineHead a c acc = spineAt a (sizeAt a c) acc (nodeAt a c) (sized a c)

  spineAt : (a : Arena) -> (0 m : Nat) -> (0 _ : Accessible LT m) -> (nd : Node (nodeCount a)) ->
            (0 _ : m = S (partSlots (sizeAt a) nd)) -> ResultHead
  spineAt a m (Access rec) (SApp f _) laid = spineHead a f (rec (sizeAt a f) (firstSmaller laid))
  spineAt a m acc (SRef (TyCon _) tn) _ = HeadFamily tn
  spineAt a m acc _ _ = HeadOther

mutual
  afterPis : (a : Arena) -> (c : Fin (nodeCount a)) -> (0 _ : Accessible LT (sizeAt a c)) -> ResultHead
  afterPis a c acc = pisAt a (sizeAt a c) acc (nodeAt a c) (sized a c)

  pisAt : (a : Arena) -> (0 m : Nat) -> (0 _ : Accessible LT m) -> (nd : Node (nodeCount a)) ->
          (0 _ : m = S (partSlots (sizeAt a) nd)) -> ResultHead
  pisAt a m (Access rec) (SBind _ b@(BPi {}) sc) laid
      = afterPis a sc (rec (sizeAt a sc) (secondSmaller {x = binderSlots (sizeAt a) b} laid))
  pisAt a m acc (SType _) _ = HeadUniverse
  pisAt a m acc (SRef Func n) _ = HeadAlias n
  pisAt a m acc nd laid = spineAt a m acc nd laid

||| What a stored type computes, as `resultHead` says of the live one, read
||| off its nodes without decoding it.
export
storedHead : Root vars -> ResultHead
storedHead (MkRoot a c _ _ _) = afterPis a c (wellFounded (sizeAt a c))
