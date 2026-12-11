-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Smalltt-inspired hash-consed flat term arena in rank-2 `Linear.ST`.
|||
||| Hot term nodes live in a dense `Bits32`-indexed `STVec`, deduplicated by an
||| open-addressed linear-probing `STArray` hash table (`0` = empty, `id + 1` =
||| occupied). Source locations live in a parallel cold `STVec` never touched
||| during hashing, reduction, or conversion. Structural equality is `id1 == id2`.
module Core.FastKernel.TermArena

import Data.Bits
import Data.Maybe
import Data.Nat
import Linear.ST

%hide Prelude.(>>)
%default total

------------------------------------------------------------------------------
-- Dense Typed Identifiers & Cold Source Location Side-Table
------------------------------------------------------------------------------

public export
record TermId where
  constructor MkTermId
  raw : Bits32
public export
Eq TermId where
  a == b = a.raw == b.raw

public export
Ord TermId where
  compare a b = compare a.raw b.raw

public export
Show TermId where
  show t = "#" ++ show t.raw

public export
record DefId where
  constructor MkDefId
  raw : Bits32

public export
Eq DefId where
  a == b = a.raw == b.raw

public export
Show DefId where
  show d = "@" ++ show d.raw

||| Cold source location stored outside the hot `TermNode` table.
public export
record TermFC where
  constructor MkTermFC
  fileId, line, col : Bits32

public export
Eq TermFC where
  a == b = a.fileId == b.fileId && a.line == b.line && a.col == b.col

public export
emptyTermFC : TermFC
emptyTermFC = MkTermFC 0 0 0

------------------------------------------------------------------------------
-- Closed Primitive Ops & Flat Term Nodes
------------------------------------------------------------------------------

||| Closed binary primitive operations on unboxed `Bits64` scalars.
public export
data PrimOp = OpAdd | OpSub | OpMul | OpDiv | OpMod | OpXor | OpAnd | OpOr | OpShl | OpShr | OpEq | OpLt

public export
primOpByte : PrimOp -> Bits8
primOpByte OpAdd = 0; primOpByte OpSub = 1; primOpByte OpMul = 2; primOpByte OpDiv = 3
primOpByte OpMod = 4; primOpByte OpXor = 5; primOpByte OpAnd = 6; primOpByte OpOr  = 7
primOpByte OpShl = 8; primOpByte OpShr = 9; primOpByte OpEq  = 10; primOpByte OpLt = 11

public export
Eq PrimOp where
  a == b = primOpByte a == primOpByte b

||| Exact restoring unsigned division/remainder on `Bits64` (total, O(1),
||| handles all `2^64` inputs without `Nat` unary blowup; `b == 0` yields `(0, 0)`).
public export
divModBits64 : Bits64 -> Bits64 -> (Bits64, Bits64)
divModBits64 a b =
  if b == 0 then (0, 0)
  else if a < b then (0, a)
  else if prim__shr_Bits64 a 16 == 0 then go 16 (prim__shl_Bits64 a 48) 0 0
  else if prim__shr_Bits64 a 32 == 0 then go 32 (prim__shl_Bits64 a 32) 0 0
  else go 64 a 0 0
  where
    go : Nat -> Bits64 -> Bits64 -> Bits64 -> (Bits64, Bits64)
    go Z _ q r = (q, r)
    go (S k) num q r =
      let topBit = prim__shr_Bits64 num 63
          hiRem  = prim__shr_Bits64 r 63
          r1     = prim__or_Bits64 (prim__shl_Bits64 r 1) topBit
          num1   = prim__shl_Bits64 num 1
          q1     = prim__shl_Bits64 q 1
      in if hiRem /= 0 || r1 >= b
           then go k num1 (prim__or_Bits64 q1 1) (r1 - b)
           else go k num1 q1 r1

public export
divBits64 : Bits64 -> Bits64 -> Bits64
divBits64 a b = fst (divModBits64 a b)

public export
modBits64 : Bits64 -> Bits64 -> Bits64
modBits64 a b = snd (divModBits64 a b)

||| Evaluates a binary `Bits64` primitive operation (total: div/mod by 0 -> 0).
public export
evalPrimOp : PrimOp -> Bits64 -> Bits64 -> Bits64
evalPrimOp OpAdd a b = a + b
evalPrimOp OpSub a b = a - b
evalPrimOp OpMul a b = a * b
evalPrimOp OpDiv a b = divBits64 a b
evalPrimOp OpMod a b = modBits64 a b
evalPrimOp OpXor a b = prim__xor_Bits64 a b
evalPrimOp OpAnd a b = prim__and_Bits64 a b
evalPrimOp OpOr  a b = prim__or_Bits64 a b
evalPrimOp OpShl a b = prim__shl_Bits64 a (prim__and_Bits64 b 63)
evalPrimOp OpShr a b = prim__shr_Bits64 a (prim__and_Bits64 b 63)
evalPrimOp OpEq  a b = if a == b then 1 else 0
evalPrimOp OpLt  a b = if a < b then 1 else 0

||| Compact flat term node: zero `FC`, zero `String`, zero `List` fields.
||| Bound variables use De Bruijn indices (`TLocal ix`); zero shifting inside arena.
public export
data TermNode
  = TLocal Bits32
  | TRef Bits32
  | TApp TermId TermId
  | TLam TermId
  | TPi Bits8 TermId TermId
  | TLet TermId TermId TermId
  | TCon Bits32 Bits32
  | TLit Bits64
  | TPrimOp PrimOp TermId TermId
  | TProj Bits32 TermId
  | TIf TermId TermId TermId
  | TMatchTag Bits32 TermId TermId TermId
  | TType

public export
Eq TermNode where
  TLocal a == TLocal b = a == b
  TRef a == TRef b = a == b
  TApp f1 a1 == TApp f2 a2 = f1 == f2 && a1 == a2
  TLam b1 == TLam b2 = b1 == b2
  TPi r1 d1 c1 == TPi r2 d2 c2 = r1 == r2 && d1 == d2 && c1 == c2
  TLet v1 t1 b1 == TLet v2 t2 b2 = v1 == v2 && t1 == t2 && b1 == b2
  TCon tg1 ar1 == TCon tg2 ar2 = tg1 == tg2 && ar1 == ar2
  TLit a == TLit b = a == b
  TPrimOp o1 a1 b1 == TPrimOp o2 a2 b2 = o1 == o2 && a1 == a2 && b1 == b2
  TProj i1 a1 == TProj i2 a2 = i1 == i2 && a1 == a2
  TIf c1 t1 e1 == TIf c2 t2 e2 = c1 == c2 && t1 == t2 && e1 == e2
  TMatchTag tg1 s1 h1 m1 == TMatchTag tg2 s2 h2 m2 =
    tg1 == tg2 && s1 == s2 && h1 == h2 && m1 == m2
  TType == TType = True
  _ == _ = False

------------------------------------------------------------------------------
-- O(1) 64-Bit Structural Hash
------------------------------------------------------------------------------

mix64 : Bits64 -> Bits64 -> Bits64
mix64 h v = prim__xor_Bits64 h v * 0x100000001b3

finish64 : Bits64 -> Bits64
finish64 h0 =
  let h1 = prim__xor_Bits64 h0 (prim__shr_Bits64 h0 33) * 0xff51afd7ed558ccd
      h2 = prim__xor_Bits64 h1 (prim__shr_Bits64 h1 33) * 0xc4ceb9fe1a85ec53
  in prim__xor_Bits64 h2 (prim__shr_Bits64 h2 33)

public export
hashTermNode : TermNode -> Bits64
hashTermNode nd = finish64 $ case nd of
  TLocal ix         => mix64 (mix64 0xcbf29ce484222325 1) (cast ix)
  TRef d            => mix64 (mix64 0xcbf29ce484222325 2) (cast d)
  TApp f a          => mix64 (mix64 (mix64 0xcbf29ce484222325 3) (cast f.raw)) (cast a.raw)
  TLam b            => mix64 (mix64 0xcbf29ce484222325 4) (cast b.raw)
  TPi r d c         => mix64 (mix64 (mix64 (mix64 0xcbf29ce484222325 5) (cast r)) (cast d.raw)) (cast c.raw)
  TLet v t b        => mix64 (mix64 (mix64 (mix64 0xcbf29ce484222325 6) (cast v.raw)) (cast t.raw)) (cast b.raw)
  TCon tg ar        => mix64 (mix64 (mix64 0xcbf29ce484222325 7) (cast tg)) (cast ar)
  TLit x            => mix64 (mix64 0xcbf29ce484222325 8) x
  TPrimOp o a b     => mix64 (mix64 (mix64 (mix64 0xcbf29ce484222325 9) (cast (primOpByte o))) (cast a.raw)) (cast b.raw)
  TProj i a         => mix64 (mix64 (mix64 0xcbf29ce484222325 10) (cast i)) (cast a.raw)
  TIf c t e         => mix64 (mix64 (mix64 (mix64 0xcbf29ce484222325 11) (cast c.raw)) (cast t.raw)) (cast e.raw)
  TMatchTag g s h m => mix64 (mix64 (mix64 (mix64 (mix64 0xcbf29ce484222325 12) (cast g)) (cast s.raw)) (cast h.raw)) (cast m.raw)
  TType             => mix64 0xcbf29ce484222325 13

------------------------------------------------------------------------------
-- Global Definition Table & Open-Addressed Hash-Consing Arena
------------------------------------------------------------------------------

public export
data DefTransparency = Transparent | Opaque

public export
Eq DefTransparency where
  Transparent == Transparent = True
  Opaque == Opaque = True
  _ == _ = False

public export
record DefEntry where
  constructor MkDefEntry
  defId : DefId; arity : Bits32; body : TermId; transparency : DefTransparency; isTotal : Bool

data HashBuf : (0 s : Type) -> Type where
  MkHashBuf : (cap : Nat) -> (mask : Bits64) -> (slots : STArray s cap Bits32) -> HashBuf s

public export
record TermArena (0 s : Type) where
  constructor MkTermArena
  nodes : STVec s TermNode; coldFC : STVec s TermFC; defs : STVec s DefEntry
  etaTags : STBitSet s; hashRef : STRef s (HashBuf s)
  hitsRef : STRef s Nat; internRef : STRef s Nat

nextPow2 : Nat -> Nat
nextPow2 target = go 20 64
  where go : Nat -> Nat -> Nat; go Z p = p; go (S k) p = if p >= target then p else go k (p * 2)

export
newTermArena : Nat -> ST s (TermArena s)
newTermArena initCap = do
  let cap = nextPow2 (max 64 (initCap * 2))
  slts <- newSTArray cap (the Bits32 0)
  pure (MkTermArena !(newSTVec (max 64 initCap)) !(newSTVec (max 64 initCap))
                    !(newSTVec 32) !(newSTBitSet 256)
                    !(newSTRef (MkHashBuf cap (cast (minus cap 1)) slts))
                    !(newSTRef (the Nat 0)) !(newSTRef (the Nat 0)))

insertRawSlot : HashBuf s -> Bits64 -> Bits32 -> ST s ()
insertRawSlot (MkHashBuf cap mask slots) h rawId = do
  stepRef <- newSTRef (the Bits64 0)
  whileFuelST cap (do
    step <- readSTRef stepRef
    let idx : Nat = cast (prim__and_Bits64 (h + step) mask)
    cur <- readSTArrayNat slots idx
    ifST (fromMaybe 0 cur == 0)
      (do writeSTArrayNat slots idx (rawId + 1); pure False)
      (do writeSTRef stepRef (step + 1); pure True))

rehashArena : TermArena s -> ST s ()
rehashArena arena = do
  MkHashBuf oldCap _ _ <- readSTRef arena.hashRef
  let newCap = oldCap * 2
  newSlots <- newSTArray newCap (the Bits32 0)
  let newBuf = MkHashBuf newCap (cast (minus newCap 1)) newSlots
  n <- lenSTVec arena.nodes
  forRangeST 0 n (\i => do
    mnd <- readSTVec arena.nodes i
    whenJustST mnd (\nd => insertRawSlot newBuf (hashTermNode nd) (cast i)))
  writeSTRef arena.hashRef newBuf

||| Intern `nd` with cold source location `fc`. Hash hits never touch `coldFC`.
export
internFC : TermArena s -> TermFC -> TermNode -> ST s TermId
internFC arena fc nd = do
  modifySTRef arena.internRef S
  cnt <- lenSTVec arena.nodes
  MkHashBuf cap0 _ _ <- readSTRef arena.hashRef
  whenST (cnt * 2 >= cap0) (rehashArena arena)
  MkHashBuf cap mask slots <- readSTRef arena.hashRef
  let h = hashTermNode nd
  stepRef <- newSTRef (the Bits64 0)
  resRef  <- newSTRef (the Bits32 0)
  whileFuelST cap (do
    step <- readSTRef stepRef
    let idx : Nat = cast (prim__and_Bits64 (h + step) mask)
    mEntry <- readSTArrayNat slots idx
    let entry = fromMaybe 0 mEntry
    ifST (entry == 0)
      (do newIdx <- pushSTVec arena.nodes nd
          _ <- pushSTVec arena.coldFC fc
          let rawId : Bits32 = cast newIdx
          writeSTArrayNat slots idx (rawId + 1)
          writeSTRef resRef rawId
          pure False)
      (do let candRaw = entry - 1
          mCand <- readSTVec arena.nodes (cast candRaw)
          ifST (mCand == Just nd)
            (do modifySTRef arena.hitsRef S; writeSTRef resRef candRaw; pure False)
            (do writeSTRef stepRef (step + 1); pure True)))
  map MkTermId (readSTRef resRef)

export intern : TermArena s -> TermNode -> ST s TermId; intern a = internFC a emptyTermFC
export readTerm : TermArena s -> TermId -> ST s TermNode; readTerm a tid = map (fromMaybe TType) (readSTVec a.nodes (cast tid.raw))
export readTermFC : TermArena s -> TermId -> ST s TermFC; readTermFC a tid = map (fromMaybe emptyTermFC) (readSTVec a.coldFC (cast tid.raw))
export termCount : TermArena s -> ST s Nat; termCount a = lenSTVec a.nodes
export hashHits : TermArena s -> ST s Nat; hashHits a = readSTRef a.hitsRef
export internCalls : TermArena s -> ST s Nat; internCalls a = readSTRef a.internRef

export
addDef : TermArena s -> (arity : Bits32) -> (body : TermId) -> DefTransparency -> (isTotal : Bool) -> ST s DefId
addDef a ar body tr tot = do
  idx <- lenSTVec a.defs
  let did = MkDefId (cast idx)
  _ <- pushSTVec a.defs (MkDefEntry did ar body tr tot)
  pure did

export
reserveDef : TermArena s -> (arity : Bits32) -> (isTotal : Bool) -> ST s DefId
reserveDef a ar tot = do p <- intern a TType; addDef a ar p Opaque tot

export
defineDef : TermArena s -> DefId -> (arity : Bits32) -> (body : TermId) -> DefTransparency -> (isTotal : Bool) -> ST s ()
defineDef a did ar body tr tot = writeSTVec a.defs (cast did.raw) (MkDefEntry did ar body tr tot)

export lookupDef : TermArena s -> DefId -> ST s (Maybe DefEntry); lookupDef a d = readSTVec a.defs (cast d.raw)
export defCount : TermArena s -> ST s Nat; defCount a = lenSTVec a.defs
export markEtaRecordTag : TermArena s -> Bits32 -> ST s (); markEtaRecordTag a tag = setBitST a.etaTags (cast tag)
export isEtaRecordTag : TermArena s -> Bits32 -> ST s Bool; isEtaRecordTag a tag = testBitST a.etaTags (cast tag)

------------------------------------------------------------------------------
-- Smart Hash-Consing Builders
------------------------------------------------------------------------------

export mkLocal : TermArena s -> Bits32 -> ST s TermId; mkLocal a ix = intern a (TLocal ix)
export mkRef : TermArena s -> DefId -> ST s TermId; mkRef a d = intern a (TRef d.raw)
export mkApp : TermArena s -> TermId -> TermId -> ST s TermId; mkApp a f x = intern a (TApp f x)
export mkApps : TermArena s -> TermId -> List TermId -> ST s TermId
mkApps _ fn [] = pure fn
mkApps a fn (x :: xs) = do f1 <- mkApp a fn x; mkApps a f1 xs
export mkLam : TermArena s -> TermId -> ST s TermId; mkLam a b = intern a (TLam b)
export mkPi : TermArena s -> Bits8 -> TermId -> TermId -> ST s TermId; mkPi a r d c = intern a (TPi r d c)
export mkLet : TermArena s -> TermId -> TermId -> TermId -> ST s TermId; mkLet a v t b = intern a (TLet v t b)
export mkCon : TermArena s -> Bits32 -> Bits32 -> ST s TermId; mkCon a tg ar = intern a (TCon tg ar)
export mkLit : TermArena s -> Bits64 -> ST s TermId; mkLit a x = intern a (TLit x)
export mkPrim : TermArena s -> PrimOp -> TermId -> TermId -> ST s TermId; mkPrim a o x y = intern a (TPrimOp o x y)
export mkProj : TermArena s -> Bits32 -> TermId -> ST s TermId; mkProj a i x = intern a (TProj i x)
export mkIf : TermArena s -> TermId -> TermId -> TermId -> ST s TermId; mkIf a c t e = intern a (TIf c t e)
export mkMatchTag : TermArena s -> Bits32 -> TermId -> TermId -> TermId -> ST s TermId; mkMatchTag a g s h m = intern a (TMatchTag g s h m)
export mkType : TermArena s -> ST s TermId; mkType a = intern a TType
