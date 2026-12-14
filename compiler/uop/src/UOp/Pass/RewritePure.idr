-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure algebraic simplification, exact constant folding (ALU, Cast, and typed
||| `BuiltinSym` ops with UTF-8 byte-length semantics and zero string comparisons),
||| `SortedMap`-backed scoped CSE / constructor tracking, and machine-checked
||| memory-barrier heap-read eviction proofs.
module UOp.Pass.RewritePure

import Data.Bits
import Data.List
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Bits
import public UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Single-source op/node classification (strictly separating pure hash-consing,
-- heap-read cache invalidation, and memory/call ordering)

public export
isHeapReadOp : Op -> Bool
isHeapReadOp OpField      = True
isHeapReadOp OpTag        = True
isHeapReadOp OpArrayIndex = True
isHeapReadOp _            = False

public export
isIsolatedRgnKind : RegionKind -> Bool
isIsolatedRgnKind RgnUpdateBody = True
isIsolatedRgnKind RgnLambda     = True
isIsolatedRgnKind RgnMemo       = True
isIsolatedRgnKind _             = False

public export
isPureExtNode : UOpNode -> Bool
isPureExtNode nd =
  case nd.instr of
    InstExtCall sid nm =>
      maybe False (extCanHashCons . builtinExtSym) (resolveBuiltinSym sid nm)
    _ => False

||| True iff a node is pure and hash-consable (`opCanHashCons` or a closed
||| `BuiltinSym` satisfying `extCanHashCons`).
public export
nodeCanHashCons : UOpNode -> Bool
nodeCanHashCons nd = opCanHashCons nd.op || isPureExtNode nd

||| True iff an external runtime symbol may write memory or refcounts (or is unknown).
public export
extSymWritesMemory : Nat -> String -> Bool
extSymWritesMemory sid nm =
  case resolveBuiltinSym sid nm of
    Just bs => extSymInvalidatesHeapReads (builtinExtSym bs)
    Nothing => True

-- A home identifies scope, not execution time. Only an evaluated statement
-- can cut off this walk. Every newly demanded operand must be safe here.
export
readyValuesST : STNatMap s UOpNode -> Nat -> (UOpId -> ST s (Maybe Bool)) ->
                List UOpId -> ST s Bool
readyValuesST _ _ _ [] = pure True
readyValuesST nodes cap scheduled roots = do
  wl <- newVisitWorklist cap
  ok <- newSTRef True
  let enqueue = \xs => forEachST xs (\u => ifST (u < cap)
        (do _ <- pushWorklist wl u; pure ()) (writeSTRef ok False))
  enqueue roots
  drainVisitOnce wl (\u => do
    True <- readSTRef ok | False => pure ()
    case !(scheduled u) of
      Just before => writeSTRef ok before
      Nothing => do
        Just nd <- lookupNatMap nodes u | Nothing => writeSTRef ok False
        ifST (scalar nd.instr) (enqueue nd.src) (writeSTRef ok False))
  readSTRef ok
  where
    scalar : Instruction -> Bool
    scalar (InstParam _ _) = True
    scalar (InstConst _) = True
    scalar InstWhere = True
    scalar (InstAlu op) = not (aluRequiresNonZero op) && case op of
      AluFDiv => False; AluRecip => False; AluFPow => False; AluSqrt => False
      AluSin => False; AluCos => False; AluTan => False; AluASin => False
      AluACos => False; AluATan => False; AluExp => False; AluLog => False
      _ => True
    scalar _ = False

||| Cache-flush axis: true iff executing `nd` may invalidate previously cached
||| heap/buffer reads (`OpField`, `OpTag`, `OpArrayIndex`, `OpLoad`) or active
||| `ConInfo` records in the enclosing region's continuation.
|||
||| Derived from `UOp.Op.opWritesMemory` with exact instruction-level precision:
||| - `OpExtCall`: invalidates iff unknown symbol or `MemWrite || writesRc`.
||| - `OpHole`: ONLY `HoleFill` mutates cell memory (`HoleRoot`/`HoleField`/`HoleTake` do not).
||| - `OpDup`: increments RC only; never mutates payloads (kept separate from ordering/DCE).
||| - `OpApply`, `OpBarrier`: always invalidate (unknown callee / cross-thread visibility).
||| - Structured region-executing statements (`OpLoop`, `OpArrayBuild`, `OpRange`, `OpReduce`):
|||   always invalidate the continuation because child bodies may store, call, or drop.
public export
nodeInvalidatesHeapReads : UOpNode -> Bool
nodeInvalidatesHeapReads nd =
  case nd.instr of
    InstExtCall sid nm => extSymWritesMemory sid nm
    InstHole HoleFill  => True
    InstHole _         => False
    InstDup            => False
    InstApply          => True
    InstBarrier _      => True
    InstLoop _         => True
    InstArrayBuild _ _ => True
    InstRange _ _      => True
    InstReduce _ _     => True
    _                  => opWritesMemory nd.op

||| Ordering axis: true iff `nd` imposes a memory/RC/call ordering barrier
||| (cannot be reordered past interfering accesses or hoisted/sunk out of order).
||| Strictly includes `OpDup` and all `OpHole` ops in addition to heap-invalidating ops.
public export
nodeOrdersMemory : UOpNode -> Bool
nodeOrdersMemory nd =
  case nd.instr of
    InstDup    => True
    InstHole _ => True
    _          => nodeInvalidatesHeapReads nd

public export
0 applyInvalidatesHeapReads : (nd : UOpNode) -> nd.instr = InstApply -> nodeInvalidatesHeapReads nd = True
applyInvalidatesHeapReads (MkUOpNode _ _ _ _ _ InstApply) Refl = Refl

public export
0 barrierInvalidatesHeapReads : (nd : UOpNode) -> (sc : MemScope) ->
                                nd.instr = InstBarrier sc -> nodeInvalidatesHeapReads nd = True
barrierInvalidatesHeapReads (MkUOpNode _ _ _ _ _ (InstBarrier _)) _ Refl = Refl

public export
0 applyNeverHashCons : (nd : UOpNode) -> nd.instr = InstApply -> nodeCanHashCons nd = False
applyNeverHashCons (MkUOpNode _ _ _ _ _ InstApply) Refl = Refl

public export
0 barrierNeverHashCons : (nd : UOpNode) -> (sc : MemScope) ->
                         nd.instr = InstBarrier sc -> nodeCanHashCons nd = False
barrierNeverHashCons (MkUOpNode _ _ _ _ _ (InstBarrier _)) _ Refl = Refl

public export
0 dupOrdersWithoutCacheFlush : (nd : UOpNode) -> nd.instr = InstDup ->
                               (nodeInvalidatesHeapReads nd = False, nodeOrdersMemory nd = True)
dupOrdersWithoutCacheFlush (MkUOpNode _ _ _ _ _ InstDup) Refl = (Refl, Refl)

-- Invariant-preserving flat graph edit helpers (no identity constructor aliases)

||| Construct a constant node deriving `ty = constTy cv`, `flags = 0`, `src = []`.
public export
mkConstNode : UOpId -> RegionId -> ConstVal -> UOpNode
mkConstNode nid home cv = (mkPureNode nid 0 (constTy cv) home [] (InstConst cv)).node

public export
withNodeSrc : List UOpId -> UOpNode -> UOpNode
withNodeSrc ss (MkUOpNode nid fl ty hm _ ins) = MkUOpNode nid fl ty hm ss ins

public export
withNodeTy : Ty -> UOpNode -> UOpNode
withNodeTy ty (MkUOpNode nid fl _ hm ss ins) = MkUOpNode nid fl ty hm ss ins

public export
withNodeTyAndSrc : Ty -> List UOpId -> UOpNode -> UOpNode
withNodeTyAndSrc ty ss (MkUOpNode nid fl _ hm _ ins) = MkUOpNode nid fl ty hm ss ins

public export
rehomeNode : RegionId -> UOpNode -> UOpNode
rehomeNode hm (MkUOpNode nid fl ty _ ss ins) = MkUOpNode nid fl ty hm ss ins

public export
rewriteNodeInstr : Instruction -> List UOpId -> UOpNode -> UOpNode
rewriteNodeInstr ins ss (MkUOpNode nid fl ty hm _ _) = MkUOpNode nid fl ty hm ss ins

public export
reparentRegion : Maybe RegionId -> RegionNode -> RegionNode
reparentRegion par (MkRegionNode rid _ knd ps ss tm) = MkRegionNode rid par knd ps ss tm

public export
withRegionParams : List UOpId -> RegionNode -> RegionNode
withRegionParams ps (MkRegionNode rid par knd _ ss tm) = MkRegionNode rid par knd ps ss tm

public export
withRegionStmts : List UOpId -> RegionNode -> RegionNode
withRegionStmts ss (MkRegionNode rid par knd ps _ tm) = MkRegionNode rid par knd ps ss tm

public export
withRegionStmtsTerm : List UOpId -> UOpId -> RegionNode -> RegionNode
withRegionStmtsTerm ss tm (MkRegionNode rid par knd ps _ _) = MkRegionNode rid par knd ps ss tm

public export
withGraphNodes : List UOpNode -> FnGraph -> FnGraph
withGraphNodes ns (MkFnGraph nm ps rt r _ rs) = MkFnGraph nm ps rt r ns rs

public export
withGraphBody : List UOpNode -> List RegionNode -> FnGraph -> FnGraph
withGraphBody ns rs (MkFnGraph nm ps rt r _ _) = MkFnGraph nm ps rt r ns rs

public export
withGraphSig : List (Ty, OwnershipMode) -> Ty -> FnGraph -> FnGraph
withGraphSig ps rt (MkFnGraph nm _ _ r ns rs) = MkFnGraph nm ps rt r ns rs

public export
withGraphNodesAndSig : List (Ty, OwnershipMode) -> Ty -> List UOpNode -> FnGraph -> FnGraph
withGraphNodesAndSig ps rt ns (MkFnGraph nm _ _ r _ rs) = MkFnGraph nm ps rt r ns rs

-- Optional SortedMap: EmptyMap reduces definitionally in proofs while FilledMap gives O(log N)

public export
data OptMap : Type -> Type -> Type where
  EmptyMap  : OptMap k v
  FilledMap : SortedMap k v -> OptMap k v

public export
lookupOptMap : k -> OptMap k v -> Maybe v
lookupOptMap _ EmptyMap      = Nothing
lookupOptMap k (FilledMap m) = lookup k m

public export
insertOptMap : Ord k => k -> v -> OptMap k v -> OptMap k v
insertOptMap k v EmptyMap      = FilledMap (singleton k v)
insertOptMap k v (FilledMap m) = FilledMap (insert k v m)

-- Scoped CSE bucket keys & constructor tracking

public export
data CseKey
  = CKConstStr String
  | CKConstInt Nat Integer
  | CKConstAtom Nat Nat
  | CKOp Bits8 (List UOpId)

public export
Eq CseKey where
  CKConstStr a       == CKConstStr b       = a == b
  CKConstInt t1 v1   == CKConstInt t2 v2   = t1 == t2 && v1 == v2
  CKConstAtom s1 c1  == CKConstAtom s2 c2  = s1 == s2 && c1 == c2
  CKOp o1 ss1        == CKOp o2 ss2        = o1 == o2 && ss1 == ss2
  _                  == _                  = False

cseKeyTag : CseKey -> Nat
cseKeyTag (CKConstStr _)    = 0
cseKeyTag (CKConstInt _ _)  = 1
cseKeyTag (CKConstAtom _ _) = 2
cseKeyTag (CKOp _ _)        = 3

public export
Ord CseKey where
  compare (CKConstStr a) (CKConstStr b) = compare a b
  compare (CKConstInt t1 v1) (CKConstInt t2 v2) =
    case compare t1 t2 of
      EQ => compare v1 v2
      r  => r
  compare (CKConstAtom s1 c1) (CKConstAtom s2 c2) =
    case compare s1 s2 of
      EQ => compare c1 c2
      r  => r
  compare (CKOp o1 ss1) (CKOp o2 ss2) =
    case compare o1 o2 of
      EQ => compare ss1 ss2
      r  => r
  compare a b = compare (cseKeyTag a) (cseKeyTag b)

public export
cseKeyOf : Instruction -> List UOpId -> CseKey
cseKeyOf (InstConst cv) _ =
  case cv of
    CStr s        => CKConstStr s
    CUnit         => CKConstInt 0 0
    CBool b       => CKConstInt 1 (if b then 1 else 0)
    CBits w s raw => CKConstInt (2 + cast (widthCode w) * 2 + cast (signedCode s)) (maskBits w raw)
    CF64 bits     => CKConstInt 10 (cast bits)
    CChar c       => CKConstInt 11 (cast (ord c))
    CBig n        => CKConstInt 12 n
    CAtom sid cid => CKConstAtom sid cid
    CEmptyBuilder => CKConstInt 13 0
    CNullToken    => CKConstInt 14 0
cseKeyOf instr ss = CKOp (opCode (instructionOp instr)) ss

public export
record ConInfo where
  constructor MkConInfo
  cellId   : UOpId
  sumId    : Nat
  ctorId   : Nat
  holeMask : Bits64
  fields   : List UOpId

-- Separating pureCse and heapCse makes barrier eviction O(depth) and reduces
-- the heap-read eviction theorem directly without scanning every op.
public export
record ScopeLayer where
  constructor MkScopeLayer
  rgnId    : RegionId
  isolated : Bool
  pureCse  : OptMap CseKey (List UOpNode)
  heapCse  : OptMap CseKey (List UOpNode)
  cons     : OptMap UOpId ConInfo

public export
ScopeStack : Type
ScopeStack = List ScopeLayer

public export
pushScopeLayer : RegionId -> Bool -> ScopeStack -> ScopeStack
pushScopeLayer rid iso sc = MkScopeLayer rid iso EmptyMap EmptyMap EmptyMap :: sc

insertBucket : CseKey -> UOpNode -> OptMap CseKey (List UOpNode) -> OptMap CseKey (List UOpNode)
insertBucket k e m =
  let prev = case lookupOptMap k m of
               Just es => es
               Nothing => []
  in insertOptMap k (e :: prev) m

public export
insertCseLayer : UOpNode -> ScopeLayer -> ScopeLayer
insertCseLayer e l =
  let k = cseKeyOf e.instr e.src
  in if isHeapReadOp e.op
       then { heapCse := insertBucket k e l.heapCse } l
       else { pureCse := insertBucket k e l.pureCse } l

||| Evict every heap-reading CSE entry (`FIELD`, `TAG`, `ARRAY_INDEX`) and clear
||| all active `ConInfo` records across every enclosing scope layer on a memory barrier.
public export
barrierHeapReads : ScopeStack -> ScopeStack
barrierHeapReads [] = []
barrierHeapReads (l :: ls) =
  MkScopeLayer l.rgnId l.isolated l.pureCse EmptyMap EmptyMap :: barrierHeapReads ls

public export
lookupCseList : List UOpNode -> UOpNode -> Maybe UOpId
lookupCseList [] _ = Nothing
lookupCseList (e :: es) nd =
  if e.ty == nd.ty && e.src == nd.src && e.instr == nd.instr
    then Just e.nodeId
    else lookupCseList es nd

public export
lookupCseLayer : ScopeLayer -> UOpNode -> Maybe UOpId
lookupCseLayer l nd =
  let mp = if isHeapReadOp nd.op then l.heapCse else l.pureCse
  in case lookupOptMap (cseKeyOf nd.instr nd.src) mp of
       Nothing => Nothing
       Just es => lookupCseList es nd

public export
lookupCse : ScopeStack -> UOpNode -> Maybe UOpId
lookupCse [] _ = Nothing
lookupCse (l :: ls) nd =
  case lookupCseLayer l nd of
    Just hit => Just hit
    Nothing  => if l.isolated then Nothing else lookupCse ls nd

public export
lookupCon : ScopeStack -> UOpId -> Maybe ConInfo
lookupCon [] _ = Nothing
lookupCon (l :: ls) u =
  case lookupOptMap u l.cons of
    Just ci => Just ci
    Nothing => if l.isolated then Nothing else lookupCon ls u

-- Machine-checked memory-barrier eviction theorems

||| Universal theorem: after a memory barrier, NO heap-reading CSE entry
||| (`OpField`, `OpTag`, `OpArrayIndex`) can EVER be returned from any scope layer.
public export
barrierEvictsHeapCse : (sc : ScopeStack) -> (nd : UOpNode) -> isHeapReadOp nd.op = True ->
                       lookupCse (barrierHeapReads sc) nd = Nothing
barrierEvictsHeapCse [] _ _ = Refl
barrierEvictsHeapCse (MkScopeLayer rid iso pureM _ _ :: ls) nd ho =
  rewrite ho in
  case iso of
    True  => Refl
    False => barrierEvictsHeapCse ls nd ho

||| Universal theorem: after a memory barrier, NO stale `ConInfo` cell record
||| remains visible in any scope layer.
public export
barrierClearsAllCons : (sc : ScopeStack) -> (u : UOpId) -> lookupCon (barrierHeapReads sc) u = Nothing
barrierClearsAllCons [] _ = Refl
barrierClearsAllCons (MkScopeLayer _ True  _ _ _ :: _)  _ = Refl
barrierClearsAllCons (MkScopeLayer _ False _ _ _ :: ls) u = barrierClearsAllCons ls u

-- Exact constant folding for ALU, Cast, and typed BuiltinSym calls

public export
canonicalBits : Width -> Signedness -> Integer -> ConstVal
canonicalBits w s raw = CBits w s (interpBits w s raw)

||| UTF-8 byte width of a Unicode scalar value (shared by `SymStrScalarBytes` and `SymStrBytesLength`).
public export
utf8ScalarBytes : Char -> Nat
utf8ScalarBytes c =
  let cp = ord c
  in if cp <= 0x7F then 1
     else if cp <= 0x7FF then 2
     else if cp <= 0xFFFF then 3
     else 4

||| Exact UTF-8 encoded byte length of a string (matches `idris_rt_str_bytes_length`).
public export
utf8ByteLength : String -> Nat
utf8ByteLength s = foldl (\acc, c => acc + utf8ScalarBytes c) 0 (unpack s)

public export
evalAluConst : AluOp -> Ty -> List ConstVal -> Maybe ConstVal
evalAluConst AluFNeg TF64 [CF64 bits] = Just (CF64 (xor bits doubleSignBit))
evalAluConst AluNot TBool [CBool b] = Just (CBool (not b))
evalAluConst AluNeg (TInt w s) [CBits w1 _ a] =
  if w == w1 then Just (canonicalBits w s (bitNeg w a)) else Nothing
evalAluConst AluBitNot (TInt w s) [CBits w1 _ a] =
  if w == w1 then Just (canonicalBits w s (bitNot w a)) else Nothing
evalAluConst AluPopcnt (TInt w s) [CBits w1 _ a] =
  if w == w1 then Just (canonicalBits w s (bitPopcnt w a)) else Nothing
evalAluConst AluClz (TInt w s) [CBits w1 _ a] =
  if w == w1 then Just (canonicalBits w s (bitClz w a)) else Nothing
evalAluConst AluCtz (TInt w s) [CBits w1 _ a] =
  if w == w1 then Just (canonicalBits w s (bitCtz w a)) else Nothing
evalAluConst AluBswap (TInt w s) [CBits w1 _ a] =
  if w == w1 then Just (canonicalBits w s (bitBswap w a)) else Nothing
evalAluConst AluEq TBool [CBool a, CBool b] = Just (CBool (a == b))
evalAluConst AluNe TBool [CBool a, CBool b] = Just (CBool (a /= b))
evalAluConst AluEq TBool [CChar a, CChar b] = Just (CBool (a == b))
evalAluConst AluNe TBool [CChar a, CChar b] = Just (CBool (a /= b))
evalAluConst (AluLop3 imm) (TInt w s) [CBits w1 _ a, CBits w2 _ b, CBits w3 _ c] =
  if w == w1 && w == w2 && w == w3 then Just (canonicalBits w s (bitLop3 w imm a b c)) else Nothing
evalAluConst AluPrmt (TInt W32 s) [CBits W32 _ a, CBits W32 _ b, CBits W32 _ sel] =
  Just (canonicalBits W32 s (bitPrmt a b sel))
evalAluConst aop _ [CBits w s a, CBits w2 _ b] =
  if w /= w2 then Nothing
  else case aop of
    AluAdd       => Just (canonicalBits w s (bitAdd w a b))
    AluSub       => Just (canonicalBits w s (bitSub w a b))
    AluMul       => Just (canonicalBits w s (bitMul w a b))
    AluAnd       => Just (canonicalBits w s (bitAnd w a b))
    AluOr        => Just (canonicalBits w s (bitOr w a b))
    AluXor       => Just (canonicalBits w s (bitXor w a b))
    AluRotl      => Just (canonicalBits w s (bitRotl w a b))
    AluMulHi     => Just (canonicalBits w s (bitMulHi w s a b))
    AluShlS      => Just (canonicalBits w Signed (bitShl w Signed a b))
    AluShlU      => Just (canonicalBits w Unsigned (bitShl w Unsigned a b))
    AluShrS      => Just (canonicalBits w Signed (bitShr w Signed a b))
    AluShrU      => Just (canonicalBits w Unsigned (bitShr w Unsigned a b))
    AluUDiv      => if maskBits w b == 0 then Nothing else Just (canonicalBits w Unsigned (bitUDiv w a b))
    AluURem      => if maskBits w b == 0 then Nothing else Just (canonicalBits w Unsigned (bitURem w a b))
    AluEuclidDiv => if maskBits w b == 0 then Nothing else Just (canonicalBits w Signed (bitEuclidDiv w a b))
    AluEuclidMod => if maskBits w b == 0 then Nothing else Just (canonicalBits w Signed (bitEuclidMod w a b))
    AluEq        => Just (CBool (bitEq w a b))
    AluNe        => Just (CBool (not (bitEq w a b)))
    AluSLt       => Just (CBool (bitSLt w a b))
    AluSLe       => Just (CBool (bitSLe w a b))
    AluULt       => Just (CBool (bitULt w a b))
    AluULe       => Just (CBool (bitULe w a b))
    AluMin       => Just (canonicalBits w s (bitMin w s a b))
    AluMax       => Just (canonicalBits w s (bitMax w s a b))
    _            => Nothing
evalAluConst _ _ _ = Nothing

public export
evalCastConst : CastOp -> Ty -> ConstVal -> Maybe ConstVal
evalCastConst CastZExt (TInt w2 s2) (CBits w1 _ a) = Just (canonicalBits w2 s2 (castZExtBits w1 w2 a))
evalCastConst CastSExt (TInt w2 s2) (CBits w1 _ a) = Just (canonicalBits w2 s2 (castSExtBits w1 w2 a))
evalCastConst CastTrunc (TInt w2 s2) (CBits w1 _ a) = Just (canonicalBits w2 s2 (castTruncBits w1 w2 a))
evalCastConst CastBitcast (TInt w2 s2) (CBits w1 _ a) =
  if w1 == w2 then Just (canonicalBits w2 s2 a) else Nothing
evalCastConst CastBitcast TF64 (CBits W64 _ a) = Just (CF64 (cast (maskBits W64 a)))
evalCastConst CastBitcast (TInt W64 s2) (CF64 bits) = Just (canonicalBits W64 s2 (cast bits))
evalCastConst CastBitcast TChar (CBits W32 _ a) =
  let u = maskBits W32 a
  in if isUnicodeScalar64 u then Just (CChar (chr (cast u))) else Nothing
evalCastConst CastBitcast (TInt W32 Unsigned) (CChar c) = Just (canonicalBits W32 Unsigned (cast (ord c)))
evalCastConst CastNumWiden TBig (CBits w s a) = Just (CBig (interpBits w s a))
evalCastConst CastNumNarrow (TInt w s) (CBig n) = Just (canonicalBits w s n)
evalCastConst _ _ _ = Nothing

||| Pure typed constant folding over the closed `BuiltinSym` ADT (ZERO strings!).
public export
foldBuiltinExtCallWithTy : BuiltinSym -> Ty -> List ConstVal -> Maybe ConstVal
foldBuiltinExtCallWithTy SymNatFromBig _ [CBig n] = Just (CBig (if n < 0 then 0 else n))
foldBuiltinExtCallWithTy SymBigAdd _ [CBig a, CBig b] = Just (CBig (a + b))
foldBuiltinExtCallWithTy SymBigSub _ [CBig a, CBig b] = Just (CBig (a - b))
foldBuiltinExtCallWithTy SymBigMul _ [CBig a, CBig b] = Just (CBig (a * b))
foldBuiltinExtCallWithTy SymBigNeg _ [CBig a] = Just (CBig (negate a))
foldBuiltinExtCallWithTy SymBigPred _ [CBig a] = Just (CBig (if a > 0 then a - 1 else 0))
foldBuiltinExtCallWithTy SymBigCmp _ [CBig a, CBig b] =
  let r : Integer = if a < b then -1 else if a > b then 1 else 0
  in Just (canonicalBits W32 Signed r)
foldBuiltinExtCallWithTy SymBigFromIntS _ [CBits w _ a] = Just (CBig (toSigned w a))
foldBuiltinExtCallWithTy SymBigFromIntU _ [CBits w _ a] = Just (CBig (maskBits w a))
foldBuiltinExtCallWithTy SymBigToInt (TInt w s) [CBig a] = Just (canonicalBits w s a)
foldBuiltinExtCallWithTy SymStrLength _ [CStr s] = Just (canonicalBits W64 Signed (cast (length s)))
foldBuiltinExtCallWithTy SymStrBytesLength _ [CStr s] = Just (canonicalBits W64 Signed (cast (utf8ByteLength s)))
foldBuiltinExtCallWithTy SymStrScalarBytes _ [CChar c] = Just (canonicalBits W64 Signed (cast (utf8ScalarBytes c)))
foldBuiltinExtCallWithTy SymStrCmp _ [CStr a, CStr b] =
  let r : Integer = if a < b then -1 else if a > b then 1 else 0
  in Just (canonicalBits W32 Signed r)
foldBuiltinExtCallWithTy _ _ _ = Nothing

-- Pure algebraic simplification (closed outcome ADT replaces in-place mutation + Maybe)

public export
data SimplifyOutcome
  = SimpNone
  | SimpAlias UOpId
  | SimpConst Ty ConstVal
  | SimpRewriteNode Instruction (List UOpId)

countInitBefore : Bits64 -> Nat -> Nat -> Nat
countInitBefore _ _ Z = 0
countInitBefore mask idx (S rem) =
  let bit : Bits64 = cast (pow2 idx)
      here : Nat = if (mask .&. bit) == 0 then 1 else 0
  in here + countInitBefore mask (S idx) rem
  where
    pow2 : Nat -> Integer
    pow2 Z     = 1
    pow2 (S k) = 2 * pow2 k

bitIsZero : Bits64 -> Nat -> Bool
bitIsZero mask idx = idx >= 64 || (mask .&. cast (pow2 idx)) == 0
  where
    pow2 : Nat -> Integer
    pow2 Z     = 1
    pow2 (S k) = 2 * pow2 k

allConsts : (UOpId -> Maybe ConstVal) -> List UOpId -> Maybe (List ConstVal)
allConsts _ [] = Just []
allConsts getC (u :: us) =
  case (getC u, allConsts getC us) of
    (Just c, Just cs) => Just (c :: cs)
    _ => Nothing

isBitsZero : Maybe ConstVal -> Bool
isBitsZero (Just (CBits w _ raw)) = maskBits w raw == 0
isBitsZero _                      = False

isBitsOne : Maybe ConstVal -> Bool
isBitsOne (Just (CBits w _ raw)) = maskBits w raw == 1
isBitsOne _                      = False

isBitsAllOnes : Maybe ConstVal -> Bool
isBitsAllOnes (Just (CBits w _ raw)) = maskBits w raw == widthMod w - 1
isBitsAllOnes _                      = False

mkZeroConst : Ty -> SimplifyOutcome
mkZeroConst (TInt w s) = SimpConst (TInt w s) (CBits w s 0)
mkZeroConst _          = SimpNone

||| A widening preserves all source bits. The caller checks the resolved
||| source has the exact result type, including signedness.
public export
integerRoundTrip : CastOp -> Ty -> UOpNode -> Maybe UOpId
integerRoundTrip CastTrunc (TInt _ _) inner =
  case (inner.flags, inner.ty, inner.instr, inner.src) of
    (0, TInt _ _, InstCast CastSExt, [x]) => Just x
    (0, TInt _ _, InstCast CastZExt, [x]) => Just x
    _                                     => Nothing
integerRoundTrip CastNumNarrow (TInt _ _) inner =
  case (inner.flags, inner.ty, inner.instr, inner.src) of
    (0, TBig, InstCast CastNumWiden, [x]) => Just x
    _                                     => Nothing
integerRoundTrip _ _ _ = Nothing

||| Pure algebraic simplification over a single already-operand-resolved node,
||| parameterized by an O(log N) node lookup function.
public export
trySimplifyPureWith : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> ScopeStack -> UOpNode -> SimplifyOutcome
trySimplifyPureWith getNd resolve sc nd =
  let getC : UOpId -> Maybe ConstVal
      getC u = case getNd (resolve u) of
                 Just cn => case (cn.op, cn.arg) of (OpConst, ArgConst cv) => Just cv; _ => Nothing
                 Nothing => Nothing
      isUnaryAlu : UOpId -> AluOp -> Maybe UOpId
      isUnaryAlu u target =
        case getNd u of
          Just un =>
            case (un.op, un.arg, un.src) of
              (OpAlu, ArgAlu a, [inner]) => if a == target then Just (resolve inner) else Nothing
              _ => Nothing
          Nothing => Nothing
  in case (nd.op, nd.arg, nd.src) of
    (OpAlu, ArgAlu aop, srcs) =>
      case allConsts getC srcs of
        Just cvals@(_ :: _) =>
          case evalAluConst aop nd.ty cvals of
            Just cv => SimpConst nd.ty cv
            Nothing => tryAluAlgebra getC isUnaryAlu aop srcs
        _ => tryAluAlgebra getC isUnaryAlu aop srcs
    (OpCast, ArgCast cop, [s0]) =>
      let sameTy = case getNd s0 of Just sn => sn.ty == nd.ty; Nothing => False
      in if sameTy && (cop == CastBitcast || cop == CastSExt || cop == CastZExt || cop == CastTrunc)
           then SimpAlias s0
         else case (nd.flags, getNd s0 >>= integerRoundTrip cop nd.ty) of
           (0, Just xRaw) =>
             let x = resolve xRaw in case getNd x of
               Just xn => if xn.ty == nd.ty then SimpAlias x else foldCastConst getC cop s0
               _ => foldCastConst getC cop s0
           _ => foldCastConst getC cop s0
    (OpWhere, ArgNone, [c, t, f]) =>
      case getC c of
        Just (CBool True)  => SimpAlias t
        Just (CBool False) => SimpAlias f
        _ =>
          if t == f then SimpAlias t
          else case (getC t, getC f) of
            (Just (CBool True),  Just (CBool False)) => SimpAlias c
            (Just (CBool False), Just (CBool True))  => SimpRewriteNode (InstAlu AluNot) [c]
            _ =>
              let tryMinMax : SimplifyOutcome
                  tryMinMax =
                    case (nd.ty, getNd c) of
                      (TInt _ sgn, Just cnd) =>
                        case (cnd.op, cnd.arg, cnd.src) of
                          (OpAlu, ArgAlu cmp, [xRaw, yRaw]) =>
                            let sCmp = (cmp == AluSLt || cmp == AluSLe) && sgn == Signed
                                uCmp = (cmp == AluULt || cmp == AluULe) && sgn == Unsigned
                                x = resolve xRaw
                                y = resolve yRaw
                            in if sCmp || uCmp then
                                 if x == t && y == f then SimpRewriteNode (InstAlu AluMin) [x, y]
                                 else if x == f && y == t then SimpRewriteNode (InstAlu AluMax) [x, y]
                                 else SimpNone
                               else SimpNone
                          _ => SimpNone
                      _ => SimpNone
              in case tryMinMax of
                   SimpNone =>
                     case isUnaryAlu c AluNot of
                       Just cInner => SimpRewriteNode InstWhere [cInner, f, t]
                       Nothing     => SimpNone
                   hit => hit
    (OpField, ArgField sid cid fidx, [cell]) =>
      case lookupCon sc cell of
        Just ci =>
          if ci.sumId == sid && ci.ctorId == cid && bitIsZero ci.holeMask fidx
            then let pk = countInitBefore ci.holeMask 0 fidx
                 in case listNth pk ci.fields of
                      Just fv => SimpAlias (resolve fv)
                      Nothing => SimpNone
            else SimpNone
        Nothing => SimpNone
    (OpTag, ArgNone, [cell]) =>
      case lookupCon sc cell of
        Just ci => SimpConst (TInt W32 Unsigned) (CBits W32 Unsigned (cast ci.ctorId))
        Nothing =>
          case getNd cell of
            Just cn =>
              case (cn.op, cn.arg) of
                (OpReuse, ArgReuse _ cid _)     => SimpConst (TInt W32 Unsigned) (CBits W32 Unsigned (cast cid))
                (OpConst, ArgConst (CAtom _ cid)) => SimpConst (TInt W32 Unsigned) (CBits W32 Unsigned (cast cid))
                _ => SimpNone
            Nothing => SimpNone
    _ => SimpNone
  where
    foldCastConst : (UOpId -> Maybe ConstVal) -> CastOp -> UOpId -> SimplifyOutcome
    foldCastConst getC cop s0 =
      case getC s0 of
        Just cv =>
          case evalCastConst cop nd.ty cv of
            Just res => SimpConst nd.ty res
            Nothing  => SimpNone
        Nothing => SimpNone

    notFloat : UOpId -> Bool
    notFloat u =
      case getNd u of
        Just n  => not (isFloatTy n.ty)
        Nothing => False

    tryAluAlgebra : (UOpId -> Maybe ConstVal) -> (UOpId -> AluOp -> Maybe UOpId) ->
                    AluOp -> List UOpId -> SimplifyOutcome
    tryAluAlgebra _ isUnary aop [s0] =
      if aop == AluNot || aop == AluNeg || aop == AluBitNot then
        case isUnary s0 aop of
          Just inner => SimpAlias inner
          Nothing =>
            if aop == AluNot then
              case getNd s0 of
                Just inner =>
                  case (inner.op, inner.arg, inner.src) of
                    (OpAlu, ArgAlu AluEq, [a, b]) => SimpRewriteNode (InstAlu AluNe) [resolve a, resolve b]
                    (OpAlu, ArgAlu AluNe, [a, b]) => SimpRewriteNode (InstAlu AluEq) [resolve a, resolve b]
                    _ => SimpNone
                Nothing => SimpNone
            else SimpNone
      else SimpNone
    tryAluAlgebra getC _ aop [x, y] =
      let cx = getC x
          cy = getC y
      in case aop of
        AluAdd => if isBitsZero cy then SimpAlias x else if isBitsZero cx then SimpAlias y else SimpNone
        AluSub => if isBitsZero cy then SimpAlias x else if x == y then mkZeroConst nd.ty else SimpNone
        AluMul => if isBitsOne cy then SimpAlias x
                  else if isBitsOne cx then SimpAlias y
                  else if isBitsZero cy || isBitsZero cx then mkZeroConst nd.ty
                  else SimpNone
        AluEuclidDiv => if isBitsOne cy then SimpAlias x else SimpNone
        AluUDiv      => if isBitsOne cy then SimpAlias x else SimpNone
        AluEuclidMod => if isBitsOne cy then mkZeroConst nd.ty else SimpNone
        AluURem      => if isBitsOne cy then mkZeroConst nd.ty else SimpNone
        AluAnd => if x == y || isBitsAllOnes cy then SimpAlias x
                  else if isBitsAllOnes cx then SimpAlias y
                  else if isBitsZero cy || isBitsZero cx then mkZeroConst nd.ty
                  else SimpNone
        AluOr  => if x == y || isBitsZero cy || isBitsAllOnes cx then SimpAlias x
                  else if isBitsZero cx || isBitsAllOnes cy then SimpAlias y
                  else SimpNone
        AluXor => if x == y then mkZeroConst nd.ty
                  else if isBitsZero cy then SimpAlias x
                  else if isBitsZero cx then SimpAlias y
                  else SimpNone
        AluShlS => if isBitsZero cy then SimpAlias x else SimpNone
        AluShlU => if isBitsZero cy then SimpAlias x else SimpNone
        AluShrS => if isBitsZero cy then SimpAlias x else SimpNone
        AluShrU => if isBitsZero cy then SimpAlias x else SimpNone
        AluMin => case nd.ty of TInt _ _ => if x == y then SimpAlias x else SimpNone; _ => SimpNone
        AluMax => case nd.ty of TInt _ _ => if x == y then SimpAlias x else SimpNone; _ => SimpNone
        AluEq  => if x == y && notFloat x then SimpConst TBool (CBool True) else SimpNone
        AluSLe => if x == y then SimpConst TBool (CBool True) else SimpNone
        AluULe => if x == y then SimpConst TBool (CBool True) else SimpNone
        AluNe  => if x == y && notFloat x then SimpConst TBool (CBool False) else SimpNone
        AluSLt => if x == y then SimpConst TBool (CBool False) else SimpNone
        AluULt => if x == y then SimpConst TBool (CBool False) else SimpNone
        _ => SimpNone
    tryAluAlgebra _ _ _ _ = SimpNone
