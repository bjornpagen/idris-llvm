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
import UOp.Pass.DivConst
import UOp.Typed
import UOp.Types
import UOp.Value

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
isPureExtNode : UOpNode -> Bool
isPureExtNode nd =
  case nd.instr of
    InstExtCall (BuiltinCall bs) => extCanHashCons (builtinExtSym bs)
    _ => False

-- A home identifies scope, not execution time. Only an evaluated statement
-- can cut off this walk. Every newly demanded operand must be safe here.
export
readyValuesST : STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> Bound Definitions -> (UOpId -> ST s (Maybe Bool)) ->
                List UOpId -> ST s Bool
readyValuesST _ _ _ _ [] = pure True
readyValuesST nodes args cap scheduled roots = do
  wl <- newVisitWorklist cap
  ok <- newSTRef True
  let enqueue = \xs => forEachST xs (\u => ifST (within cap u)
        (do _ <- pushWorklist wl u; pure ()) (writeSTRef ok False))
  enqueue roots
  drainVisitOnce wl (\u => do
    True <- readSTRef ok | False => pure ()
    case !(scheduled u) of
      Just before => writeSTRef ok before
      Nothing => do
        Just nd <- lookupNatMap nodes u | Nothing => containsNatMap args u >>= writeSTRef ok
        ifST (floatingRecipe nd && scalar nd.instr) (enqueue nd.src) (writeSTRef ok False))
  readSTRef ok
  where
    scalar : Instruction -> Bool
    scalar (InstConst _) = True
    scalar InstWhere = True
    scalar (InstAlu op) = not (aluRequiresNonZero op) && case op of
      AluFDiv => False; AluRecip => False; AluFPow => False; AluSqrt => False
      AluSin => False; AluCos => False; AluTan => False; AluASin => False
      AluACos => False; AluATan => False; AluExp => False; AluLog => False
      AluExp2 => False; AluLog2 => False; AluRsqrt => False
      _ => True
    scalar _ = False

-- Invariant-preserving flat graph edit helpers (no identity constructor aliases)

||| Construct a constant node deriving `ty = constTy cv`, `src = []`.
public export
mkConstNode : UOpId -> RegionId -> ConstVal -> UOpNode
mkConstNode nid home cv = (mkPureNode nid (constTy cv) home [] (InstConst cv)).node

public export
reparentRegion : Maybe RegionId -> RegionNode -> RegionNode
reparentRegion par r = {parent := par} r

public export
withGraphNodes : List UOpNode -> FnGraph -> FnGraph
withGraphNodes ns g = {nodes := ns} g

public export
withGraphBody : List UOpNode -> List RegionNode -> FnGraph -> FnGraph
withGraphBody ns rs g = {nodes := ns, regions := rs} g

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
  | CKField UOpId Nat

public export
Eq CseKey where
  CKConstStr a       == CKConstStr b       = a == b
  CKConstInt t1 v1   == CKConstInt t2 v2   = t1 == t2 && v1 == v2
  CKConstAtom s1 c1  == CKConstAtom s2 c2  = s1 == s2 && c1 == c2
  CKOp o1 ss1        == CKOp o2 ss2        = o1 == o2 && ss1 == ss2
  CKField u i        == CKField v j        = u == v && i == j
  _                  == _                  = False

cseKeyTag : CseKey -> Nat
cseKeyTag (CKConstStr _)    = 0
cseKeyTag (CKConstInt _ _)  = 1
cseKeyTag (CKConstAtom _ _) = 2
cseKeyTag (CKOp _ _)        = 3
cseKeyTag (CKField _ _)     = 4

thenCmp : Ordering -> Lazy Ordering -> Ordering
thenCmp EQ y = y
thenCmp r  _ = r

public export
Ord CseKey where
  compare (CKConstStr a)      (CKConstStr b)      = compare a b
  compare (CKConstInt t1 v1)  (CKConstInt t2 v2)  = thenCmp (compare t1 t2) (compare v1 v2)
  compare (CKConstAtom s1 c1) (CKConstAtom s2 c2) = thenCmp (compare s1 s2) (compare c1 c2)
  compare (CKOp o1 ss1)       (CKOp o2 ss2)       = thenCmp (compare o1 o2) (compare ss1 ss2)
  compare (CKField u i)       (CKField v j)       = thenCmp (compare u v) (compare i j)
  compare a                   b                   = compare (cseKeyTag a) (cseKeyTag b)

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
    CFin _ v      => CKConstInt 13 (cast v)
cseKeyOf (InstField _ _ i) [u] = CKField u i
cseKeyOf instr ss = CKOp (opCode (instructionOp instr)) ss

-- Only construction supplies fields. A checked tag or a switch edge can
-- identify a variant but must never manufacture its payload.
public export
data ConInfo
  = BuiltCell Nat Nat Bits64 (List UOpId)
  | CheckedTag Integer
  | DefaultEdgeOf (List (Integer,RegionId)) RegionId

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
insertBucket k e m = insertOptMap k (e :: maybe [] id (lookupOptMap k m)) m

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
inScope : (ScopeLayer -> Maybe a) -> ScopeStack -> Maybe a
inScope _ [] = Nothing
inScope ask (l :: ls) = case ask l of
  Just value => Just value
  Nothing => if l.isolated then Nothing else inScope ask ls

public export
findCse : Bool -> UOpNode -> ScopeStack -> Maybe UOpId
findCse heap nd = inScope (matching (cseKeyOf nd.instr nd.src))
  where
    matching : CseKey -> ScopeLayer -> Maybe UOpId
    matching k l = do
      bucket <- lookupOptMap k (if heap then l.heapCse else l.pureCse)
      map (.nodeId) (find (\e => e.ty == nd.ty && e.src == nd.src && e.instr == nd.instr) bucket)

public export
lookupCse : ScopeStack -> UOpNode -> Maybe UOpId
lookupCse sc nd = findCse (isHeapReadOp nd.op) nd sc

public export
lookupCon : ScopeStack -> UOpId -> Maybe ConInfo
lookupCon sc u = inScope (\l => lookupOptMap u l.cons) sc

-- Machine-checked memory-barrier eviction theorems

||| Universal theorem: after a memory barrier, NO heap-reading CSE entry
||| (`OpField`, `OpTag`, `OpArrayIndex`) can EVER be returned from any scope layer.
public export
barrierEvictsHeapCse : (sc : ScopeStack) -> (nd : UOpNode) -> isHeapReadOp nd.op = True ->
                       lookupCse (barrierHeapReads sc) nd = Nothing
barrierEvictsHeapCse sc nd ho = rewrite ho in emptyReads sc
  where
    emptyReads : (s : ScopeStack) -> findCse True nd (barrierHeapReads s) = Nothing
    emptyReads [] = Refl
    emptyReads (MkScopeLayer _ True _ _ _ :: _) = Refl
    emptyReads (MkScopeLayer _ False _ _ _ :: rest) = emptyReads rest

||| Universal theorem: after a memory barrier, NO stale `ConInfo` cell record
||| remains visible in any scope layer.
public export
barrierClearsAllCons : (sc : ScopeStack) -> (u : UOpId) -> lookupCon (barrierHeapReads sc) u = Nothing
barrierClearsAllCons [] _ = Refl
barrierClearsAllCons (MkScopeLayer _ True  _ _ _ :: _)  _ = Refl
barrierClearsAllCons (MkScopeLayer _ False _ _ _ :: ls) u = barrierClearsAllCons ls u

-- Exact constant folding for ALU, Cast, and typed BuiltinSym calls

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
utf8ByteLength : List Char -> Nat
utf8ByteLength = foldl (\acc, c => acc + utf8ScalarBytes c) 0

ordToI32 : Ordering -> ConstVal
ordToI32 LT = canonicalBits W32 Signed (-1)
ordToI32 EQ = canonicalBits W32 Signed 0
ordToI32 GT = canonicalBits W32 Signed 1

||| Constant folding of pure operations with a known builtin identity.
||| Enforces the builtin's exact ABI operand and result types at the boundary.
public export
foldBuiltinExtCallWithTy : BuiltinSym -> Ty -> List ConstVal -> Maybe ConstVal
foldBuiltinExtCallWithTy bs ty args =
  if ty /= (builtinExtSym bs).ret then Nothing else case (bs, args) of
    (SymNatFromBig,     [CBig n])               => Just (CBig (if n < 0 then 0 else n))
    (SymBigAdd,         [CBig a, CBig b])       => Just (CBig (a + b))
    (SymBigSub,         [CBig a, CBig b])       => Just (CBig (a - b))
    (SymBigMul,         [CBig a, CBig b])       => Just (CBig (a * b))
    (SymBigNeg,         [CBig a])               => Just (CBig (negate a))
    (SymBigPred,        [CBig a])               => Just (CBig (if a > 0 then a - 1 else 0))
    (SymBigCmp,         [CBig a, CBig b])       => Just (ordToI32 (compare a b))
    (SymBigFromIntS,    [CBits W64 Signed a])   => Just (CBig (toSigned W64 a))
    (SymBigFromIntU,    [CBits W64 Unsigned a]) => Just (CBig (maskBits W64 a))
    (SymBigToInt,       [CBig a])               => Just (canonicalBits W64 Signed a)
    (SymStrLength,      [CStr s])               => Just (canonicalBits W64 Signed (cast (length s)))
    (SymStrBytesLength, [CStr s])               => Just (canonicalBits W64 Signed (cast (utf8ByteLength (unpack s))))
    (SymStrScalarBytes, [CChar c])              => Just (canonicalBits W64 Signed (cast (utf8ScalarBytes c)))
    (SymStrCmp,         [CStr a, CStr b])       => Just (ordToI32 (compare a b))
    _                                           => Nothing

-- Pure algebraic simplification (closed outcome ADT replaces in-place mutation + Maybe)

public export
data SimplifyOutcome : Type where
  SimpNone : SimplifyOutcome
  SimpAlias : UOpId -> SimplifyOutcome
  SimpConst : ConstVal -> SimplifyOutcome
  SimpRewriteNode : (ins : Instruction) -> (xs : List UOpId) ->
                    {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
                    {auto 0 arity : Fits ins xs} ->
                    {auto 0 contextual : intrinsicResult ins = Nothing} -> SimplifyOutcome
  SimpRecipe : PeepExpr -> SimplifyOutcome

-- A hole consumes a logical slot but no operand. Once the finite mask
-- runs out, even a very high field number costs no further traversal.
public export
packedField : Bits64 -> Nat -> Maybe Nat
packedField 0 i = Just i
packedField mask Z = if (mask .&. 1) == 0 then Just Z else Nothing
packedField mask (S i) =
  let rest = packedField (shiftR mask 1) i
  in if (mask .&. 1) == 0 then map S rest else rest

-- Only a live construction can supply an operand. No vector is needed
-- for the head, the common read after constructing a product.
public export
data FieldAccess : (0 slot : Maybe Nat) -> (0 inputs : List a) -> Type where
  NoInput : FieldAccess i []
  Unfilled : FieldAccess Nothing (x :: xs)
  FirstInput : (v : a) -> FieldAccess (Just Z) (v :: xs)
  LaterInput : (i : Nat) -> (vs : List a) -> FieldAccess (Just (S i)) (x :: vs)

public export
fieldAccess : (i : Maybe Nat) -> (xs : List a) -> FieldAccess i xs
fieldAccess _ [] = NoInput
fieldAccess Nothing (_ :: _) = Unfilled
fieldAccess (Just Z) (x :: _) = FirstInput x
fieldAccess (Just (S i)) (_ :: xs) = LaterInput i xs

-- Ordering comparisons fix signedness independently of the `Where` result type;
-- `AluMin`/`AluMax` take signedness from `nd.ty`, so the two must agree.
ordCmpSign : AluOp -> Maybe Signedness
ordCmpSign AluSLt = Just Signed
ordCmpSign AluSLe = Just Signed
ordCmpSign AluULt = Just Unsigned
ordCmpSign AluULe = Just Unsigned
ordCmpSign _      = Nothing

constBits : Width -> Signedness -> Maybe ConstVal -> Maybe Integer
constBits w s (Just (CBits cw cs raw)) =
  if cw == w && cs == s then Just (maskBits w raw) else Nothing
constBits _ _ _ = Nothing

||| A widening preserves all source bits when the intermediate width strictly
||| exceeds the truncated target. The caller checks exact result-type equality.
public export
integerRoundTrip : CastOp -> Ty -> UOpNode -> Maybe UOpId
integerRoundTrip CastTrunc (TInt wDst _) inner =
  case (inner.ty, inner.instr, inner.src) of
    (TInt wMid _, InstCast CastSExt, [x]) => if widthBits wDst < widthBits wMid then Just x else Nothing
    (TInt wMid _, InstCast CastZExt, [x]) => if widthBits wDst < widthBits wMid then Just x else Nothing
    _                                     => Nothing
integerRoundTrip CastBitcast _ inner =
  case (inner.instr, inner.src) of
    (InstCast CastBitcast, [x]) => Just x
    _                           => Nothing
integerRoundTrip CastNumNarrow (TInt _ _) inner =
  case (inner.ty, inner.instr, inner.src) of
    (TBig, InstCast CastNumWiden, [x]) => Just x
    _                                  => Nothing
integerRoundTrip _ _ _ = Nothing

||| Pure algebraic simplification over a single already-operand-resolved node,
||| parameterized by an O(log N) node lookup function.
public export
trySimplifyPureWith : (UOpId -> Maybe Ty) -> (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> UOpNode -> SimplifyOutcome
trySimplifyPureWith getTy getNd resolve nd =
  case (nd.instr, nd.src) of
    (InstAlu aop, [s0]) =>
      case getNd (resolve s0) of
        Nothing    => SimpNone
        Just inner => case inner.instr of
          InstConst c0 => maybe SimpNone SimpConst $ foldAlu aop nd.ty [c0]
          _            => tryUnaryAlu aop inner
    (InstAlu aop, [x, y]) =>
      let cx = getC x; cy = getC y
      in case (cx, cy) of
        (Just vx, Just vy) => case maybe SimpNone SimpConst $ foldAlu aop nd.ty [vx, vy] of
          SimpNone => tryBinAlu aop x y cx cy
          hit      => hit
        _ => tryBinAlu aop x y cx cy
    (InstAlu aop, [a, b, c]) =>
      case (getC a, getC b, getC c) of
        (Just va, Just vb, Just vc) => maybe SimpNone SimpConst $ foldAlu aop nd.ty [va, vb, vc]
        _                           => SimpNone
    (InstCast cop, [s0]) =>
      if getTy s0 == Just nd.ty && (cop == CastBitcast || cop == CastSExt || cop == CastZExt || cop == CastTrunc)
        then SimpAlias s0
        else case getNd (resolve s0) of
          Nothing    => SimpNone
          Just inner => case tryRoundTrip cop inner of
            SimpNone => case inner.instr of
              InstConst cv => maybe SimpNone SimpConst (foldCast cop nd.ty cv)
              _            => SimpNone
            hit => hit
    (InstWhere, [c, t, f]) =>
      let mc = getNd (resolve c)
      in case mc of
        Just cn => case cn.instr of
          InstConst (CBool True)  => SimpAlias t
          InstConst (CBool False) => SimpAlias f
          _                       => simplifyWhere mc c t f
        Nothing => simplifyWhere Nothing c t f
    _ => SimpNone
  where
    getC : UOpId -> Maybe ConstVal
    getC u = case getNd (resolve u) of
      Just cn => case cn.instr of InstConst cv => Just cv; _ => Nothing
      Nothing => Nothing

    isScrut : UOpId -> Bool
    isScrut u = maybe False isScrutTyBool (getTy u)

    hasIntSign : Signedness -> UOpId -> Bool
    hasIntSign s u = case getTy u of
      Just (TInt _ su) => su == s
      _                => False

    tryRoundTrip : CastOp -> UOpNode -> SimplifyOutcome
    tryRoundTrip cop inner = case integerRoundTrip cop nd.ty inner of
      Nothing => SimpNone
      Just xRaw =>
        let x = resolve xRaw
        in case getTy x of
          Nothing => SimpNone
          Just ty =>
            if ty == nd.ty then SimpAlias x
            else case (cop, ty, nd.ty) of
              (CastNumNarrow, TInt w1 Unsigned, TInt w2 _) =>
                if widthBits w1 < widthBits w2 then SimpRewriteNode (InstCast CastZExt) [x]
                else if w1 == w2 then SimpRewriteNode (InstCast CastBitcast) [x]
                else SimpNone
              _ => SimpNone

    simplifyWhere : Maybe UOpNode -> UOpId -> UOpId -> UOpId -> SimplifyOutcome
    simplifyWhere mc c t f =
      if t == f then SimpAlias t
      else case nd.ty of
        TBool => case (getC t, getC f) of
          (Just (CBool True),  Just (CBool False)) => SimpAlias c
          (Just (CBool False), Just (CBool True))  => SimpRewriteNode (InstAlu AluNot) [c]
          _                                        => tryWhereCond mc t f
        _ => tryWhereCond mc t f
      where
        tryWhereCond : Maybe UOpNode -> UOpId -> UOpId -> SimplifyOutcome
        tryWhereCond Nothing _ _ = SimpNone
        tryWhereCond (Just cn) t f = case (nd.ty, cn.instr, cn.src) of
          (TInt _ s, InstAlu cmp, [xRaw, yRaw]) =>
            let x = resolve xRaw; y = resolve yRaw
            in if ordCmpSign cmp == Just s then
                 if x == t && y == f then SimpRewriteNode (InstAlu AluMin) [x, y]
                 else if x == f && y == t then SimpRewriteNode (InstAlu AluMax) [x, y]
                 else SimpNone
               else SimpNone
          (_, InstAlu AluNot, [inner]) => SimpRewriteNode InstWhere [resolve inner, f, t]
          _                            => SimpNone

    tryIntBin : Width -> Signedness -> AluOp -> UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> SimplifyOutcome
    tryIntBin w s aop x y cx cy =
      let bx = constBits w s cx
          by = constBits w s cy
          zero = SimpConst (CBits w s 0)
          ones = Just (widthMod w - 1)
      in case aop of
        AluAdd => if by == Just 0 then SimpAlias x else if bx == Just 0 then SimpAlias y else SimpNone
        AluSub => if by == Just 0 then SimpAlias x else if x == y then zero else SimpNone
        AluMul => if by == Just 1 then SimpAlias x
                  else if bx == Just 1 then SimpAlias y
                  else if by == Just 0 || bx == Just 0 then zero
                  else SimpNone
        AluEuclidDiv => if s == Signed && by == Just 1 then SimpAlias x else SimpNone
        AluUDiv      => if s == Unsigned && by == Just 1 then SimpAlias x else SimpNone
        AluEuclidMod => if s == Signed && by == Just 1 then zero else SimpNone
        AluURem      => if s == Unsigned && by == Just 1 then zero else SimpNone
        AluAnd => if x == y || by == ones then SimpAlias x
                  else if bx == ones then SimpAlias y
                  else if by == Just 0 || bx == Just 0 then zero
                  else SimpNone
        AluOr  => if x == y || by == Just 0 || bx == ones then SimpAlias x
                  else if bx == Just 0 || by == ones then SimpAlias y
                  else SimpNone
        AluXor => if x == y then zero
                  else if by == Just 0 then SimpAlias x
                  else if bx == Just 0 then SimpAlias y
                  else SimpNone
        AluShlS => if s == Signed && by == Just 0 then SimpAlias x else SimpNone
        AluShlU => if s == Unsigned && by == Just 0 then SimpAlias x else SimpNone
        AluShrS => if s == Signed && by == Just 0 then SimpAlias x else SimpNone
        AluShrU => if s == Unsigned && by == Just 0 then SimpAlias x else SimpNone
        AluMin  => if x == y then SimpAlias x else SimpNone
        AluMax  => if x == y then SimpAlias x else SimpNone
        _ => SimpNone

    tryUnaryAlu : AluOp -> UOpNode -> SimplifyOutcome
    tryUnaryAlu aop inner = case (aop, nd.ty, inner.instr, inner.src) of
      (AluNot, TBool, InstAlu AluNot, [x]) => SimpAlias (resolve x)
      (AluNeg, TInt _ _, InstAlu AluNeg, [x]) =>
        if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
      (AluBitNot, TInt _ _, InstAlu AluBitNot, [x]) =>
        if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
      (AluNot, TBool, InstAlu AluEq, [a, b]) =>
        let ra = resolve a; rb = resolve b
        in if isScrut ra && getTy ra == getTy rb then SimpRewriteNode (InstAlu AluNe) [ra, rb] else SimpNone
      (AluNot, TBool, InstAlu AluNe, [a, b]) =>
        let ra = resolve a; rb = resolve b
        in if isScrut ra && getTy ra == getTy rb then SimpRewriteNode (InstAlu AluEq) [ra, rb] else SimpNone
      _ => SimpNone

    tryBinAlu : AluOp -> UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> SimplifyOutcome
    tryBinAlu aop x y cx cy = case nd.ty of
      TInt w s => tryIntBin w s aop x y cx cy
      TBool => if x /= y then SimpNone else case aop of
        AluEq  => if isScrut x then SimpConst (CBool True) else SimpNone
        AluNe  => if isScrut x then SimpConst (CBool False) else SimpNone
        AluSLe => if hasIntSign Signed x then SimpConst (CBool True) else SimpNone
        AluSLt => if hasIntSign Signed x then SimpConst (CBool False) else SimpNone
        AluULe => if hasIntSign Unsigned x then SimpConst (CBool True) else SimpNone
        AluULt => if hasIntSign Unsigned x then SimpConst (CBool False) else SimpNone
        _ => SimpNone
      _ => SimpNone
