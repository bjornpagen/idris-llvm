-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure algebraic simplification, exact constant folding, `SortedMap`-backed
||| scoped CSE, and machine-checked memory-barrier eviction proofs.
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

public export
isHeapReadOp : Op -> Bool
isHeapReadOp OpField = True
isHeapReadOp OpTag = True
isHeapReadOp OpArrayIndex = True
isHeapReadOp _ = False

public export
isPureExtNode : UOpNode -> Bool
isPureExtNode nd = case nd.instr of
  InstExtCall (BuiltinCall bs) => extCanHashCons (builtinExtSym bs)
  _ => False

export
readyValuesST : STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> Bound Definitions ->
                (UOpId -> ST s (Maybe Bool)) -> List UOpId -> ST s Bool
readyValuesST _ _ _ _ [] = pure True
readyValuesST nodes args cap scheduled roots = do
  ok <- newSTRef True
  res <- visitOnceCheckedST cap roots (\u => do
    True <- readSTRef ok | False => pure []
    case !(scheduled u) of
      Just before => writeSTRef ok before >> pure []
      Nothing => do
        Just nd <- lookupNatMap nodes u | Nothing => containsNatMap args u >>= writeSTRef ok >> pure []
        ifST (floatingRecipe nd && scalar nd.instr) (pure nd.src) (writeSTRef ok False >> pure []))
  case res of
    Left _ => pure False
    Right _ => readSTRef ok
  where
    scalar : Instruction -> Bool
    scalar (InstConst _) = True
    scalar InstWhere = True
    scalar (InstAlu op) = not (aluRequiresNonZero op) && not (elem op
      [ AluFDiv, AluRecip, AluFPow, AluSqrt, AluSin, AluCos, AluTan
      , AluASin, AluACos, AluATan, AluExp, AluLog, AluExp2, AluLog2, AluRsqrt ])
    scalar _ = False

public export
mkConstNode : UOpId -> RegionId -> ConstVal -> UOpNode
mkConstNode nid home cv = (mkPureNode nid (constTy cv) home [] (InstConst cv)).node

public export
reparentRegion : Maybe RegionId -> RegionNode -> RegionNode
reparentRegion par r = { parent := par } r

public export
withGraphNodes : List UOpNode -> FnGraph -> FnGraph
withGraphNodes ns g = { nodes := ns } g

public export
withGraphBody : List UOpNode -> List RegionNode -> FnGraph -> FnGraph
withGraphBody ns rs g = { nodes := ns, regions := rs } g

public export
data OptMap : Type -> Type -> Type where
  EmptyMap  : OptMap k v
  FilledMap : SortedMap k v -> OptMap k v

lookupOptMap : k -> OptMap k v -> Maybe v
lookupOptMap _ EmptyMap = Nothing
lookupOptMap k (FilledMap m) = lookup k m

public export
insertOptMap : Ord k => k -> v -> OptMap k v -> OptMap k v
insertOptMap k v EmptyMap = FilledMap (singleton k v)
insertOptMap k v (FilledMap m) = FilledMap (insert k v m)

public export
data CseKey
  = CKConstStr String
  | CKConstInt Nat Integer
  | CKConstAtom Nat Nat
  | CKOp Bits8 (List UOpId)
  | CKField UOpId Nat

public export
Eq CseKey where
  CKConstStr a == CKConstStr b = a == b
  CKConstInt t1 v1 == CKConstInt t2 v2 = t1 == t2 && v1 == v2
  CKConstAtom s1 c1 == CKConstAtom s2 c2 = s1 == s2 && c1 == c2
  CKOp o1 ss1 == CKOp o2 ss2 = o1 == o2 && ss1 == ss2
  CKField u i == CKField v j = u == v && i == j
  _ == _ = False

cseKeyTag : CseKey -> Nat
cseKeyTag (CKConstStr _) = 0
cseKeyTag (CKConstInt _ _) = 1
cseKeyTag (CKConstAtom _ _) = 2
cseKeyTag (CKOp _ _) = 3
cseKeyTag (CKField _ _) = 4

thenCmp : Ordering -> Lazy Ordering -> Ordering
thenCmp EQ y = y
thenCmp r _ = r

public export
Ord CseKey where
  compare (CKConstStr a) (CKConstStr b) = compare a b
  compare (CKConstInt t1 v1) (CKConstInt t2 v2) = thenCmp (compare t1 t2) (compare v1 v2)
  compare (CKConstAtom s1 c1) (CKConstAtom s2 c2) = thenCmp (compare s1 s2) (compare c1 c2)
  compare (CKOp o1 ss1) (CKOp o2 ss2) = thenCmp (compare o1 o2) (compare ss1 ss2)
  compare (CKField u i) (CKField v j) = thenCmp (compare u v) (compare i j)
  compare a b = compare (cseKeyTag a) (cseKeyTag b)

cseKeyOf : Instruction -> List UOpId -> CseKey
cseKeyOf (InstConst cv) _ = case cv of
  CStr s => CKConstStr s
  CUnit => CKConstInt 0 0
  CBool b => CKConstInt 1 (if b then 1 else 0)
  CBits w s raw => CKConstInt (2 + cast (widthCode w) * 2 + cast (signedCode s)) (maskBits w raw)
  CF64 bits => CKConstInt 10 (cast bits)
  CChar c => CKConstInt 11 (cast (ord c))
  CBig n => CKConstInt 12 n
  CAtom sid cid => CKConstAtom sid cid
  CFin _ v => CKConstInt 13 (cast v)
cseKeyOf (InstField _ _ i) [u] = CKField u i
cseKeyOf instr ss = CKOp (opCode (instructionOp instr)) ss

public export
data ConInfo
  = BuiltCell Nat
  | CheckedTag Integer
  | DefaultEdgeOf (List (Integer, RegionId)) RegionId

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

public export
insertCseLayer : UOpNode -> ScopeLayer -> ScopeLayer
insertCseLayer e l =
  let k = cseKeyOf e.instr e.src
      put = \m => insertOptMap k (e :: fromMaybe [] (lookupOptMap k m)) m
  in if isHeapReadOp e.op
       then { heapCse := put l.heapCse } l
       else { pureCse := put l.pureCse } l

public export
barrierHeapReads : ScopeStack -> ScopeStack
barrierHeapReads [] = []
barrierHeapReads (l :: ls) =
  MkScopeLayer l.rgnId l.isolated l.pureCse EmptyMap EmptyMap :: barrierHeapReads ls

public export
inScope : (ScopeLayer -> Maybe a) -> ScopeStack -> Maybe a
inScope _ [] = Nothing
inScope ask (l :: ls) = case ask l of
  Just v => Just v
  Nothing => if l.isolated then Nothing else inScope ask ls

findCse : Bool -> UOpNode -> ScopeStack -> Maybe UOpId
findCse heap nd = inScope (\l =>
  lookupOptMap (cseKeyOf nd.instr nd.src) (if heap then l.heapCse else l.pureCse) >>=
  map (.nodeId) . find (\e => e.ty == nd.ty && e.src == nd.src && e.instr == nd.instr))

public export
lookupCse : ScopeStack -> UOpNode -> Maybe UOpId
lookupCse sc nd = findCse (isHeapReadOp nd.op) nd sc

public export
lookupCon : ScopeStack -> UOpId -> Maybe ConInfo
lookupCon sc u = inScope (lookupOptMap u . (.cons)) sc

public export
barrierEvictsHeapCse : (sc : ScopeStack) -> (nd : UOpNode) -> isHeapReadOp nd.op = True ->
                       lookupCse (barrierHeapReads sc) nd = Nothing
barrierEvictsHeapCse sc nd ho = rewrite ho in emptyReads sc
  where
    emptyReads : (s : ScopeStack) -> findCse True nd (barrierHeapReads s) = Nothing
    emptyReads [] = Refl
    emptyReads (MkScopeLayer _ True _ _ _ :: _) = Refl
    emptyReads (MkScopeLayer _ False _ _ _ :: rest) = emptyReads rest

public export
utf8ScalarBytes : Char -> Nat
utf8ScalarBytes c =
  let cp = ord c
  in if cp <= 0x7F then 1
     else if cp <= 0x7FF then 2
     else if cp <= 0xFFFF then 3
     else 4

public export
utf8ByteLength : List Char -> Nat
utf8ByteLength = foldl (\acc, c => acc + utf8ScalarBytes c) 0

ordToI32 : Ordering -> ConstVal
ordToI32 LT = canonicalBits W32 Signed (-1)
ordToI32 EQ = canonicalBits W32 Signed 0
ordToI32 GT = canonicalBits W32 Signed 1

public export
foldBuiltinExtCallWithTy : BuiltinSym -> Ty -> List ConstVal -> Maybe ConstVal
foldBuiltinExtCallWithTy bs ty args =
  if ty /= (builtinExtSym bs).ret then Nothing else case (bs, args) of
    (SymNatFromBig, [CBig n]) => Just (CBig (if n < 0 then 0 else n))
    (SymBigAdd, [CBig a, CBig b]) => Just (CBig (a + b))
    (SymBigSub, [CBig a, CBig b]) => Just (CBig (a - b))
    (SymBigMul, [CBig a, CBig b]) => Just (CBig (a * b))
    (SymBigNeg, [CBig a]) => Just (CBig (negate a))
    (SymBigPred, [CBig a]) => Just (CBig (if a > 0 then a - 1 else 0))
    (SymBigCmp, [CBig a, CBig b]) => Just (ordToI32 (compare a b))
    (SymBigFromIntS, [CBits W64 Signed a]) => Just (CBig (toSigned W64 a))
    (SymBigFromIntU, [CBits W64 Unsigned a]) => Just (CBig (maskBits W64 a))
    (SymBigToInt, [CBig a]) => Just (canonicalBits W64 Signed a)
    (SymStrLength, [CStr s]) => Just (canonicalBits W64 Signed (cast (length s)))
    (SymStrBytesLength, [CStr s]) => Just (canonicalBits W64 Signed (cast (utf8ByteLength (unpack s))))
    (SymStrScalarBytes, [CChar c]) => Just (canonicalBits W64 Signed (cast (utf8ScalarBytes c)))
    (SymStrCmp, [CStr a, CStr b]) => Just (ordToI32 (compare a b))
    _ => Nothing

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

public export
packedField : Bits64 -> Nat -> Maybe Nat
packedField 0 i = Just i
packedField mask Z = if (mask .&. 1) == 0 then Just Z else Nothing
packedField mask (S i) =
  let r = packedField (shiftR mask 1) i
  in if (mask .&. 1) == 0 then map S r else r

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

ordCmpSign : AluOp -> Maybe Signedness
ordCmpSign AluSLt = Just Signed
ordCmpSign AluSLe = Just Signed
ordCmpSign AluULt = Just Unsigned
ordCmpSign AluULe = Just Unsigned
ordCmpSign _ = Nothing

constBits : Width -> Signedness -> Maybe ConstVal -> Maybe Integer
constBits w s (Just (CBits cw cs raw)) =
  if cw == w && cs == s then Just (maskBits w raw) else Nothing
constBits _ _ _ = Nothing

integerRoundTrip : CastOp -> Ty -> UOpNode -> Maybe UOpId
integerRoundTrip CastTrunc (TInt wDst _) inner = case (inner.ty, inner.instr, inner.src) of
  (TInt wMid _, InstCast CastSExt, [x]) => if widthBits wDst < widthBits wMid then Just x else Nothing
  (TInt wMid _, InstCast CastZExt, [x]) => if widthBits wDst < widthBits wMid then Just x else Nothing
  _ => Nothing
integerRoundTrip CastBitcast _ inner = case (inner.instr, inner.src) of
  (InstCast CastBitcast, [x]) => Just x
  _ => Nothing
integerRoundTrip CastNumNarrow (TInt _ _) inner = case (inner.ty, inner.instr, inner.src) of
  (TBig, InstCast CastNumWiden, [x]) => Just x
  _ => Nothing
integerRoundTrip _ _ _ = Nothing

public export
trySimplifyPureWith : (UOpId -> Maybe Ty) -> (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> UOpNode -> SimplifyOutcome
trySimplifyPureWith getTy getNd resolve nd = case (nd.instr, nd.src) of
  (InstAlu aop, [s0]) => case getNd (resolve s0) of
    Nothing => SimpNone
    Just inner => case inner.instr of
      InstConst c0 => maybe SimpNone SimpConst (foldAlu aop nd.ty [c0])
      _ => tryUnaryAlu aop inner
  (InstAlu aop, [x, y]) =>
    let cx = getC x
        cy = getC y
    in case (cx, cy) of
      (Just vx, Just vy) => case maybe SimpNone SimpConst (foldAlu aop nd.ty [vx, vy]) of
        SimpNone => tryBinAlu aop x y cx cy
        hit => hit
      _ => tryBinAlu aop x y cx cy
  (InstAlu aop, [a, b, c]) => case (getC a, getC b, getC c) of
    (Just va, Just vb, Just vc) => maybe SimpNone SimpConst (foldAlu aop nd.ty [va, vb, vc])
    _ => SimpNone
  (InstCast cop, [s0]) =>
    if getTy s0 == Just nd.ty && elem cop [CastBitcast, CastSExt, CastZExt, CastTrunc] then SimpAlias s0
    else case getNd (resolve s0) of
      Nothing => SimpNone
      Just inner => case tryRoundTrip cop inner of
        SimpNone => case inner.instr of
          InstConst cv => maybe SimpNone SimpConst (foldCast cop nd.ty cv)
          _ => SimpNone
        hit => hit
  (InstWhere, [c, t, f]) => case getNd (resolve c) of
    Just cn => case cn.instr of
      InstConst (CBool True) => SimpAlias t
      InstConst (CBool False) => SimpAlias f
      _ => simplifyWhere (Just cn) c t f
    Nothing => simplifyWhere Nothing c t f
  _ => SimpNone
  where
    getC : UOpId -> Maybe ConstVal
    getC u = case getNd (resolve u) of
      Just cn => case cn.instr of
        InstConst cv => Just cv
        _ => Nothing
      Nothing => Nothing

    isScrut : UOpId -> Bool
    isScrut u = maybe False isScrutTyBool (getTy u)

    hasIntSign : Signedness -> UOpId -> Bool
    hasIntSign s u = case getTy u of
      Just (TInt _ su) => su == s
      _ => False

    tryRoundTrip : CastOp -> UOpNode -> SimplifyOutcome
    tryRoundTrip cop inner = maybe SimpNone (\xRaw =>
      let x = resolve xRaw
      in case getTy x of
        Nothing => SimpNone
        Just ty => case castFinBoundRequired CastBitcast ty inner.ty of
          Just _ => SimpNone
          Nothing => if ty == nd.ty then SimpAlias x else case (cop, ty, nd.ty) of
            (CastNumNarrow, TInt w1 Unsigned, TInt w2 _) =>
              if widthBits w1 < widthBits w2 then SimpRewriteNode (InstCast CastZExt) [x]
              else if w1 == w2 then SimpRewriteNode (InstCast CastBitcast) [x]
              else SimpNone
            _ => SimpNone) (integerRoundTrip cop nd.ty inner)

    simplifyWhere : Maybe UOpNode -> UOpId -> UOpId -> UOpId -> SimplifyOutcome
    simplifyWhere mc c t f = if t == f then SimpAlias t else case (nd.ty, getC t, getC f) of
      (TBool, Just (CBool True), Just (CBool False)) => SimpAlias c
      (TBool, Just (CBool False), Just (CBool True)) => SimpRewriteNode (InstAlu AluNot) [c]
      _ => case mc of
        Nothing => SimpNone
        Just cn => case (nd.ty, cn.instr, cn.src) of
          (TInt _ s, InstAlu cmp, [xR, yR]) =>
            let x = resolve xR
                y = resolve yR
            in if ordCmpSign cmp == Just s then
                 if x == t && y == f then SimpRewriteNode (InstAlu AluMin) [x, y]
                 else if x == f && y == t then SimpRewriteNode (InstAlu AluMax) [x, y]
                 else SimpNone
               else SimpNone
          (_, InstAlu AluNot, [inner]) => SimpRewriteNode InstWhere [resolve inner, f, t]
          _ => SimpNone

    tryIntBin : Width -> Signedness -> AluOp -> UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> SimplifyOutcome
    tryIntBin w s aop x y cx cy =
      let bx = constBits w s cx
          by = constBits w s cy
          zero = SimpConst (CBits w s 0)
          ones = Just (widthMod w - 1)
      in case aop of
        AluAdd => if by == Just 0 then SimpAlias x else if bx == Just 0 then SimpAlias y else SimpNone
        AluSub => if by == Just 0 then SimpAlias x else if x == y then zero else SimpNone
        AluMul => if by == Just 1 then SimpAlias x else if bx == Just 1 then SimpAlias y else if by == Just 0 || bx == Just 0 then zero else SimpNone
        AluEuclidDiv => if s == Signed && by == Just 1 then SimpAlias x else SimpNone
        AluUDiv => if s == Unsigned && by == Just 1 then SimpAlias x else SimpNone
        AluEuclidMod => if s == Signed && by == Just 1 then zero else SimpNone
        AluURem => if s == Unsigned && by == Just 1 then zero else SimpNone
        AluAnd => if x == y || by == ones then SimpAlias x else if bx == ones then SimpAlias y else if by == Just 0 || bx == Just 0 then zero else SimpNone
        AluOr => if x == y || by == Just 0 || bx == ones then SimpAlias x else if bx == Just 0 || by == ones then SimpAlias y else SimpNone
        AluXor => if x == y then zero else if by == Just 0 then SimpAlias x else if bx == Just 0 then SimpAlias y else SimpNone
        AluShlS => if s == Signed && by == Just 0 then SimpAlias x else SimpNone
        AluShlU => if s == Unsigned && by == Just 0 then SimpAlias x else SimpNone
        AluShrS => if s == Signed && by == Just 0 then SimpAlias x else SimpNone
        AluShrU => if s == Unsigned && by == Just 0 then SimpAlias x else SimpNone
        AluMin => if x == y then SimpAlias x else SimpNone
        AluMax => if x == y then SimpAlias x else SimpNone
        _ => SimpNone

    tryUnaryAlu : AluOp -> UOpNode -> SimplifyOutcome
    tryUnaryAlu aop inner = case (aop, nd.ty, inner.instr, inner.src) of
      (AluNot, TBool, InstAlu AluNot, [x]) => SimpAlias (resolve x)
      (AluNeg, TInt _ _, InstAlu AluNeg, [x]) => if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
      (AluBitNot, TInt _ _, InstAlu AluBitNot, [x]) => if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
      (AluNot, TBool, InstAlu AluEq, [a, b]) =>
        let ra = resolve a
            rb = resolve b
        in if isScrut ra && getTy ra == getTy rb then SimpRewriteNode (InstAlu AluNe) [ra, rb] else SimpNone
      (AluNot, TBool, InstAlu AluNe, [a, b]) =>
        let ra = resolve a
            rb = resolve b
        in if isScrut ra && getTy ra == getTy rb then SimpRewriteNode (InstAlu AluEq) [ra, rb] else SimpNone
      (AluNot, TBool, InstAlu AluSLt, [a, b]) =>
        let ra = resolve a
            rb = resolve b
        in if hasIntSign Signed ra && getTy ra == getTy rb then SimpRewriteNode (InstAlu AluSLe) [rb, ra] else SimpNone
      (AluNot, TBool, InstAlu AluSLe, [a, b]) =>
        let ra = resolve a
            rb = resolve b
        in if hasIntSign Signed ra && getTy ra == getTy rb then SimpRewriteNode (InstAlu AluSLt) [rb, ra] else SimpNone
      (AluNot, TBool, InstAlu AluULt, [a, b]) =>
        let ra = resolve a
            rb = resolve b
        in if hasIntSign Unsigned ra && getTy ra == getTy rb then SimpRewriteNode (InstAlu AluULe) [rb, ra] else SimpNone
      (AluNot, TBool, InstAlu AluULe, [a, b]) =>
        let ra = resolve a
            rb = resolve b
        in if hasIntSign Unsigned ra && getTy ra == getTy rb then SimpRewriteNode (InstAlu AluULt) [rb, ra] else SimpNone
      _ => SimpNone

    tryBinAlu : AluOp -> UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> SimplifyOutcome
    tryBinAlu aop x y cx cy = case nd.ty of
      TInt w s => tryIntBin w s aop x y cx cy
      TBool => if x /= y then SimpNone else case aop of
        AluEq => if isScrut x then SimpConst (CBool True) else SimpNone
        AluNe => if isScrut x then SimpConst (CBool False) else SimpNone
        AluSLe => if hasIntSign Signed x then SimpConst (CBool True) else SimpNone
        AluSLt => if hasIntSign Signed x then SimpConst (CBool False) else SimpNone
        AluULe => if hasIntSign Unsigned x then SimpConst (CBool True) else SimpNone
        AluULt => if hasIntSign Unsigned x then SimpConst (CBool False) else SimpNone
        _ => SimpNone
      _ => SimpNone

public export
0 finNarrowRoundTripRejected :
  (u0, u1 : UOpId) -> (inner, outer : UOpNode) ->
  (getTy : UOpId -> Maybe Ty) ->
  (0 oInstr : outer.instr = InstCast CastBitcast) ->
  (0 oSrc : outer.src = [u1]) ->
  (0 oTy : outer.ty = TInt W8 Unsigned) ->
  (0 iInstr : inner.instr = InstCast CastBitcast) ->
  (0 iSrc : inner.src = [u0]) ->
  (0 iTy : inner.ty = TFin 3) ->
  (0 tyU1 : getTy u1 = Just (TFin 3)) ->
  (0 tyU0 : getTy u0 = Just (TInt W8 Unsigned)) ->
  trySimplifyPureWith getTy (const (Just inner)) id outer = SimpNone
finNarrowRoundTripRejected _ _ _ _ _ oInstr oSrc oTy iInstr iSrc iTy tyU1 tyU0 =
  rewrite oInstr in rewrite oSrc in rewrite oTy in
  rewrite iInstr in rewrite iSrc in rewrite iTy in
  rewrite tyU1 in rewrite tyU0 in Refl

public export
0 finTotalRoundTripPreserved :
  (u0, u1 : UOpId) -> (inner, outer : UOpNode) ->
  (getTy : UOpId -> Maybe Ty) ->
  (0 oInstr : outer.instr = InstCast CastBitcast) ->
  (0 oSrc : outer.src = [u1]) ->
  (0 oTy : outer.ty = TFin 3) ->
  (0 iInstr : inner.instr = InstCast CastBitcast) ->
  (0 iSrc : inner.src = [u0]) ->
  (0 iTy : inner.ty = TInt W8 Unsigned) ->
  (0 tyU1 : getTy u1 = Just (TInt W8 Unsigned)) ->
  (0 tyU0 : getTy u0 = Just (TFin 3)) ->
  trySimplifyPureWith getTy (const (Just inner)) id outer = SimpAlias u0
finTotalRoundTripPreserved _ _ _ _ _ oInstr oSrc oTy iInstr iSrc iTy tyU1 tyU0 =
  rewrite oInstr in rewrite oSrc in rewrite oTy in
  rewrite iInstr in rewrite iSrc in rewrite iTy in
  rewrite tyU1 in rewrite tyU0 in Refl

failing "Mismatch between"
  0 negFinNarrowRoundTripErased :
    (u0, u1 : UOpId) -> (inner, outer : UOpNode) ->
    (getTy : UOpId -> Maybe Ty) ->
    (0 oInstr : outer.instr = InstCast CastBitcast) ->
    (0 oSrc : outer.src = [u1]) ->
    (0 oTy : outer.ty = TInt W8 Unsigned) ->
    (0 iInstr : inner.instr = InstCast CastBitcast) ->
    (0 iSrc : inner.src = [u0]) ->
    (0 iTy : inner.ty = TFin 3) ->
    (0 tyU1 : getTy u1 = Just (TFin 3)) ->
    (0 tyU0 : getTy u0 = Just (TInt W8 Unsigned)) ->
    trySimplifyPureWith getTy (const (Just inner)) id outer = SimpAlias u0
  negFinNarrowRoundTripErased _ _ _ _ _ oInstr oSrc oTy iInstr iSrc iTy tyU1 tyU0 =
    rewrite oInstr in rewrite oSrc in rewrite oTy in
    rewrite iInstr in rewrite iSrc in rewrite iTy in
    rewrite tyU1 in rewrite tyU0 in Refl
