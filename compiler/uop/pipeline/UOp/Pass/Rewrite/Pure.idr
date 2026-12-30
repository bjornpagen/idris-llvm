-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure algebraic simplification, exact constant folding, `SortedMap`-backed
||| scoped CSE, and machine-checked memory-barrier eviction proofs.
module UOp.Pass.Rewrite.Pure

import Data.Bits
import Data.List
import Data.Maybe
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
        ifST (floatingRecipe nd && scalar nd.ty nd.instr) (pure nd.src) (writeSTRef ok False >> pure []))
  case res of
    Left _ => pure False
    Right _ => readSTRef ok
  where
    scalar : Ty -> Instruction -> Bool
    scalar _ (InstConst _) = True
    scalar _ InstWhere = True
    scalar ty (InstAlu op) =
      (case ty of TInt _ _ => True; TBool => True; _ => False) &&
      not (aluRequiresNonZero op) &&
      not (elem op
        [ AluFAdd, AluFSub, AluFMul, AluFDiv, AluFNeg, AluFma
        , AluFloor, AluCeil, AluFEq, AluFNe, AluFLt, AluFLe
        , AluRecip, AluFPow, AluSqrt, AluSin, AluCos, AluTan
        , AluASin, AluACos, AluATan, AluExp, AluLog, AluExp2, AluLog2, AluRsqrt ])
    scalar _ _ = False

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
isBarrierSensitiveCseOp : Op -> Bool
isBarrierSensitiveCseOp op = isHeapReadOp op || op == OpCall

public export
insertCseLayer : UOpNode -> ScopeLayer -> ScopeLayer
insertCseLayer e l =
  let k = cseKeyOf e.instr e.src
      put = \m => insertOptMap k (e :: fromMaybe [] (lookupOptMap k m)) m
  in if isBarrierSensitiveCseOp e.op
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
lookupCse sc nd = findCse (isBarrierSensitiveCseOp nd.op) nd sc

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
roundTripOutcome : CastOp -> (srcTy, midTy, dstTy : Ty) -> UOpId -> SimplifyOutcome
roundTripOutcome cop srcTy midTy dstTy x = case castFinBoundRequired CastBitcast srcTy midTy of
  Just _ => SimpNone
  Nothing => if srcTy == dstTy then SimpAlias x else case (cop, srcTy, dstTy) of
    (CastNumNarrow, TInt w1 Unsigned, TInt w2 _) =>
      if widthBits w1 < widthBits w2 then SimpRewriteNode (InstCast CastZExt) [x]
      else if w1 == w2 then SimpRewriteNode (InstCast CastBitcast) [x]
      else SimpNone
    _ => SimpNone

public export
matchIntAddZeroOperand : Width -> Signedness -> (UOpId -> Maybe Ty) ->
                         UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> SimplifyOutcome
matchIntAddZeroOperand w s tyOf x y cx cy =
  let bx = constBits w s cx
      by = constBits w s cy
  in if by == Just 0 && tyOf x == Just (TInt w s) then SimpAlias x
     else if bx == Just 0 && tyOf y == Just (TInt w s) then SimpAlias y
     else SimpNone

-- Shared width-, signedness-, and scope-exact integer `x + 0` law consumed by
-- both CPU rewriting (HB2 05) and GPU proposals (HB2 08).
-- All edits go through HB2 04's single sealed `UOp.Arena.Edit.admitAddZeroBatch` /
-- `UOp.Pass.Body.editAddZeroBatch` producer (zero duplicate issuer).
public export
0 intAddZeroAluSteps :
  (w : Width) -> (s : Signedness) -> (raw : Integer) -> (0 z : maskBits w raw = 0) ->
  (x : BitsWord w) ->
  ( alu2 (ABTInt AluAdd) (VBits w s x) (VBits w s (bitsWord w raw)) =
      Exact (word w s (maskBits w (maskBits w (rawBits x) + 0)))
  , alu2 (ABTInt AluAdd) (VBits w s (bitsWord w raw)) (VBits w s x) =
      Exact (word w s (maskBits w (0 + maskBits w (rawBits x)))) )
intAddZeroAluSteps w s raw z x =
  let 0 zero : (maskBits w (rawBits (bitsWord w raw)) = 0)
      zero = trans (cong (maskBits w) (trans (rawBitsWord w raw) z)) (maskZero w)
      atWidth = Exact . word w s . maskBits w
  in ( cong (\n => atWidth (maskBits w (rawBits x) + n)) zero
     , cong (\n => atWidth (n + maskBits w (rawBits x))) zero )

public export
0 intAddZeroAluSound :
  (w : Width) -> (s : Signedness) -> (raw : Integer) -> (0 z : maskBits w raw = 0) ->
  (x : BitsWord w) ->
  (0 addR : maskBits w (maskBits w (rawBits x) + 0) = rawBits x) ->
  (0 addL : maskBits w (0 + maskBits w (rawBits x)) = rawBits x) ->
  (0 normX : maskBits w (rawBits x) = rawBits x) ->
  ( alu2 (ABTInt AluAdd) (VBits w s x) (VBits w s (bitsWord w raw)) = Exact (VBits w s x)
  , alu2 (ABTInt AluAdd) (VBits w s (bitsWord w raw)) (VBits w s x) = Exact (VBits w s x) )
intAddZeroAluSound w s raw z x addR addL normX =
  let (eqR, eqL) = intAddZeroAluSteps w s raw z x
  in ( trans eqR (cong (Exact . VBits w s) (trans (cong (bitsWord w) addR) (bitsWordRawEq w x normX)))
     , trans eqL (cong (Exact . VBits w s) (trans (cong (bitsWord w) addL) (bitsWordRawEq w x normX))) )

||| Single-pass CPU discovery of floating, width-, signedness-, and scope-exact
||| integer `x + 0` requests feeding HB2 04's single sealed `admitAddZeroBatch` /
||| `editAddZeroBatch` producer. Zero rescans; prefers `ZeroOnRight`.
export
discoverAddZeroRequests : {0 ph : Phase} -> {0 ds : Declarations} ->
                          (cb : CheckedBody ph ds) -> List AddZeroRequest
discoverAddZeroRequests cb = go (bodyNodes cb) []
  where
    isZeroInBody : RegionId -> Width -> Signedness -> UOpId -> Bool
    isZeroInBody addHome w s u = case bodyNode cb u of
      Just zNd => case (zNd.ty, zNd.instr) of
        (TInt zw zs, InstConst (CBits cw cs raw)) =>
          zw == w && zs == s && cw == w && cs == s && maskBits w raw == 0 &&
          isJust (bodyScopeVisible cb addHome zNd.home)
        _ => False
      Nothing => False

    isKeepInBody : RegionId -> UOpId -> Width -> Signedness -> UOpId -> Bool
    isKeepInBody addHome addId w s u =
      u /= addId && case bodyDef cb u of
        Just d  => defTy d == TInt w s && isJust (bodyScopeVisible cb addHome (defHome d))
        Nothing => False

    go : List UOpNode -> List AddZeroRequest -> List AddZeroRequest
    go [] acc = reverse acc
    go (nd :: ns) acc =
      if bodyHasPosition cb nd.nodeId
        then go ns acc
        else case (nd.instr, nd.ty, nd.src) of
          (InstAlu AluAdd, TInt w s, [x, y]) =>
            if isZeroInBody nd.home w s y && isKeepInBody nd.home nd.nodeId w s x
              then go ns (MkAddZeroRequest nd.nodeId x :: acc)
              else if isZeroInBody nd.home w s x && isKeepInBody nd.home nd.nodeId w s y
                then go ns (MkAddZeroRequest nd.nodeId y :: acc)
                else go ns acc
          _ => go ns acc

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
      in maybe SimpNone (\ty => roundTripOutcome cop ty inner.ty nd.ty x) (getTy x))
      (integerRoundTrip cop nd.ty inner)

    simplifyWhere : Maybe UOpNode -> UOpId -> UOpId -> UOpId -> SimplifyOutcome
    simplifyWhere mc c t f =
      if t == f && getTy t == Just nd.ty then SimpAlias t
      else case (nd.ty, getC t, getC f) of
        (TInt w s, Just (CBits _ _ a), Just (CBits _ _ b)) =>
          if maskBits w a == maskBits w b && getTy t == Just nd.ty then SimpAlias t else SimpNone
        (TBool, Just (CBool True), Just (CBool False)) =>
          if getTy c == Just TBool then SimpAlias c else SimpNone
        (TBool, Just (CBool False), Just (CBool True)) =>
          if getTy c == Just TBool then SimpRewriteNode (InstAlu AluNot) [c] else SimpNone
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
          aliasX = if getTy x == Just (TInt w s) then SimpAlias x else SimpNone
          aliasY = if getTy y == Just (TInt w s) then SimpAlias y else SimpNone
      in case aop of
        AluAdd => matchIntAddZeroOperand w s getTy x y cx cy
        AluSub => if by == Just 0 then aliasX else if x == y then zero else SimpNone
        AluMul => if by == Just 1 then aliasX else if bx == Just 1 then aliasY else if by == Just 0 || bx == Just 0 then zero else SimpNone
        AluEuclidDiv => if s == Signed && by == Just 1 then aliasX else SimpNone
        AluUDiv => if s == Unsigned && by == Just 1 then aliasX else SimpNone
        AluEuclidMod => if s == Signed && by == Just 1 then zero else SimpNone
        AluURem => if s == Unsigned && by == Just 1 then zero else SimpNone
        AluAnd => if x == y || by == ones then aliasX else if bx == ones then aliasY else if by == Just 0 || bx == Just 0 then zero else SimpNone
        AluOr => if x == y || by == Just 0 || bx == ones then aliasX else if bx == Just 0 || by == ones then aliasY else SimpNone
        AluXor => if x == y then zero else if by == Just 0 then aliasX else if bx == Just 0 then aliasY else SimpNone
        AluShlS => if s == Signed && by == Just 0 then aliasX else SimpNone
        AluShlU => if s == Unsigned && by == Just 0 then aliasX else SimpNone
        AluShrS => if s == Signed && by == Just 0 then aliasX else SimpNone
        AluShrU => if s == Unsigned && by == Just 0 then aliasX else SimpNone
        AluMin => if x == y then aliasX else SimpNone
        AluMax => if x == y then aliasX else SimpNone
        _ => SimpNone

    tryUnaryAlu : AluOp -> UOpNode -> SimplifyOutcome
    tryUnaryAlu aop inner = case (aop, nd.ty, inner.instr, inner.src) of
      (AluNot, TBool, InstAlu AluNot, [x]) =>
        let rx = resolve x
        in if getTy rx == Just TBool then SimpAlias rx else SimpNone
      (AluNeg, TInt _ _, InstAlu AluNeg, [x]) => if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
      (AluBitNot, TInt _ _, InstAlu AluBitNot, [x]) => if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
      (AluNot, TBool, InstAlu cmp, [a, b]) =>
        let ra = resolve a
            rb = resolve b
        in if getTy ra /= getTy rb then SimpNone else case cmp of
             AluEq  => if isScrut ra             then SimpRewriteNode (InstAlu AluNe)  [ra, rb] else SimpNone
             AluNe  => if isScrut ra             then SimpRewriteNode (InstAlu AluEq)  [ra, rb] else SimpNone
             AluSLt => if hasIntSign Signed ra   then SimpRewriteNode (InstAlu AluSLe) [rb, ra] else SimpNone
             AluSLe => if hasIntSign Signed ra   then SimpRewriteNode (InstAlu AluSLt) [rb, ra] else SimpNone
             AluULt => if hasIntSign Unsigned ra then SimpRewriteNode (InstAlu AluULe) [rb, ra] else SimpNone
             AluULe => if hasIntSign Unsigned ra then SimpRewriteNode (InstAlu AluULt) [rb, ra] else SimpNone
             _ => SimpNone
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

failing "Mismatch between"
  0 negFinNarrowRoundTripErased : (u0 : UOpId) ->
    roundTripOutcome CastBitcast (TInt W8 Unsigned) (TFin 3) (TInt W8 Unsigned) u0 = SimpAlias u0
  negFinNarrowRoundTripErased _ = Refl
