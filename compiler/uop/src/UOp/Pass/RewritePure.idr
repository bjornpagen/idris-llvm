-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure algebraic simplification, exact constant folding (ALU, Cast, and typed
||| `BuiltinSym` ops with zero string comparisons), scoped CSE / constructor
||| tracking, and machine-checked memory-barrier heap-read eviction proofs.
module UOp.Pass.RewritePure

import Data.Bits
import Data.List
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

-- Heap-read & isolated-region predicates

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

-- Scoped CSE & constructor tracking with memory-barrier eviction proofs

public export
record CseEntry where
  constructor MkCseEntry
  op  : Op
  ty  : Ty
  src : List UOpId
  arg : ArgPayload
  id  : UOpId

public export
record ConInfo where
  constructor MkConInfo
  cellId   : UOpId
  sumId    : Nat
  ctorId   : Nat
  holeMask : Bits64
  fields   : List UOpId

public export
record ScopeLayer where
  constructor MkScopeLayer
  rgnId    : RegionId
  isolated : Bool
  cse      : List CseEntry
  cons     : List ConInfo

public export
ScopeStack : Type
ScopeStack = List ScopeLayer

public export
pushScopeLayer : RegionId -> Bool -> ScopeStack -> ScopeStack
pushScopeLayer rid iso sc = MkScopeLayer rid iso [] [] :: sc

public export
insertCseTop : CseEntry -> ScopeStack -> ScopeStack
insertCseTop _ [] = []
insertCseTop e (l :: ls) = ({ cse := e :: l.cse } l) :: ls

public export
insertConTop : ConInfo -> ScopeStack -> ScopeStack
insertConTop _ [] = []
insertConTop ci (l :: ls) = ({ cons := ci :: l.cons } l) :: ls

public export
evictCseList : List CseEntry -> List CseEntry
evictCseList [] = []
evictCseList (e :: es) =
  if isHeapReadOp e.op then evictCseList es else e :: evictCseList es

||| Evict every heap-reading CSE entry (`FIELD`, `TAG`, `ARRAY_INDEX`) and clear
||| all active `ConInfo` records across every enclosing scope layer on a memory barrier.
public export
barrierHeapReads : ScopeStack -> ScopeStack
barrierHeapReads [] = []
barrierHeapReads (l :: ls) =
  MkScopeLayer l.rgnId l.isolated (evictCseList l.cse) [] :: barrierHeapReads ls

public export
lookupCseList : List CseEntry -> Op -> Ty -> List UOpId -> ArgPayload -> Maybe UOpId
lookupCseList [] _ _ _ _ = Nothing
lookupCseList (e :: es) o t ss a =
  if e.op == o
    then if e.ty == t && e.src == ss && e.arg == a
           then Just e.id
           else lookupCseList es o t ss a
    else lookupCseList es o t ss a

public export
lookupCse : ScopeStack -> Op -> Ty -> List UOpId -> ArgPayload -> Maybe UOpId
lookupCse [] _ _ _ _ = Nothing
lookupCse (l :: ls) o t ss a =
  case lookupCseList l.cse o t ss a of
    Just hit => Just hit
    Nothing  => if l.isolated then Nothing else lookupCse ls o t ss a

public export
lookupConList : List ConInfo -> UOpId -> Maybe ConInfo
lookupConList [] _ = Nothing
lookupConList (c :: cs) u = if c.cellId == u then Just c else lookupConList cs u

public export
lookupCon : ScopeStack -> UOpId -> Maybe ConInfo
lookupCon [] _ = Nothing
lookupCon (l :: ls) u =
  case lookupConList l.cons u of
    Just ci => Just ci
    Nothing => if l.isolated then Nothing else lookupCon ls u

-- Machine-checked memory-barrier eviction theorems

notHeapReadNot : (eop : Op) -> isHeapReadOp eop = False ->
                 ((eop == OpField) = False, (eop == OpTag) = False, (eop == OpArrayIndex) = False)
notHeapReadNot OpField       h = absurd h
notHeapReadNot OpTag         h = absurd h
notHeapReadNot OpArrayIndex  h = absurd h
notHeapReadNot OpConst       _ = (Refl, Refl, Refl)
notHeapReadNot OpParam       _ = (Refl, Refl, Refl)
notHeapReadNot OpAlu         _ = (Refl, Refl, Refl)
notHeapReadNot OpCast        _ = (Refl, Refl, Refl)
notHeapReadNot OpWhere       _ = (Refl, Refl, Refl)
notHeapReadNot OpJoin        _ = (Refl, Refl, Refl)
notHeapReadNot OpLoop        _ = (Refl, Refl, Refl)
notHeapReadNot OpJump        _ = (Refl, Refl, Refl)
notHeapReadNot OpSwitch      _ = (Refl, Refl, Refl)
notHeapReadNot OpReturn      _ = (Refl, Refl, Refl)
notHeapReadNot OpCall        _ = (Refl, Refl, Refl)
notHeapReadNot OpTailCall    _ = (Refl, Refl, Refl)
notHeapReadNot OpGuard       _ = (Refl, Refl, Refl)
notHeapReadNot OpCrash       _ = (Refl, Refl, Refl)
notHeapReadNot OpUnreachable _ = (Refl, Refl, Refl)
notHeapReadNot OpWait        _ = (Refl, Refl, Refl)
notHeapReadNot OpCon         _ = (Refl, Refl, Refl)
notHeapReadNot OpLambda      _ = (Refl, Refl, Refl)
notHeapReadNot OpApply       _ = (Refl, Refl, Refl)
notHeapReadNot OpMemoDelay   _ = (Refl, Refl, Refl)
notHeapReadNot OpMemoForce   _ = (Refl, Refl, Refl)
notHeapReadNot OpArrayBuild  _ = (Refl, Refl, Refl)
notHeapReadNot OpArrayView   _ = (Refl, Refl, Refl)
notHeapReadNot OpRange       _ = (Refl, Refl, Refl)
notHeapReadNot OpReduce      _ = (Refl, Refl, Refl)
notHeapReadNot OpBarrier     _ = (Refl, Refl, Refl)
notHeapReadNot OpAlloc       _ = (Refl, Refl, Refl)
notHeapReadNot OpLoad        _ = (Refl, Refl, Refl)
notHeapReadNot OpStore       _ = (Refl, Refl, Refl)
notHeapReadNot OpExchange    _ = (Refl, Refl, Refl)
notHeapReadNot OpSwap        _ = (Refl, Refl, Refl)
notHeapReadNot OpArrayUpdate _ = (Refl, Refl, Refl)
notHeapReadNot OpStrConcat   _ = (Refl, Refl, Refl)
notHeapReadNot OpStrWrite    _ = (Refl, Refl, Refl)
notHeapReadNot OpDup         _ = (Refl, Refl, Refl)
notHeapReadNot OpDrop        _ = (Refl, Refl, Refl)
notHeapReadNot OpIsUnique    _ = (Refl, Refl, Refl)
notHeapReadNot OpReset       _ = (Refl, Refl, Refl)
notHeapReadNot OpReuse       _ = (Refl, Refl, Refl)
notHeapReadNot OpHole        _ = (Refl, Refl, Refl)
notHeapReadNot OpFrameOp     _ = (Refl, Refl, Refl)
notHeapReadNot OpExtCall     _ = (Refl, Refl, Refl)

opEqFalseWhenHeapMismatch : (eop, o : Op) -> isHeapReadOp eop = False -> isHeapReadOp o = True ->
                            (eop == o) = False
opEqFalseWhenHeapMismatch eop OpField       h _  = fst (notHeapReadNot eop h)
opEqFalseWhenHeapMismatch eop OpTag         h _  = fst (snd (notHeapReadNot eop h))
opEqFalseWhenHeapMismatch eop OpArrayIndex  h _  = snd (snd (notHeapReadNot eop h))
opEqFalseWhenHeapMismatch _   OpConst       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpParam       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpAlu         _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpCast        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpWhere       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpJoin        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpLoop        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpJump        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpSwitch      _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpReturn      _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpCall        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpTailCall    _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpGuard       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpCrash       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpUnreachable _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpWait        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpCon         _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpLambda      _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpApply       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpMemoDelay   _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpMemoForce   _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpArrayBuild  _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpArrayView   _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpRange       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpReduce      _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpBarrier     _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpAlloc       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpLoad        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpStore       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpExchange    _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpSwap        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpArrayUpdate _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpStrConcat   _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpStrWrite    _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpDup         _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpDrop        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpIsUnique    _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpReset       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpReuse       _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpHole        _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpFrameOp     _ ho = absurd ho
opEqFalseWhenHeapMismatch _   OpExtCall     _ ho = absurd ho

||| Universal theorem: after a memory barrier, NO heap-reading CSE entry
||| (`OpField`, `OpTag`, `OpArrayIndex`) can EVER be returned from any scope layer.
public export
barrierEvictsHeapCse : (sc : ScopeStack) -> (o : Op) -> isHeapReadOp o = True ->
                       (t : Ty) -> (ss : List UOpId) -> (a : ArgPayload) ->
                       lookupCse (barrierHeapReads sc) o t ss a = Nothing
barrierEvictsHeapCse [] _ _ _ _ _ = Refl
barrierEvictsHeapCse (MkScopeLayer rid iso cse _ :: ls) o ho t ss a =
  rewrite evictListLemma cse o ho t ss a in
  case iso of
    True  => Refl
    False => barrierEvictsHeapCse ls o ho t ss a
  where
    evictListLemma : (es : List CseEntry) -> (op' : Op) -> isHeapReadOp op' = True ->
                     (ty' : Ty) -> (srcs : List UOpId) -> (arg' : ArgPayload) ->
                     lookupCseList (evictCseList es) op' ty' srcs arg' = Nothing
    evictListLemma [] _ _ _ _ _ = Refl
    evictListLemma (MkCseEntry eop ety esrc earg eid :: es) op' h' ty' srcs arg' with (isHeapReadOp eop) proof eqH
      _ | True  = evictListLemma es op' h' ty' srcs arg'
      _ | False =
        rewrite opEqFalseWhenHeapMismatch eop op' eqH h' in
        evictListLemma es op' h' ty' srcs arg'

||| Universal theorem: after a memory barrier, NO stale `ConInfo` cell record
||| remains visible in any scope layer.
public export
barrierClearsAllCons : (sc : ScopeStack) -> (u : UOpId) -> lookupCon (barrierHeapReads sc) u = Nothing
barrierClearsAllCons [] _ = Refl
barrierClearsAllCons (MkScopeLayer _ True  _ _ :: _)  _ = Refl
barrierClearsAllCons (MkScopeLayer _ False _ _ :: ls) u = barrierClearsAllCons ls u

-- Exact constant folding for ALU, Cast, and typed BuiltinSym calls

public export
evalAluConst : AluOp -> Ty -> List ConstVal -> Maybe ConstVal
evalAluConst AluFNeg TF64 [CF64 bits] = Just (CF64 (xor bits doubleSignBit))
evalAluConst AluMinusLeadsF TBool [CF64 bits] = Just (CBool (minusLeadsF64Bits bits))
evalAluConst AluNot TBool [CBool b] = Just (CBool (not b))
evalAluConst AluNeg (TInt w s) [CBits w1 _ a] =
  if w == w1 then Just (CBits w s (bitNeg w a)) else Nothing
evalAluConst AluBitNot (TInt w s) [CBits w1 _ a] =
  if w == w1 then Just (CBits w s (bitNot w a)) else Nothing
evalAluConst AluToCharS TChar [CBits w _ a] =
  Just (CChar (chr (cast (intToCharCode w Signed a))))
evalAluConst AluToCharU TChar [CBits w _ a] =
  Just (CChar (chr (cast (intToCharCode w Unsigned a))))
evalAluConst AluMinusLeadsS TBool [CBits w s a] =
  Just (CBool (minusLeadsInt w s a))
evalAluConst AluEq TBool [CBool a, CBool b] = Just (CBool (a == b))
evalAluConst AluNe TBool [CBool a, CBool b] = Just (CBool (a /= b))
evalAluConst AluEq TBool [CChar a, CChar b] = Just (CBool (a == b))
evalAluConst AluNe TBool [CChar a, CChar b] = Just (CBool (a /= b))
evalAluConst aop _ [CBits w s a, CBits w2 _ b] =
  if w /= w2 then Nothing
  else case aop of
    AluAdd       => Just (CBits w s (bitAdd w a b))
    AluSub       => Just (CBits w s (bitSub w a b))
    AluMul       => Just (CBits w s (bitMul w a b))
    AluAnd       => Just (CBits w s (bitAnd w a b))
    AluOr        => Just (CBits w s (bitOr w a b))
    AluXor       => Just (CBits w s (bitXor w a b))
    AluShlS      => Just (CBits w Signed (bitShl w Signed a b))
    AluShlU      => Just (CBits w Unsigned (bitShl w Unsigned a b))
    AluShrS      => Just (CBits w Signed (bitShr w Signed a b))
    AluShrU      => Just (CBits w Unsigned (bitShr w Unsigned a b))
    AluUDiv      => if maskBits w b == 0 then Nothing else Just (CBits w Unsigned (bitUDiv w a b))
    AluURem      => if maskBits w b == 0 then Nothing else Just (CBits w Unsigned (bitURem w a b))
    AluEuclidDiv => if maskBits w b == 0 then Nothing else Just (CBits w Signed (bitEuclidDiv w a b))
    AluEuclidMod => if maskBits w b == 0 then Nothing else Just (CBits w Signed (bitEuclidMod w a b))
    AluEq        => Just (CBool (bitEq w a b))
    AluNe        => Just (CBool (not (bitEq w a b)))
    AluSLt       => Just (CBool (bitSLt w a b))
    AluSLe       => Just (CBool (bitSLe w a b))
    AluULt       => Just (CBool (bitULt w a b))
    AluULe       => Just (CBool (bitULe w a b))
    AluMin       => Just (CBits w s (bitMin w s a b))
    AluMax       => Just (CBits w s (bitMax w s a b))
    _            => Nothing
evalAluConst _ _ _ = Nothing

public export
evalCastConst : CastOp -> Ty -> ConstVal -> Maybe ConstVal
evalCastConst CastZExt (TInt w2 s2) (CBits w1 _ a) = Just (CBits w2 s2 (castZExtBits w1 w2 a))
evalCastConst CastSExt (TInt w2 s2) (CBits w1 _ a) = Just (CBits w2 s2 (castSExtBits w1 w2 a))
evalCastConst CastTrunc (TInt w2 s2) (CBits w1 _ a) = Just (CBits w2 s2 (castTruncBits w1 w2 a))
evalCastConst CastBitcast (TInt w2 s2) (CBits w1 _ a) =
  if w1 == w2 then Just (CBits w2 s2 (maskBits w2 a)) else Nothing
evalCastConst CastBitcast TF64 (CBits W64 _ a) = Just (CF64 (cast (maskBits W64 a)))
evalCastConst CastBitcast (TInt W64 s2) (CF64 bits) = Just (CBits W64 s2 (maskBits W64 (cast bits)))
evalCastConst CastBitcast TChar (CBits W32 _ a) =
  let u = maskBits W32 a
  in if isUnicodeScalar64 u then Just (CChar (chr (cast u))) else Nothing
evalCastConst CastBitcast (TInt W32 Unsigned) (CChar c) = Just (CBits W32 Unsigned (maskBits W32 (cast (ord c))))
evalCastConst CastNumWiden TBig (CBits w s a) = Just (CBig (interpBits w s a))
evalCastConst CastNumNarrow (TInt w s) (CBig n) = Just (CBits w s (maskBits w n))
evalCastConst _ _ _ = Nothing

||| Pure typed constant folding over the closed `BuiltinSym` ADT (ZERO strings!).
public export
foldBuiltinExtCall : BuiltinSym -> List ConstVal -> Maybe ConstVal
foldBuiltinExtCall SymNatFromBig [CBig n] = Just (CBig (if n < 0 then 0 else n))
foldBuiltinExtCall SymBigAdd [CBig a, CBig b] = Just (CBig (a + b))
foldBuiltinExtCall SymBigSub [CBig a, CBig b] = Just (CBig (a - b))
foldBuiltinExtCall SymBigMul [CBig a, CBig b] = Just (CBig (a * b))
foldBuiltinExtCall SymBigNeg [CBig a] = Just (CBig (negate a))
foldBuiltinExtCall SymBigPred [CBig a] = Just (CBig (if a > 0 then a - 1 else 0))
foldBuiltinExtCall SymBigCmp [CBig a, CBig b] =
  let r : Integer = if a < b then -1 else if a > b then 1 else 0
  in Just (CBits W32 Signed (maskBits W32 r))
foldBuiltinExtCall SymBigFromIntS [CBits W64 Signed a] = Just (CBig (toSigned W64 a))
foldBuiltinExtCall SymBigFromIntU [CBits W64 Unsigned a] = Just (CBig (maskBits W64 a))
foldBuiltinExtCall SymBigToInt [CBig a] = Just (CBits W64 Signed (maskBits W64 a))
foldBuiltinExtCall SymStrLength [CStr s] = Just (CBits W64 Signed (maskBits W64 (cast (length s))))
foldBuiltinExtCall SymStrBytesLength [CStr s] = Just (CBits W64 Signed (maskBits W64 (cast (length s))))
foldBuiltinExtCall SymStrScalarBytes [CChar c] =
  let cp = ord c
      nb : Integer = if cp <= 0x7F then 1 else if cp <= 0x7FF then 2 else if cp <= 0xFFFF then 3 else 4
  in Just (CBits W64 Signed nb)
foldBuiltinExtCall SymStrCmp [CStr a, CStr b] =
  let r : Integer = if a < b then -1 else if a > b then 1 else 0
  in Just (CBits W32 Signed (maskBits W32 r))
foldBuiltinExtCall _ _ = Nothing

-- Pure algebraic simplification (closed outcome ADT replaces in-place mutation + Maybe)

public export
data SimplifyOutcome
  = SimpNone
  | SimpAlias UOpId
  | SimpConst Ty ConstVal
  | SimpRewriteNode Op (List UOpId) ArgPayload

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

||| Pure algebraic simplification over a single already-operand-resolved node.
public export
trySimplifyPure : FnGraph -> (UOpId -> UOpId) -> ScopeStack -> UOpNode -> SimplifyOutcome
trySimplifyPure fg resolve sc nd =
  let getC : UOpId -> Maybe ConstVal
      getC u = case lookupNode (resolve u) fg.nodes of
                 Just cn => case (cn.op, cn.arg) of (OpConst, ArgConst cv) => Just cv; _ => Nothing
                 Nothing => Nothing
      isUnaryAlu : UOpId -> AluOp -> Maybe UOpId
      isUnaryAlu u target =
        case lookupNode u fg.nodes of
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
      let sameTy = case lookupNode s0 fg.nodes of Just sn => sn.ty == nd.ty; Nothing => False
      in if sameTy && (cop == CastBitcast || cop == CastSExt || cop == CastZExt || cop == CastTrunc)
           then SimpAlias s0
         else case (cop, lookupNode s0 fg.nodes) of
           (CastTrunc, Just inner) =>
             case (inner.op, inner.arg, inner.src) of
               (OpCast, ArgCast inCop, [xRaw]) =>
                 let x = resolve xRaw
                     xSameTy = case lookupNode x fg.nodes of Just xn => xn.ty == nd.ty; Nothing => False
                 in if (inCop == CastSExt || inCop == CastZExt) && xSameTy
                      then SimpAlias x
                      else foldCastConst getC cop s0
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
            (Just (CBool False), Just (CBool True))  => SimpRewriteNode OpAlu [c] (ArgAlu AluNot)
            _ =>
              let tryMinMax : SimplifyOutcome
                  tryMinMax =
                    case (nd.ty, lookupNode c fg.nodes) of
                      (TInt _ sgn, Just cnd) =>
                        case (cnd.op, cnd.arg, cnd.src) of
                          (OpAlu, ArgAlu cmp, [xRaw, yRaw]) =>
                            let sCmp = (cmp == AluSLt || cmp == AluSLe) && sgn == Signed
                                uCmp = (cmp == AluULt || cmp == AluULe) && sgn == Unsigned
                                x = resolve xRaw
                                y = resolve yRaw
                            in if sCmp || uCmp then
                                 if x == t && y == f then SimpRewriteNode OpAlu [x, y] (ArgAlu AluMin)
                                 else if x == f && y == t then SimpRewriteNode OpAlu [x, y] (ArgAlu AluMax)
                                 else SimpNone
                               else SimpNone
                          _ => SimpNone
                      _ => SimpNone
              in case tryMinMax of
                   SimpNone =>
                     case isUnaryAlu c AluNot of
                       Just cInner => SimpRewriteNode OpWhere [cInner, f, t] ArgNone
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
          case lookupNode cell fg.nodes of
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
      case lookupNode u fg.nodes of
        Just n =>
          case n.ty of
            TF64  => False
            TF32  => False
            TF16  => False
            TBF16 => False
            _     => True
        Nothing => False

    tryAluAlgebra : (UOpId -> Maybe ConstVal) -> (UOpId -> AluOp -> Maybe UOpId) ->
                    AluOp -> List UOpId -> SimplifyOutcome
    tryAluAlgebra _ isUnary aop [s0] =
      if aop == AluNot || aop == AluNeg || aop == AluBitNot then
        case isUnary s0 aop of
          Just inner => SimpAlias inner
          Nothing =>
            if aop == AluNot then
              case lookupNode s0 fg.nodes of
                Just inner =>
                  case (inner.op, inner.arg, inner.src) of
                    (OpAlu, ArgAlu AluEq, [a, b]) => SimpRewriteNode OpAlu [resolve a, resolve b] (ArgAlu AluNe)
                    (OpAlu, ArgAlu AluNe, [a, b]) => SimpRewriteNode OpAlu [resolve a, resolve b] (ArgAlu AluEq)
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
