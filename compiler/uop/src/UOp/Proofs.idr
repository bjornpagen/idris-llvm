-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked soundness proofs for the 45-op Scoped-Region UOp kernel.
|||
||| Covers:
||| 1. Closed 45-op cardinality, completeness, uniqueness (`NoDup`), and codecs.
||| 2. Unforgeability of linear capabilities (`TReuseTok`, `THolePtr`, `TSum`, `TLArray`).
||| 3. Scoped hash-consing soundness (op purity, scoped table dominance/isolation,
|||    and read-only deterministic `evalPureTyped` + `where`/DCE semantic proofs).
||| 4. Perceus heap-conservation & linear capability proofs directly over `UOp.Eval`
|||    (`swapSlot`, `exchangeSlot`, `resetCell`, `reuseCell`, `fillHole`, `takeHole`).
||| 5. General niche layout round-trip proofs (arbitrary parameters) + sentinels.
||| 6. Binary `.uir` wire codec bijections across all 14 sub-enums & primitives.
||| 7. Totality, borrow, phase-boundary, and fuel-free `TypeEnv` fixpoint soundness.
module UOp.Proofs

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Props
import UOp.Rewrite
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- 1. Closed 45-Op Algebra, Completeness, NoDup & Codec Bijections

public export
data NoDup : List a -> Type where
  NDNil  : NoDup []
  NDCons : {0 x : a} -> {0 xs : List a} -> (Not (Elem x xs)) -> NoDup xs -> NoDup (x :: xs)

public export
opCountIs45 : length UOp.Op.allOps = 45
opCountIs45 = Refl

lteSelf : (n : Nat) -> LTE n n
lteSelf Z     = LTEZero
lteSelf (S k) = LTESucc (lteSelf k)

public export
opCountWithinCap : LTE (length UOp.Op.allOps) 45
opCountWithinCap = lteSelf 45

public export
allOpsComplete : (o : Op) -> Elem o UOp.Op.allOps
allOpsComplete OpConst       = Here
allOpsComplete OpParam       = There Here
allOpsComplete OpAlu         = There (There Here)
allOpsComplete OpCast        = There (There (There Here))
allOpsComplete OpWhere       = There (There (There (There Here)))
allOpsComplete OpJoin        = There (There (There (There (There Here))))
allOpsComplete OpLoop        = There (There (There (There (There (There Here)))))
allOpsComplete OpJump        = There (There (There (There (There (There (There Here))))))
allOpsComplete OpSwitch      = There (There (There (There (There (There (There (There Here)))))))
allOpsComplete OpReturn      = There (There (There (There (There (There (There (There (There Here))))))))
allOpsComplete OpCall        = There (There (There (There (There (There (There (There (There (There Here)))))))))
allOpsComplete OpTailCall    = There (There (There (There (There (There (There (There (There (There (There Here))))))))))
allOpsComplete OpGuard       = There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))
allOpsComplete OpCrash       = There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))
allOpsComplete OpUnreachable = There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))
allOpsComplete OpWait        = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))
allOpsComplete OpCon         = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))
allOpsComplete OpField       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))
allOpsComplete OpTag         = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))
allOpsComplete OpLambda      = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))
allOpsComplete OpApply       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))
allOpsComplete OpMemoDelay   = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))
allOpsComplete OpMemoForce   = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))
allOpsComplete OpArrayBuild  = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))
allOpsComplete OpArrayIndex  = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))
allOpsComplete OpArrayView   = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))
allOpsComplete OpRange       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))
allOpsComplete OpReduce      = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))
allOpsComplete OpBarrier     = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))
allOpsComplete OpAlloc       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))
allOpsComplete OpLoad        = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))
allOpsComplete OpStore       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))
allOpsComplete OpExchange    = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))
allOpsComplete OpMma         = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))
allOpsComplete OpArrayUpdate = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))
allOpsComplete OpShuffle     = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))
allOpsComplete OpAsyncCopy   = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))
allOpsComplete OpDup         = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))))
allOpsComplete OpDrop        = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))))
allOpsComplete OpIsUnique    = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))))))
allOpsComplete OpReset       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))))))
allOpsComplete OpReuse       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))))))))
allOpsComplete OpHole        = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))))))))
allOpsComplete OpFrameOp     = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))))))))))
allOpsComplete OpExtCall     = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))))))))))

public export
parsePrintOpRoundtrip : (o : Op) -> parseOpName (opName o) = Just o
parsePrintOpRoundtrip OpConst       = Refl
parsePrintOpRoundtrip OpParam       = Refl
parsePrintOpRoundtrip OpAlu         = Refl
parsePrintOpRoundtrip OpCast        = Refl
parsePrintOpRoundtrip OpWhere       = Refl
parsePrintOpRoundtrip OpJoin        = Refl
parsePrintOpRoundtrip OpLoop        = Refl
parsePrintOpRoundtrip OpJump        = Refl
parsePrintOpRoundtrip OpSwitch      = Refl
parsePrintOpRoundtrip OpReturn      = Refl
parsePrintOpRoundtrip OpCall        = Refl
parsePrintOpRoundtrip OpTailCall    = Refl
parsePrintOpRoundtrip OpGuard       = Refl
parsePrintOpRoundtrip OpCrash       = Refl
parsePrintOpRoundtrip OpUnreachable = Refl
parsePrintOpRoundtrip OpWait        = Refl
parsePrintOpRoundtrip OpCon         = Refl
parsePrintOpRoundtrip OpField       = Refl
parsePrintOpRoundtrip OpTag         = Refl
parsePrintOpRoundtrip OpLambda      = Refl
parsePrintOpRoundtrip OpApply       = Refl
parsePrintOpRoundtrip OpMemoDelay   = Refl
parsePrintOpRoundtrip OpMemoForce   = Refl
parsePrintOpRoundtrip OpArrayBuild  = Refl
parsePrintOpRoundtrip OpArrayIndex  = Refl
parsePrintOpRoundtrip OpArrayView   = Refl
parsePrintOpRoundtrip OpRange       = Refl
parsePrintOpRoundtrip OpReduce      = Refl
parsePrintOpRoundtrip OpBarrier     = Refl
parsePrintOpRoundtrip OpAlloc       = Refl
parsePrintOpRoundtrip OpLoad        = Refl
parsePrintOpRoundtrip OpStore       = Refl
parsePrintOpRoundtrip OpExchange    = Refl
parsePrintOpRoundtrip OpMma         = Refl
parsePrintOpRoundtrip OpArrayUpdate = Refl
parsePrintOpRoundtrip OpShuffle     = Refl
parsePrintOpRoundtrip OpAsyncCopy   = Refl
parsePrintOpRoundtrip OpDup         = Refl
parsePrintOpRoundtrip OpDrop        = Refl
parsePrintOpRoundtrip OpIsUnique    = Refl
parsePrintOpRoundtrip OpReset       = Refl
parsePrintOpRoundtrip OpReuse       = Refl
parsePrintOpRoundtrip OpHole        = Refl
parsePrintOpRoundtrip OpFrameOp     = Refl
parsePrintOpRoundtrip OpExtCall     = Refl

public export
opCodeRoundtrip : (o : Op) -> opFromCode (opCode o) = Just o
opCodeRoundtrip OpConst       = Refl
opCodeRoundtrip OpParam       = Refl
opCodeRoundtrip OpAlu         = Refl
opCodeRoundtrip OpCast        = Refl
opCodeRoundtrip OpWhere       = Refl
opCodeRoundtrip OpJoin        = Refl
opCodeRoundtrip OpLoop        = Refl
opCodeRoundtrip OpJump        = Refl
opCodeRoundtrip OpSwitch      = Refl
opCodeRoundtrip OpReturn      = Refl
opCodeRoundtrip OpCall        = Refl
opCodeRoundtrip OpTailCall    = Refl
opCodeRoundtrip OpGuard       = Refl
opCodeRoundtrip OpCrash       = Refl
opCodeRoundtrip OpUnreachable = Refl
opCodeRoundtrip OpWait        = Refl
opCodeRoundtrip OpCon         = Refl
opCodeRoundtrip OpField       = Refl
opCodeRoundtrip OpTag         = Refl
opCodeRoundtrip OpLambda      = Refl
opCodeRoundtrip OpApply       = Refl
opCodeRoundtrip OpMemoDelay   = Refl
opCodeRoundtrip OpMemoForce   = Refl
opCodeRoundtrip OpArrayBuild  = Refl
opCodeRoundtrip OpArrayIndex  = Refl
opCodeRoundtrip OpArrayView   = Refl
opCodeRoundtrip OpRange       = Refl
opCodeRoundtrip OpReduce      = Refl
opCodeRoundtrip OpBarrier     = Refl
opCodeRoundtrip OpAlloc       = Refl
opCodeRoundtrip OpLoad        = Refl
opCodeRoundtrip OpStore       = Refl
opCodeRoundtrip OpExchange    = Refl
opCodeRoundtrip OpMma         = Refl
opCodeRoundtrip OpArrayUpdate = Refl
opCodeRoundtrip OpShuffle     = Refl
opCodeRoundtrip OpAsyncCopy   = Refl
opCodeRoundtrip OpDup         = Refl
opCodeRoundtrip OpDrop        = Refl
opCodeRoundtrip OpIsUnique    = Refl
opCodeRoundtrip OpReset       = Refl
opCodeRoundtrip OpReuse       = Refl
opCodeRoundtrip OpHole        = Refl
opCodeRoundtrip OpFrameOp     = Refl
opCodeRoundtrip OpExtCall     = Refl

public export
opCodeInjective : (o1, o2 : Op) -> opCode o1 = opCode o2 -> o1 = o2
opCodeInjective o1 o2 eq =
  let h : (Just o1 = Just o2)
      h = trans (sym (opCodeRoundtrip o1)) (trans (cong opFromCode eq) (opCodeRoundtrip o2))
  in justInj h
  where
    justInj : {0 x, y : a} -> Just x = Just y -> x = y
    justInj Refl = Refl

elemOpCode : Op -> List Op -> Bool
elemOpCode _ []        = False
elemOpCode x (y :: ys) = (opCode x == opCode y) || elemOpCode x ys

public export
allOpCodesDistinct : Bool
allOpCodesDistinct = distinctOps UOp.Op.allOps
  where
    distinctOps : List Op -> Bool
    distinctOps []        = True
    distinctOps (x :: xs) = not (elemOpCode x xs) && distinctOps xs

public export
allOpCodesDistinctHolds : UOp.Proofs.allOpCodesDistinct = True
allOpCodesDistinctHolds = Refl

opCodeEqRefl : (o : Op) -> (opCode o == opCode o) = True
opCodeEqRefl OpConst       = Refl
opCodeEqRefl OpParam       = Refl
opCodeEqRefl OpAlu         = Refl
opCodeEqRefl OpCast        = Refl
opCodeEqRefl OpWhere       = Refl
opCodeEqRefl OpJoin        = Refl
opCodeEqRefl OpLoop        = Refl
opCodeEqRefl OpJump        = Refl
opCodeEqRefl OpSwitch      = Refl
opCodeEqRefl OpReturn      = Refl
opCodeEqRefl OpCall        = Refl
opCodeEqRefl OpTailCall    = Refl
opCodeEqRefl OpGuard       = Refl
opCodeEqRefl OpCrash       = Refl
opCodeEqRefl OpUnreachable = Refl
opCodeEqRefl OpWait        = Refl
opCodeEqRefl OpCon         = Refl
opCodeEqRefl OpField       = Refl
opCodeEqRefl OpTag         = Refl
opCodeEqRefl OpLambda      = Refl
opCodeEqRefl OpApply       = Refl
opCodeEqRefl OpMemoDelay   = Refl
opCodeEqRefl OpMemoForce   = Refl
opCodeEqRefl OpArrayBuild  = Refl
opCodeEqRefl OpArrayIndex  = Refl
opCodeEqRefl OpArrayView   = Refl
opCodeEqRefl OpRange       = Refl
opCodeEqRefl OpReduce      = Refl
opCodeEqRefl OpBarrier     = Refl
opCodeEqRefl OpAlloc       = Refl
opCodeEqRefl OpLoad        = Refl
opCodeEqRefl OpStore       = Refl
opCodeEqRefl OpExchange    = Refl
opCodeEqRefl OpMma         = Refl
opCodeEqRefl OpArrayUpdate = Refl
opCodeEqRefl OpShuffle     = Refl
opCodeEqRefl OpAsyncCopy   = Refl
opCodeEqRefl OpDup         = Refl
opCodeEqRefl OpDrop        = Refl
opCodeEqRefl OpIsUnique    = Refl
opCodeEqRefl OpReset       = Refl
opCodeEqRefl OpReuse       = Refl
opCodeEqRefl OpHole        = Refl
opCodeEqRefl OpFrameOp     = Refl
opCodeEqRefl OpExtCall     = Refl

distinctOpsList : List Op -> Bool
distinctOpsList []        = True
distinctOpsList (x :: xs) = not (elemOpCode x xs) && distinctOpsList xs

notElemByCode : (x : Op) -> (xs : List Op) -> elemOpCode x xs = False -> Not (Elem x xs)
notElemByCode x (x :: ys) h Here =
  absurd (replace {p = \b => (b || elemOpCode x ys) = False} (opCodeEqRefl x) h)
notElemByCode x (y :: ys) h (There e) =
  notElemByCode x ys (orFalseR (opCode x == opCode y) (elemOpCode x ys) h) e
  where
    orFalseR : (a, b : Bool) -> (a || b) = False -> b = False
    orFalseR False _ p = p
    orFalseR True  _ p = absurd p

distinctOpsSound : (xs : List Op) -> distinctOpsList xs = True -> NoDup xs
distinctOpsSound []        _   = NDNil
distinctOpsSound (x :: xs) prf =
  let (hNot, hRest) = splitAnd prf
      hFalse        = notTrueIsFalse hNot
  in NDCons (notElemByCode x xs hFalse) (distinctOpsSound xs hRest)
  where
    splitAnd : {a, b : Bool} -> (a && b) = True -> (a = True, b = True)
    splitAnd {a = True}  p = (Refl, p)
    splitAnd {a = False} p = absurd p

    notTrueIsFalse : {b : Bool} -> not b = True -> b = False
    notTrueIsFalse {b = False} _ = Refl
    notTrueIsFalse {b = True}  p = absurd p

public export
allOpsNoDup : NoDup UOp.Op.allOps
allOpsNoDup = distinctOpsSound UOp.Op.allOps Refl

-- 2. Unforgeability of Linear Capabilities & Arithmetic/Cast Soundness/Completeness

decEqRefl : {0 a : Type} -> (dec : (x, y : a) -> Dec (x = y)) -> (x : a) -> dec x x = Yes Refl
decEqRefl dec x with (dec x x)
  _ | Yes Refl = Refl
  _ | No  neq  = void (neq Refl)

boolTrueRestore : (b : Bool) -> (0 ok : b = True) -> b = True
boolTrueRestore True  _    = Refl
boolTrueRestore False Refl impossible

decideArithFloatJust : {t : Ty} -> (flt : IsArithFloat t) -> decideArithFloat t = Just flt
decideArithFloatJust AFF16  = Refl
decideArithFloatJust AFBF16 = Refl
decideArithFloatJust AFF32  = Refl
decideArithFloatJust AFF64  = Refl

||| Soundness of `CastTyping` with respect to the verifier predicate `castTypesOk`.
public export
castTypingSound : {cop : CastOp} -> {a, b : Ty} -> CastTyping cop a b -> castTypesOk cop a b = True
castTypingSound (CTZExt {w1} {w2} {ok}) =
  rewrite boolTrueRestore (widthBits w1 < widthBits w2) ok in Refl
castTypingSound (CTSExt {w1} {w2} {ok}) =
  rewrite boolTrueRestore (widthBits w1 < widthBits w2) ok in Refl
castTypingSound (CTTrunc {w1} {w2} {ok}) =
  rewrite boolTrueRestore (widthBits w2 < widthBits w1) ok in Refl
castTypingSound (CTSIToFP {flt = AFF16})  = Refl
castTypingSound (CTSIToFP {flt = AFBF16}) = Refl
castTypingSound (CTSIToFP {flt = AFF32})  = Refl
castTypingSound (CTSIToFP {flt = AFF64})  = Refl
castTypingSound (CTUIToFP {flt = AFF16})  = Refl
castTypingSound (CTUIToFP {flt = AFBF16}) = Refl
castTypingSound (CTUIToFP {flt = AFF32})  = Refl
castTypingSound (CTUIToFP {flt = AFF64})  = Refl
castTypingSound (CTFPToSI {flt = AFF16})  = Refl
castTypingSound (CTFPToSI {flt = AFBF16}) = Refl
castTypingSound (CTFPToSI {flt = AFF32})  = Refl
castTypingSound (CTFPToSI {flt = AFF64})  = Refl
castTypingSound (CTFPToUI {flt = AFF16})  = Refl
castTypingSound (CTFPToUI {flt = AFBF16}) = Refl
castTypingSound (CTFPToUI {flt = AFF32})  = Refl
castTypingSound (CTFPToUI {flt = AFF64})  = Refl
castTypingSound (CTBitcast bc) = go bc
  where
    go : {x, y : Ty} -> (c : CanBitcast x y) -> castTypesOk CastBitcast x y = True
    go (BitcastIntSign {w}) = rewrite decEqRefl decEqWidth w in Refl
    go BitcastI64F64        = Refl
    go BitcastF64I64        = Refl
    go BitcastI32F32        = Refl
    go BitcastF32I32        = Refl
    go BitcastI16F16        = Refl
    go BitcastF16I16        = Refl
    go BitcastI16BF16       = Refl
    go BitcastBF16I16       = Refl
    go BitcastI8F8E4M3      = Refl
    go BitcastF8E4M3I8      = Refl
    go BitcastI8F8E5M2      = Refl
    go BitcastF8E5M2I8      = Refl
    go BitcastI8Packed4     = Refl
    go BitcastPacked4I8     = Refl
    go BitcastU32Char       = Refl
    go BitcastCharU32       = Refl
castTypingSound CTNumWiden = Refl
castTypingSound (CTNumWidenFloat {a} {fltA} {fltB = AFF16} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank a < floatRank TF16) ok in Refl
castTypingSound (CTNumWidenFloat {a} {fltA} {fltB = AFBF16} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank a < floatRank TBF16) ok in Refl
castTypingSound (CTNumWidenFloat {a} {fltA} {fltB = AFF32} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank a < floatRank TF32) ok in Refl
castTypingSound (CTNumWidenFloat {a} {fltA} {fltB = AFF64} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank a < floatRank TF64) ok in Refl
castTypingSound CTNumNarrow = Refl
castTypingSound (CTNumNarrowFloat {a} {fltA} {fltB = AFF16} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank TF16 < floatRank a) ok in Refl
castTypingSound (CTNumNarrowFloat {a} {fltA} {fltB = AFBF16} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank TBF16 < floatRank a) ok in Refl
castTypingSound (CTNumNarrowFloat {a} {fltA} {fltB = AFF32} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank TF32 < floatRank a) ok in Refl
castTypingSound (CTNumNarrowFloat {a} {fltA} {fltB = AFF64} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank TF64 < floatRank a) ok in Refl

||| Completeness of `castTypesOk`: every cast accepted by the verifier yields a
||| canonical `CastTyping` derivation.
public export
castTypesOkComplete : (cop : CastOp) -> (a, b : Ty) -> castTypesOk cop a b = True -> CastTyping cop a b
castTypesOkComplete cop a b prf with (decideCastTyping cop a b)
  _ | Just ct = ct
  _ | Nothing = absurd prf

||| Verifier mirror agrees: `castTypesOk` rejects `TReuseTok`, `THolePtr`, `TSum`,
||| and `TLArray` for EVERY cast op and EVERY input type in a single `Refl`!
public export
castTypesOkRejectsReuseTok : (cop : CastOp) -> (a : Ty) -> castTypesOk cop a TReuseTok = False
castTypesOkRejectsReuseTok _ _ = Refl

public export
castTypesOkRejectsHolePtr : (cop : CastOp) -> (a, b : Ty) -> castTypesOk cop a (THolePtr b) = False
castTypesOkRejectsHolePtr _ _ _ = Refl

public export
castTypesOkRejectsSum : (cop : CastOp) -> (a : Ty) -> (sid : Nat) -> castTypesOk cop a (TSum sid) = False
castTypesOkRejectsSum _ _ _ = Refl

public export
castTypesOkRejectsLArray : (cop : CastOp) -> (a : Ty) -> (r : Nat) -> (b : Ty) -> castTypesOk cop a (TLArray r b) = False
castTypesOkRejectsLArray _ _ _ _ = Refl

||| No cast operation can ever fabricate a `TReuseTok`.
public export
castNeverForgesReuseTok : {cop : CastOp} -> {a : Ty} -> CastTyping cop a TReuseTok -> Void
castNeverForgesReuseTok {cop} {a} ct =
  absurd (trans (sym (castTypingSound ct)) (castTypesOkRejectsReuseTok cop a))

||| No cast operation can ever fabricate a `THolePtr`.
public export
castNeverForgesHolePtr : {cop : CastOp} -> {a, b : Ty} -> CastTyping cop a (THolePtr b) -> Void
castNeverForgesHolePtr {cop} {a} {b} ct =
  absurd (trans (sym (castTypingSound ct)) (castTypesOkRejectsHolePtr cop a b))

||| No cast operation can ever fabricate a heap sum cell.
public export
castNeverForgesSum : {cop : CastOp} -> {a : Ty} -> {sid : Nat} -> CastTyping cop a (TSum sid) -> Void
castNeverForgesSum {cop} {a} {sid} ct =
  absurd (trans (sym (castTypingSound ct)) (castTypesOkRejectsSum cop a sid))

||| No cast operation can ever fabricate a linear array handle.
public export
castNeverForgesLArray : {cop : CastOp} -> {a : Ty} -> {r : Nat} -> {b : Ty} -> CastTyping cop a (TLArray r b) -> Void
castNeverForgesLArray {cop} {a} {r} {b} ct =
  absurd (trans (sym (castTypingSound ct)) (castTypesOkRejectsLArray cop a r b))

decideUnaryIntSound : (op : AluOp) -> (ctor : {w : Width} -> {s : Signedness} -> AluUnaryTyping op (TInt w s) (TInt w s)) ->
                      (w : Width) -> (s : Signedness) ->
                      isJust (decideUnaryInt op ctor [TInt w s] (TInt w s)) = True
decideUnaryIntSound _ _ w s =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl

decideUnaryFloatSound : (op : AluOp) -> (ctor : {t : Ty} -> {auto flt : IsArithFloat t} -> AluUnaryTyping op t t) ->
                        {t : Ty} -> (flt : IsArithFloat t) ->
                        isJust (decideUnaryFloat op ctor [t] t) = True
decideUnaryFloatSound _ _ {t} flt =
  rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl

decideBinIntSound : (op : AluOp) -> (ctor : {w : Width} -> {s : Signedness} -> AluBinTyping op (TInt w s) (TInt w s) (TInt w s)) ->
                    (w : Width) -> (s : Signedness) ->
                    isJust (decideBinInt op ctor [TInt w s, TInt w s] (TInt w s)) = True
decideBinIntSound _ _ w s =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl

decideBinSignedIntSound : (op : AluOp) -> (sgn : Signedness) ->
                          (ctor : {w : Width} -> AluBinTyping op (TInt w sgn) (TInt w sgn) (TInt w sgn)) ->
                          (w : Width) ->
                          isJust (decideBinSignedInt op sgn ctor [TInt w sgn, TInt w sgn] (TInt w sgn)) = True
decideBinSignedIntSound _ sgn _ w =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness sgn in Refl

decideDivIntSound : (op : AluOp) -> (sgn : Signedness) ->
                    (ctor : {w : Width} -> AluDivTyping op (TInt w sgn)) ->
                    (w : Width) ->
                    isJust (decideDivInt op sgn ctor [TInt w sgn, TInt w sgn] (TInt w sgn)) = True
decideDivIntSound _ sgn _ w =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness sgn in Refl

decideBinFloatSound : (op : AluOp) -> (ctor : {t : Ty} -> {auto flt : IsArithFloat t} -> AluBinTyping op t t t) ->
                      {t : Ty} -> (flt : IsArithFloat t) ->
                      isJust (decideBinFloat op ctor [t, t] t) = True
decideBinFloatSound _ _ {t} flt =
  rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl

decideIntCmpSound : (op : AluOp) -> (ctor : {w : Width} -> {s : Signedness} -> AluBinTyping op (TInt w s) (TInt w s) TBool) ->
                    (w : Width) -> (s : Signedness) ->
                    isJust (decideIntCmp op ctor [TInt w s, TInt w s] TBool) = True
decideIntCmpSound _ _ w s =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl

decideFloatCmpSound : (op : AluOp) -> (ctor : {t : Ty} -> {auto flt : IsArithFloat t} -> AluBinTyping op t t TBool) ->
                      {t : Ty} -> (flt : IsArithFloat t) ->
                      isJust (decideFloatCmp op ctor [t, t] TBool) = True
decideFloatCmpSound _ _ {t} flt =
  rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl

decidePrimScalarJust : {t : Ty} -> (sc : IsPrimScalar t) -> decidePrimScalar t = Just sc
decidePrimScalarJust PSInt        = Refl
decidePrimScalarJust PSBool       = Refl
decidePrimScalarJust (PSFloat fl) = case fl of
  AFF16  => Refl
  AFBF16 => Refl
  AFF32  => Refl
  AFF64  => Refl

decideVecZipSound : (op : AluOp) -> (ctor : {n : Nat} -> {el : Ty} -> {auto sc : IsPrimScalar el} -> AluBinTyping op (TVec n el) (TVec n el) (TVec n el)) ->
                    (n : Nat) -> {el : Ty} -> (sc : IsPrimScalar el) ->
                    isJust (decideVecZip op ctor [TVec n el, TVec n el] (TVec n el)) = True
decideVecZipSound _ _ n {el} sc =
  rewrite decidePrimScalarJust sc in
  rewrite decEqRefl decEq n in
  rewrite decEqRefl decEqTy el in Refl

||| Soundness of `AluTyping` with respect to `aluTypesOk`.
public export
aluTypingSound : {op : AluOp} -> {args : List Ty} -> {res : Ty} ->
                 AluTyping op args res -> aluTypesOk op args res = True
aluTypingSound (ATUnary (AUTNeg {w} {s}))      = decideUnaryIntSound   AluNeg    AUTNeg    w s
aluTypingSound (ATUnary (AUTBitNot {w} {s}))   = decideUnaryIntSound   AluBitNot AUTBitNot w s
aluTypingSound (ATUnary AUTNot)                = Refl
aluTypingSound (ATUnary (AUTFNeg {flt}))       = decideUnaryFloatSound AluFNeg   AUTFNeg   flt
aluTypingSound (ATUnary (AUTSqrt {flt}))       = decideUnaryFloatSound AluSqrt   AUTSqrt   flt
aluTypingSound (ATUnary (AUTSin {flt}))        = decideUnaryFloatSound AluSin    AUTSin    flt
aluTypingSound (ATUnary (AUTCos {flt}))        = decideUnaryFloatSound AluCos    AUTCos    flt
aluTypingSound (ATUnary (AUTTan {flt}))        = decideUnaryFloatSound AluTan    AUTTan    flt
aluTypingSound (ATUnary (AUTASin {flt}))       = decideUnaryFloatSound AluASin   AUTASin   flt
aluTypingSound (ATUnary (AUTACos {flt}))       = decideUnaryFloatSound AluACos   AUTACos   flt
aluTypingSound (ATUnary (AUTATan {flt}))       = decideUnaryFloatSound AluATan   AUTATan   flt
aluTypingSound (ATUnary (AUTExp {flt}))        = decideUnaryFloatSound AluExp    AUTExp    flt
aluTypingSound (ATUnary (AUTLog {flt}))        = decideUnaryFloatSound AluLog    AUTLog    flt
aluTypingSound (ATUnary (AUTFloor {flt}))      = decideUnaryFloatSound AluFloor  AUTFloor  flt
aluTypingSound (ATUnary (AUTCeil {flt}))       = decideUnaryFloatSound AluCeil   AUTCeil   flt
aluTypingSound (ATUnary (AUTRecip {flt}))      = decideUnaryFloatSound AluRecip  AUTRecip  flt
aluTypingSound (ATUnary (AUTPopcnt {w} {s}))   = decideUnaryIntSound   AluPopcnt AUTPopcnt w s
aluTypingSound (ATUnary (AUTClz {w} {s}))      = decideUnaryIntSound   AluClz    AUTClz    w s
aluTypingSound (ATUnary (AUTCtz {w} {s}))      = decideUnaryIntSound   AluCtz    AUTCtz    w s
aluTypingSound (ATUnary (AUTBswap {w} {s}))    = decideUnaryIntSound   AluBswap  AUTBswap  w s
aluTypingSound (ATUnary (AUTExp2 {flt}))       = decideUnaryFloatSound AluExp2   AUTExp2   flt
aluTypingSound (ATUnary (AUTLog2 {flt}))       = decideUnaryFloatSound AluLog2   AUTLog2   flt
aluTypingSound (ATUnary (AUTRsqrt {flt}))      = decideUnaryFloatSound AluRsqrt  AUTRsqrt  flt
aluTypingSound (ATUnary (AUTSplat {n} {el} {pos} {sc})) =
  rewrite boolTrueRestore (n > 0) pos in
  rewrite decidePrimScalarJust sc in
  rewrite decEqRefl decEqTy el in Refl
aluTypingSound (ATBin (ABTAdd {w} {s}))        = decideBinIntSound       AluAdd    ABTAdd    w s
aluTypingSound (ATBin (ABTSub {w} {s}))        = decideBinIntSound       AluSub    ABTSub    w s
aluTypingSound (ATBin (ABTMul {w} {s}))        = decideBinIntSound       AluMul    ABTMul    w s
aluTypingSound (ATBin (ABTAnd {w} {s}))        = decideBinIntSound       AluAnd    ABTAnd    w s
aluTypingSound (ATBin (ABTOr {w} {s}))         = decideBinIntSound       AluOr     ABTOr     w s
aluTypingSound (ATBin (ABTXor {w} {s}))        = decideBinIntSound       AluXor    ABTXor    w s
aluTypingSound (ATBin (ABTShlS {w}))           = decideBinSignedIntSound AluShlS   Signed   ABTShlS w
aluTypingSound (ATBin (ABTShlU {w}))           = decideBinSignedIntSound AluShlU   Unsigned ABTShlU w
aluTypingSound (ATBin (ABTShrS {w}))           = decideBinSignedIntSound AluShrS   Signed   ABTShrS w
aluTypingSound (ATBin (ABTShrU {w}))           = decideBinSignedIntSound AluShrU   Unsigned ABTShrU w
aluTypingSound (ATBin (ABTMin {w} {s}))        = decideBinIntSound       AluMin    ABTMin    w s
aluTypingSound (ATBin (ABTMinFloat {flt = AFF16}))  = Refl
aluTypingSound (ATBin (ABTMinFloat {flt = AFBF16})) = Refl
aluTypingSound (ATBin (ABTMinFloat {flt = AFF32}))  = Refl
aluTypingSound (ATBin (ABTMinFloat {flt = AFF64}))  = Refl
aluTypingSound (ATBin (ABTMax {w} {s}))        = decideBinIntSound       AluMax    ABTMax    w s
aluTypingSound (ATBin (ABTMaxFloat {flt = AFF16}))  = Refl
aluTypingSound (ATBin (ABTMaxFloat {flt = AFBF16})) = Refl
aluTypingSound (ATBin (ABTMaxFloat {flt = AFF32}))  = Refl
aluTypingSound (ATBin (ABTMaxFloat {flt = AFF64}))  = Refl
aluTypingSound (ATBin (ABTRotl {w} {s}))       = decideBinIntSound       AluRotl   ABTRotl   w s
aluTypingSound (ATBin (ABTMulHi {w} {s}))      = decideBinIntSound       AluMulHi  ABTMulHi  w s
aluTypingSound (ATBin (ABTFAdd {flt}))         = decideBinFloatSound     AluFAdd   ABTFAdd   flt
aluTypingSound (ATBin (ABTFSub {flt}))         = decideBinFloatSound     AluFSub   ABTFSub   flt
aluTypingSound (ATBin (ABTFMul {flt}))         = decideBinFloatSound     AluFMul   ABTFMul   flt
aluTypingSound (ATBin (ABTFDiv {flt}))         = decideBinFloatSound     AluFDiv   ABTFDiv   flt
aluTypingSound (ATBin (ABTFPow {flt}))         = decideBinFloatSound     AluFPow   ABTFPow   flt
aluTypingSound (ATBin (ABTEqInt {w} {s}))      = decideIntCmpSound       AluEq     ABTEqInt  w s
aluTypingSound (ATBin ABTEqBool)               = Refl
aluTypingSound (ATBin ABTEqChar)               = Refl
aluTypingSound (ATBin (ABTNeInt {w} {s}))      = decideIntCmpSound       AluNe     ABTNeInt  w s
aluTypingSound (ATBin ABTNeBool)               = Refl
aluTypingSound (ATBin ABTNeChar)               = Refl
aluTypingSound (ATBin (ABTSLt {w} {s}))        = decideIntCmpSound       AluSLt    ABTSLt    w s
aluTypingSound (ATBin (ABTSLe {w} {s}))        = decideIntCmpSound       AluSLe    ABTSLe    w s
aluTypingSound (ATBin (ABTULt {w} {s}))        = decideIntCmpSound       AluULt    ABTULt    w s
aluTypingSound (ATBin (ABTULe {w} {s}))        = decideIntCmpSound       AluULe    ABTULe    w s
aluTypingSound (ATBin (ABTFEq {flt}))          = decideFloatCmpSound     AluFEq    ABTFEq    flt
aluTypingSound (ATBin (ABTFNe {flt}))          = decideFloatCmpSound     AluFNe    ABTFNe    flt
aluTypingSound (ATBin (ABTFLt {flt}))          = decideFloatCmpSound     AluFLt    ABTFLt    flt
aluTypingSound (ATBin (ABTFLe {flt}))          = decideFloatCmpSound     AluFLe    ABTFLe    flt
aluTypingSound (ATBin (ABTLut4 {wIdx} {wTbl} {wDst} {okIdx} {okDst})) =
  rewrite boolTrueRestore (widthBits wIdx <= widthBits wTbl) okIdx in
  rewrite boolTrueRestore (widthBits wDst <= widthBits wTbl) okDst in Refl
aluTypingSound (ATBin (ABTExtract {el} {sc})) =
  rewrite decidePrimScalarJust sc in rewrite decEqRefl decEqTy el in Refl
aluTypingSound (ATBin (ABTZipLo {n} {sc})) = decideVecZipSound AluZipLo ABTZipLo n sc
aluTypingSound (ATBin (ABTZipHi {n} {sc})) = decideVecZipSound AluZipHi ABTZipHi n sc
aluTypingSound (ATDiv (ADTUDiv {w}))      = decideDivIntSound AluUDiv      Unsigned ADTUDiv      w
aluTypingSound (ATDiv (ADTURem {w}))      = decideDivIntSound AluURem      Unsigned ADTURem      w
aluTypingSound (ATDiv (ADTEuclidDiv {w})) = decideDivIntSound AluEuclidDiv Signed   ADTEuclidDiv w
aluTypingSound (ATDiv (ADTEuclidMod {w})) = decideDivIntSound AluEuclidMod Signed   ADTEuclidMod w
aluTypingSound (ATTernary (ATTFma {t} {flt})) =
  rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl
aluTypingSound (ATTernary (ATTLop3 {w} {s})) =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl
aluTypingSound (ATTernary (ATTPrmt {s})) =
  rewrite decEqRefl decEqSignedness s in Refl
aluTypingSound (ATTernary (ATTInsert {n} {el} {sc})) =
  rewrite decidePrimScalarJust sc in rewrite decEqRefl decEq n in rewrite decEqRefl decEqTy el in Refl

||| Completeness of `aluTypesOk`: every ALU op accepted by the verifier yields
||| a canonical `AluTyping` derivation.
public export
aluTypesOkComplete : (op : AluOp) -> (args : List Ty) -> (res : Ty) ->
                     aluTypesOk op args res = True -> AluTyping op args res
aluTypesOkComplete op args res prf with (decideAluTyping op args res)
  _ | Just at = at
  _ | Nothing = absurd prf

||| Universal ALU result classification: every well-typed `OpAlu` produces
||| either a primitive numeric/bool scalar (`IsPrimScalar`) or a 1-level vector
||| of primitive scalars — NEVER a linear capability (`TReuseTok`, `THolePtr`),
||| heap object (`TSum`, `TLArray`), or nested `TVec`.
public export
aluResultIsPrimOrVec : {op : AluOp} -> {args : List Ty} -> {res : Ty} ->
                       AluTyping op args res ->
                       Either (IsPrimScalar res) (n : Nat ** el : Ty ** (IsPrimScalar el, res = TVec n el))
aluResultIsPrimOrVec (ATUnary u)   = unaryRes u
  where
    unaryRes : {o : AluOp} -> {a, r : Ty} -> AluUnaryTyping o a r ->
               Either (IsPrimScalar r) (n : Nat ** el : Ty ** (IsPrimScalar el, r = TVec n el))
    unaryRes AUTNeg              = Left PSInt
    unaryRes AUTBitNot           = Left PSInt
    unaryRes AUTNot              = Left PSBool
    unaryRes (AUTFNeg {flt})     = Left (PSFloat flt)
    unaryRes (AUTSqrt {flt})     = Left (PSFloat flt)
    unaryRes (AUTSin {flt})      = Left (PSFloat flt)
    unaryRes (AUTCos {flt})      = Left (PSFloat flt)
    unaryRes (AUTTan {flt})      = Left (PSFloat flt)
    unaryRes (AUTASin {flt})     = Left (PSFloat flt)
    unaryRes (AUTACos {flt})     = Left (PSFloat flt)
    unaryRes (AUTATan {flt})     = Left (PSFloat flt)
    unaryRes (AUTExp {flt})      = Left (PSFloat flt)
    unaryRes (AUTLog {flt})      = Left (PSFloat flt)
    unaryRes (AUTFloor {flt})    = Left (PSFloat flt)
    unaryRes (AUTCeil {flt})     = Left (PSFloat flt)
    unaryRes (AUTRecip {flt})    = Left (PSFloat flt)
    unaryRes AUTPopcnt           = Left PSInt
    unaryRes AUTClz              = Left PSInt
    unaryRes AUTCtz              = Left PSInt
    unaryRes AUTBswap            = Left PSInt
    unaryRes (AUTExp2 {flt})     = Left (PSFloat flt)
    unaryRes (AUTLog2 {flt})     = Left (PSFloat flt)
    unaryRes (AUTRsqrt {flt})    = Left (PSFloat flt)
    unaryRes (AUTSplat {n} {el} {sc}) = Right (n ** el ** (sc, Refl))
aluResultIsPrimOrVec (ATBin b)     = binRes b
  where
    binRes : {o : AluOp} -> {a, c, r : Ty} -> AluBinTyping o a c r ->
             Either (IsPrimScalar r) (n : Nat ** el : Ty ** (IsPrimScalar el, r = TVec n el))
    binRes ABTAdd                  = Left PSInt
    binRes ABTSub                  = Left PSInt
    binRes ABTMul                  = Left PSInt
    binRes ABTAnd                  = Left PSInt
    binRes ABTOr                   = Left PSInt
    binRes ABTXor                  = Left PSInt
    binRes ABTShlS                 = Left PSInt
    binRes ABTShlU                 = Left PSInt
    binRes ABTShrS                 = Left PSInt
    binRes ABTShrU                 = Left PSInt
    binRes ABTMin                  = Left PSInt
    binRes (ABTMinFloat {flt})     = Left (PSFloat flt)
    binRes ABTMax                  = Left PSInt
    binRes (ABTMaxFloat {flt})     = Left (PSFloat flt)
    binRes ABTRotl                 = Left PSInt
    binRes ABTMulHi                = Left PSInt
    binRes (ABTFAdd {flt})         = Left (PSFloat flt)
    binRes (ABTFSub {flt})         = Left (PSFloat flt)
    binRes (ABTFMul {flt})         = Left (PSFloat flt)
    binRes (ABTFDiv {flt})         = Left (PSFloat flt)
    binRes (ABTFPow {flt})         = Left (PSFloat flt)
    binRes ABTEqInt                = Left PSBool
    binRes ABTEqBool               = Left PSBool
    binRes ABTEqChar               = Left PSBool
    binRes ABTNeInt                = Left PSBool
    binRes ABTNeBool               = Left PSBool
    binRes ABTNeChar               = Left PSBool
    binRes ABTSLt                  = Left PSBool
    binRes ABTSLe                  = Left PSBool
    binRes ABTULt                  = Left PSBool
    binRes ABTULe                  = Left PSBool
    binRes ABTFEq                  = Left PSBool
    binRes ABTFNe                  = Left PSBool
    binRes ABTFLt                  = Left PSBool
    binRes ABTFLe                  = Left PSBool
    binRes ABTLut4                 = Left PSInt
    binRes (ABTExtract {sc})       = Left sc
    binRes (ABTZipLo {n} {el} {sc}) = Right (n ** el ** (sc, Refl))
    binRes (ABTZipHi {n} {el} {sc}) = Right (n ** el ** (sc, Refl))
aluResultIsPrimOrVec (ATDiv d)     = divRes d
  where
    divRes : {o : AluOp} -> {a : Ty} -> AluDivTyping o a ->
             Either (IsPrimScalar a) (n : Nat ** el : Ty ** (IsPrimScalar el, a = TVec n el))
    divRes ADTUDiv      = Left PSInt
    divRes ADTURem      = Left PSInt
    divRes ADTEuclidDiv = Left PSInt
    divRes ADTEuclidMod = Left PSInt
aluResultIsPrimOrVec (ATTernary t) = ternRes t
  where
    ternRes : {o : AluOp} -> {a, b, c, r : Ty} -> AluTernaryTyping o a b c r ->
              Either (IsPrimScalar r) (n : Nat ** el : Ty ** (IsPrimScalar el, r = TVec n el))
    ternRes (ATTFma {flt})           = Left (PSFloat flt)
    ternRes ATTLop3                  = Left PSInt
    ternRes ATTPrmt                  = Left PSInt
    ternRes (ATTInsert {n} {el} {sc}) = Right (n ** el ** (sc, Refl))

primScalarNotReuseTok : IsPrimScalar TReuseTok -> Void
primScalarNotReuseTok (PSFloat f) = case f of {}

primScalarNotHolePtr : IsPrimScalar (THolePtr b) -> Void
primScalarNotHolePtr (PSFloat f) = case f of {}

primScalarNotVec : IsPrimScalar (TVec n el) -> Void
primScalarNotVec (PSFloat f) = case f of {}

||| No ALU operation (including `AluLut4`, `AluExtract`, `AluSplat`, and float ops)
||| can ever fabricate a linear `TReuseTok`.
public export
aluNeverForgesReuseTok : {op : AluOp} -> {args : List Ty} -> AluTyping op args TReuseTok -> Void
aluNeverForgesReuseTok at = case aluResultIsPrimOrVec at of
  Left sc                 => primScalarNotReuseTok sc
  Right (_ ** _ ** (_, eq)) => case eq of Refl impossible

||| No ALU operation can ever fabricate a linear TRMC `THolePtr`.
public export
aluNeverForgesHolePtr : {op : AluOp} -> {args : List Ty} -> {b : Ty} -> AluTyping op args (THolePtr b) -> Void
aluNeverForgesHolePtr at = case aluResultIsPrimOrVec at of
  Left sc                 => primScalarNotHolePtr sc
  Right (_ ** _ ** (_, eq)) => case eq of Refl impossible

||| No ALU operation can ever construct a vector of linear capabilities or nested vectors.
public export
aluNeverBuildsCapVec : {op : AluOp} -> {args : List Ty} -> {n : Nat} ->
                       AluTyping op args (TVec n TReuseTok) -> Void
aluNeverBuildsCapVec at = case aluResultIsPrimOrVec at of
  Left sc => primScalarNotVec sc
  Right (_ ** _ ** (sc, eq)) => case eq of Refl => primScalarNotReuseTok sc

public export
aluNeverBuildsNestedVec : {op : AluOp} -> {args : List Ty} -> {n, m : Nat} -> {el : Ty} ->
                          AluTyping op args (TVec n (TVec m el)) -> Void
aluNeverBuildsNestedVec at = case aluResultIsPrimOrVec at of
  Left sc => primScalarNotVec sc
  Right (_ ** _ ** (sc, eq)) => case eq of Refl => primScalarNotVec sc

||| Verifier mirror: `aluTypesOk` rejects `TReuseTok` and `THolePtr` universally.
public export
aluTypesOkRejectsReuseTok : (op : AluOp) -> (args : List Ty) -> aluTypesOk op args TReuseTok = False
aluTypesOkRejectsReuseTok op args with (aluTypesOk op args TReuseTok) proof eq
  _ | False = Refl
  _ | True  = void (aluNeverForgesReuseTok (aluTypesOkComplete op args TReuseTok eq))

public export
aluTypesOkRejectsHolePtr : (op : AluOp) -> (args : List Ty) -> (b : Ty) -> aluTypesOk op args (THolePtr b) = False
aluTypesOkRejectsHolePtr op args b with (aluTypesOk op args (THolePtr b)) proof eq
  _ | False = Refl
  _ | True  = void (aluNeverForgesHolePtr (aluTypesOkComplete op args (THolePtr b) eq))

public export
lut4AndSplatSafety :
  (aluTypesOk AluLut4  [TInt W64 Signed, TInt W64 Signed] TReuseTok = False,
   aluTypesOk AluLut4  [TInt W64 Signed, TInt W32 Unsigned] (TInt W32 Unsigned) = False,
   aluTypesOk AluLut4  [TInt W8 Unsigned, TInt W64 Unsigned] (TInt W8 Unsigned) = True,
   aluTypesOk AluSplat [TReuseTok] (TVec 4 TReuseTok) = False,
   aluTypesOk AluSplat [TVec 4 TF32] (TVec 4 (TVec 4 TF32)) = False,
   aluTypesOk AluSplat [TF32] (TVec 4 TF32) = True)
lut4AndSplatSafety = (Refl, Refl, Refl, Refl, Refl, Refl)

||| Packed FP8 formats (`TF8E4M3`, `TF8E5M2`) are storage types, not scalar
||| arithmetic floats: scalar float ALU and non-bitcast float casts reject them,
||| while 8-bit `CastBitcast` and arithmetic floats (`TF16`/`TBF16`/`TF32`/`TF64`)
||| match LLVM lowering exactly.
public export
fp8NotArithFloat : (isArithFloatTy TF8E4M3 = False, isArithFloatTy TF8E5M2 = False)
fp8NotArithFloat = (Refl, Refl)

public export
fp8ArithCastRejected :
  (castTypesOk CastNumWiden  TF8E4M3 TF32 = False,
   castTypesOk CastNumNarrow TF32 TF8E4M3 = False,
   castTypesOk CastSIToFP (TInt W32 Signed) TF8E4M3 = False,
   castTypesOk CastFPToSI TF8E5M2 (TInt W32 Signed) = False)
fp8ArithCastRejected = (Refl, Refl, Refl, Refl)

public export
fp8BitcastAllowed :
  (castTypesOk CastBitcast (TInt W8 Unsigned) TF8E4M3 = True,
   castTypesOk CastBitcast TF8E4M3 (TInt W8 Unsigned) = True,
   castTypesOk CastBitcast (TInt W8 Unsigned) TF8E5M2 = True,
   castTypesOk CastBitcast TF8E5M2 (TInt W8 Unsigned) = True)
fp8BitcastAllowed = (Refl, Refl, Refl, Refl)

public export
fp8AluRejected :
  (aluTypesOk AluFAdd [TF8E4M3, TF8E4M3] TF8E4M3 = False,
   aluTypesOk AluFNeg [TF8E5M2] TF8E5M2 = False)
fp8AluRejected = (Refl, Refl)

public export
f16Bf16ConversionRejected :
  (castTypesOk CastNumWiden  TF16  TBF16 = False,
   castTypesOk CastNumNarrow TF16  TBF16 = False,
   castTypesOk CastNumWiden  TBF16 TF16  = False,
   castTypesOk CastNumNarrow TBF16 TF16  = False)
f16Bf16ConversionRejected = (Refl, Refl, Refl, Refl)

public export
arithFloatWidenNarrowAllowed :
  (castTypesOk CastNumWiden  TF16  TF32  = True,
   castTypesOk CastNumWiden  TBF16 TF32  = True,
   castTypesOk CastNumWiden  TF32  TF64  = True,
   castTypesOk CastNumNarrow TF64  TF16  = True,
   castTypesOk CastNumNarrow TF64  TBF16 = True)
arithFloatWidenNarrowAllowed = (Refl, Refl, Refl, Refl, Refl)

-- 3. Scoped Hash-Consing & Pure Operational Semantics Soundness

public export
hashConsSound : (o : Op) -> opCanHashCons o = True ->
                (opMayHaveEffect o = False,
                 opAllocates o = False,
                 opReadsMutable o = False,
                 opWritesMemory o = False)
hashConsSound OpConst       Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpAlu         Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpCast        Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpWhere       Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpField       Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpTag         Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpArrayIndex  Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpArrayView   Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpParam       p = absurd p
hashConsSound OpJoin        p = absurd p
hashConsSound OpLoop        p = absurd p
hashConsSound OpJump        p = absurd p
hashConsSound OpSwitch      p = absurd p
hashConsSound OpReturn      p = absurd p
hashConsSound OpCall        p = absurd p
hashConsSound OpTailCall    p = absurd p
hashConsSound OpGuard       p = absurd p
hashConsSound OpCrash       p = absurd p
hashConsSound OpUnreachable p = absurd p
hashConsSound OpWait        p = absurd p
hashConsSound OpCon         p = absurd p
hashConsSound OpLambda      p = absurd p
hashConsSound OpApply       p = absurd p
hashConsSound OpMemoDelay   p = absurd p
hashConsSound OpMemoForce   p = absurd p
hashConsSound OpArrayBuild  p = absurd p
hashConsSound OpRange       p = absurd p
hashConsSound OpReduce      p = absurd p
hashConsSound OpBarrier     p = absurd p
hashConsSound OpAlloc       p = absurd p
hashConsSound OpLoad        p = absurd p
hashConsSound OpStore       p = absurd p
hashConsSound OpExchange    p = absurd p
hashConsSound OpMma         p = absurd p
hashConsSound OpArrayUpdate p = absurd p
hashConsSound OpShuffle     p = absurd p
hashConsSound OpAsyncCopy   p = absurd p
hashConsSound OpDup         p = absurd p
hashConsSound OpDrop        p = absurd p
hashConsSound OpIsUnique    p = absurd p
hashConsSound OpReset       p = absurd p
hashConsSound OpReuse       p = absurd p
hashConsSound OpHole        p = absurd p
hashConsSound OpFrameOp     p = absurd p
hashConsSound OpExtCall     p = absurd p

public export
fieldAlwaysPure : opCanHashCons OpField = True
fieldAlwaysPure = Refl

public export
conNeverConsed : opCanHashCons OpCon = False
conNeverConsed = Refl

public export
resetNeverConsed : opCanHashCons OpReset = False
resetNeverConsed = Refl

public export
reuseNeverConsed : opCanHashCons OpReuse = False
reuseNeverConsed = Refl

public export
holeNeverConsed : opCanHashCons OpHole = False
holeNeverConsed = Refl

public export
storeNeverConsed : opCanHashCons OpStore = False
storeNeverConsed = Refl

||| Every `RolePure` op never invalidates cached heap reads.
public export
pureOpsNeverInvalidateHeapReads : (o : Op) -> opRole o = RolePure -> opInvalidatesHeapReads o = False
pureOpsNeverInvalidateHeapReads OpConst       Refl = Refl
pureOpsNeverInvalidateHeapReads OpAlu         Refl = Refl
pureOpsNeverInvalidateHeapReads OpCast        Refl = Refl
pureOpsNeverInvalidateHeapReads OpWhere       Refl = Refl
pureOpsNeverInvalidateHeapReads OpField       Refl = Refl
pureOpsNeverInvalidateHeapReads OpTag         Refl = Refl
pureOpsNeverInvalidateHeapReads OpArrayIndex  Refl = Refl
pureOpsNeverInvalidateHeapReads OpArrayView   Refl = Refl
pureOpsNeverInvalidateHeapReads OpParam       Refl impossible
pureOpsNeverInvalidateHeapReads OpJoin        Refl impossible
pureOpsNeverInvalidateHeapReads OpLoop        Refl impossible
pureOpsNeverInvalidateHeapReads OpJump        Refl impossible
pureOpsNeverInvalidateHeapReads OpSwitch      Refl impossible
pureOpsNeverInvalidateHeapReads OpReturn      Refl impossible
pureOpsNeverInvalidateHeapReads OpCall        Refl impossible
pureOpsNeverInvalidateHeapReads OpTailCall    Refl impossible
pureOpsNeverInvalidateHeapReads OpGuard       Refl impossible
pureOpsNeverInvalidateHeapReads OpCrash       Refl impossible
pureOpsNeverInvalidateHeapReads OpUnreachable Refl impossible
pureOpsNeverInvalidateHeapReads OpWait        Refl impossible
pureOpsNeverInvalidateHeapReads OpCon         Refl impossible
pureOpsNeverInvalidateHeapReads OpLambda      Refl impossible
pureOpsNeverInvalidateHeapReads OpApply       Refl impossible
pureOpsNeverInvalidateHeapReads OpMemoDelay   Refl impossible
pureOpsNeverInvalidateHeapReads OpMemoForce   Refl impossible
pureOpsNeverInvalidateHeapReads OpArrayBuild  Refl impossible
pureOpsNeverInvalidateHeapReads OpRange       Refl impossible
pureOpsNeverInvalidateHeapReads OpReduce      Refl impossible
pureOpsNeverInvalidateHeapReads OpBarrier     Refl impossible
pureOpsNeverInvalidateHeapReads OpAlloc       Refl impossible
pureOpsNeverInvalidateHeapReads OpLoad        Refl impossible
pureOpsNeverInvalidateHeapReads OpStore       Refl impossible
pureOpsNeverInvalidateHeapReads OpExchange    Refl impossible
pureOpsNeverInvalidateHeapReads OpMma         Refl impossible
pureOpsNeverInvalidateHeapReads OpArrayUpdate Refl impossible
pureOpsNeverInvalidateHeapReads OpShuffle     Refl impossible
pureOpsNeverInvalidateHeapReads OpAsyncCopy   Refl impossible
pureOpsNeverInvalidateHeapReads OpDup         Refl impossible
pureOpsNeverInvalidateHeapReads OpDrop        Refl impossible
pureOpsNeverInvalidateHeapReads OpIsUnique    Refl impossible
pureOpsNeverInvalidateHeapReads OpReset       Refl impossible
pureOpsNeverInvalidateHeapReads OpReuse       Refl impossible
pureOpsNeverInvalidateHeapReads OpHole        Refl impossible
pureOpsNeverInvalidateHeapReads OpFrameOp     Refl impossible
pureOpsNeverInvalidateHeapReads OpExtCall     Refl impossible

||| Indirect closure invocation (`OpApply`) and memory barriers (`OpBarrier`)
||| both invalidate cached heap reads under the single invalidation law.
public export
applyInvalidatesHeapReads : opInvalidatesHeapReads OpApply = True
applyInvalidatesHeapReads = Refl

public export
barrierInvalidatesHeapReads : opInvalidatesHeapReads OpBarrier = True
barrierInvalidatesHeapReads = Refl

public export
holeInvalidationExact : (i : Nat) ->
  (instInvalidatesHeapReads (InstHole HoleRoot)      = False,
   instInvalidatesHeapReads (InstHole (HoleField i)) = False,
   instInvalidatesHeapReads (InstHole HoleTake)      = False,
   instInvalidatesHeapReads (InstHole HoleFill)      = True)
holeInvalidationExact _ = (Refl, Refl, Refl, Refl)

||| Structured region-executing statements invalidate cached heap reads identically
||| to `UOp.Pass.RewritePure.nodeInvalidatesHeapReads`.
public export
structuredRegionsInvalidateHeapReads : (r : RegionId) ->
  (instInvalidatesHeapReads (InstLoop r)           = True,
   instInvalidatesHeapReads (InstArrayBuild 1 r)   = True,
   instInvalidatesHeapReads (InstRange AxisLoop r) = True,
   instInvalidatesHeapReads (InstReduce AcAdd r)   = True)
structuredRegionsInvalidateHeapReads _ = (Refl, Refl, Refl, Refl)

||| Strict builtin resolution never hijacks an unknown non-empty symbol name onto
||| a pure builtin ID; unknown/mismatched `InstExtCall` conservatively invalidates.
public export
resolveBuiltinSymRejectsHijack :
  (resolveBuiltinSym 6 "rust_mutate_heap" = Nothing,
   instInvalidatesHeapReads (InstExtCall 6 "rust_mutate_heap") = True)
resolveBuiltinSymRejectsHijack = (Refl, Refl)

||| Entering an isolated region clears all outer hash-cons scopes, preventing
||| pure nodes inside `RgnLambda`/`RgnMemo`/`RgnUpdateBody` from referencing
||| outer `UOpId`s (`ErrIsolationBreach`).
public export
isolatedRegionClearsOuterScopes : (k : PureKey) -> (st : BuildState) ->
                                  lookupScope k (enterIsolatedRegionState st).scopes = Nothing
isolatedRegionClearsOuterScopes _ (MkBuildState _ _ _ _ _) = Refl

||| Guard-context soundness: no non-guard binder extension (`shiftGuards`) can
||| ever fabricate a guard on index 0 (`Here`), and isolated regions (`gctx = []`)
||| admit zero unguarded divisions.
public export
shiftGuardsNeverContainsZero : (g : GuardKind) -> (gs : GuardCtx) -> Not (Elem (g, 0) (shiftGuards gs))
shiftGuardsNeverContainsZero _ []               _         impossible
shiftGuardsNeverContainsZero g ((_, _) :: rest) (There e) = shiftGuardsNeverContainsZero g rest e

public export
unguardedDivImpossible : (v : Var ctx a) -> Not (Elem (GuardNonZero, varIdx v) [])
unguardedDivImpossible _ _ impossible

public export
extHashConsSound : (s : ExtSym) -> extCanHashCons s = True ->
                   (s.effects = UOp.Effects.pureEff, s.mem = MemNone, s.allocates = False,
                    s.flags.writesRc = False, s.flags.isFork = False)
extHashConsSound (MkExtSym _ _ _ _ eff mem alloc (MkExtFlags isFk _ _ wRc _ _ _)) prf =
  let (pEff, rest1)   = splitAnd prf
      (pMem, rest2)   = splitAnd rest1
      (pAlloc, rest3) = splitAnd rest2
      (pWRc, pFork)   = splitAnd rest3
  in ( canEliminateOnlyPure eff pEff
     , memEqNone mem pMem
     , notTrueFalse alloc pAlloc
     , notTrueFalse wRc pWRc
     , notTrueFalse isFk pFork
     )
  where
    splitAnd : {x, y : Bool} -> (x && y) = True -> (x = True, y = True)
    splitAnd {x = True} p = (Refl, p)
    splitAnd {x = False} p = absurd p

    notTrueFalse : (b : Bool) -> not b = True -> b = False
    notTrueFalse False _ = Refl
    notTrueFalse True  p = absurd p

    memEqNone : (m : MemEffect) -> (m == MemNone) = True -> m = MemNone
    memEqNone MemNone       _ = Refl
    memEqNone MemRead       p = absurd p
    memEqNone MemArgMemRead p = absurd p
    memEqNone MemWrite      p = absurd p

||| Any hash-consable `ExtSym` never invalidates cached heap reads.
public export
extHashConsNeverInvalidates : (s : ExtSym) -> extCanHashCons s = True -> extSymInvalidatesHeapReads s = False
extHashConsNeverInvalidates s prf =
  let (_, pMem, _, pWRc, _) = extHashConsSound s prf
  in rewrite pMem in rewrite pWRc in Refl

public export
paramKeyDisjointRegions : (r1, r2 : RegionId) -> (s1, s2 : Nat) ->
                          Not (r1 = r2) -> Not (MkParamKey r1 s1 = MkParamKey r2 s2)
paramKeyDisjointRegions _ _ _ _ neq Refl = neq Refl

||| Popping a child scope discards every pure node inserted inside that child,
||| guaranteeing sibling switch arms can never leak SSA definitions to each other.
public export
popScopeDiscardsChildBindings : (k : PureKey) -> (u : UOpId) -> (st : ScopedTable) ->
                                popScope (insertScope k u (pushScope st)) = st
popScopeDiscardsChildBindings _ _ _ = Refl

||| Helper: `lookup` on a filtered layer never finds a key whose predicate is False.
lookupFilterHeapReadNone : (k : PureKey) -> isHeapReadKey k = True ->
                           (layer : List (PureKey, UOpId)) ->
                           lookup k (evictLayer layer) = Nothing
lookupFilterHeapReadNone _ _ [] = Refl
lookupFilterHeapReadNone k hk ((k', v) :: rest) with (isHeapReadKey k') proof hkp
  lookupFilterHeapReadNone k hk ((k', v) :: rest) | True = lookupFilterHeapReadNone k hk rest
  lookupFilterHeapReadNone k hk ((k', v) :: rest) | False with (k == k') proof eqkk
    lookupFilterHeapReadNone k hk ((k', v) :: rest) | False | False = lookupFilterHeapReadNone k hk rest
    lookupFilterHeapReadNone k hk ((k', v) :: rest) | False | True =
      void (heapKeyEqFalse k k' hk hkp eqkk)
      where
        heapKeyEqFalse : (a, b : PureKey) -> isHeapReadKey a = True -> isHeapReadKey b = False ->
                         (a == b) = True -> Void
        heapKeyEqFalse (PKField _ _ _ _ _) (PKConst _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKAlu _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKCast _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKWhere _ _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKArrayView _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKExtPure _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKConst _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKAlu _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKCast _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKWhere _ _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKArrayView _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKExtPure _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKConst _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKAlu _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKCast _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKWhere _ _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKArrayView _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKExtPure _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKField _ _ _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKField _ _ _ _ _) (PKTag _) _ hb _ = absurd hb
        heapKeyEqFalse (PKField _ _ _ _ _) (PKArrayIndex _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKTag _) (PKField _ _ _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKTag _) (PKTag _) _ hb _ = absurd hb
        heapKeyEqFalse (PKTag _) (PKArrayIndex _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKField _ _ _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKTag _) _ hb _ = absurd hb
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKArrayIndex _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKConst _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKAlu _ _ _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKCast _ _ _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKWhere _ _ _ _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKArrayView _ _ _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKExtPure _ _ _) _ ha _ _ = absurd ha

||| Machine-checked memory-barrier hash-consing soundness:
||| after `evictHeapReads`, NO heap-reading key (`PKField`, `PKTag`, `PKArrayIndex`)
||| can ever be retrieved from ANY layer of `ScopedTable`.
public export
evictHeapReadsClearsHeapKeys : (k : PureKey) -> isHeapReadKey k = True -> (st : ScopedTable) ->
                               lookupScope k (evictHeapReads st) = Nothing
evictHeapReadsClearsHeapKeys _ _ [] = Refl
evictHeapReadsClearsHeapKeys k hk (layer :: rest) =
  rewrite lookupFilterHeapReadNone k hk layer in evictHeapReadsClearsHeapKeys k hk rest

||| Pure memory-free keys (constants, ALU, casts, where) survive `evictHeapReads`
||| untouched when inserted in the top scope!
public export
evictHeapReadsKeepsMemoryFreeKey : (k : PureKey) -> isHeapReadKey k = False ->
                                   (u : UOpId) -> (st : ScopedTable) ->
                                   evictHeapReads (insertScope k u (pushScope st)) =
                                   insertScope k u (pushScope (evictHeapReads st))
evictHeapReadsKeepsMemoryFreeKey k hk u st = rewrite hk in Refl

||| Any instruction satisfying `instInvalidatesHeapReads ins = True` clears every
||| cached heap-reading key via `applyInvalidation`.
public export
applyInvalidationClearsHeapKeys : (ins : Instruction) -> instInvalidatesHeapReads ins = True ->
                                  (k : PureKey) -> isHeapReadKey k = True -> (st : BuildState) ->
                                  lookupScope k (applyInvalidation ins st).scopes = Nothing
applyInvalidationClearsHeapKeys ins hInv k hk (MkBuildState nn nr ns rs sc) =
  rewrite hInv in evictHeapReadsClearsHeapKeys k hk sc

public export
barrierEvictsHeapReads : (sc : MemScope) -> (k : PureKey) -> isHeapReadKey k = True -> (st : BuildState) ->
                         lookupScope k (applyInvalidation (InstBarrier sc) st).scopes = Nothing
barrierEvictsHeapReads sc = applyInvalidationClearsHeapKeys (InstBarrier sc) Refl

public export
applyEvictsHeapReads : (k : PureKey) -> isHeapReadKey k = True -> (st : BuildState) ->
                       lookupScope k (applyInvalidation InstApply st).scopes = Nothing
applyEvictsHeapReads = applyInvalidationClearsHeapKeys InstApply Refl

public export
holeFillEvictsHeapReads : (k : PureKey) -> isHeapReadKey k = True -> (st : BuildState) ->
                          lookupScope k (applyInvalidation (InstHole HoleFill) st).scopes = Nothing
holeFillEvictsHeapReads = applyInvalidationClearsHeapKeys (InstHole HoleFill) Refl

||| Semantic soundness of `where(true, t, f) = t` on `evalPureTyped`.
public export
whereTrueSound : (env : Env ctx Val) -> (h : Heap) ->
                 (vc : Var ctx TBool) -> (vt, vf : Var ctx a) ->
                 lookupVar env vc = VBool True ->
                 evalPureTyped {tenv} (EWhere a vc vt vf) env h = Right (lookupVar env vt)
whereTrueSound env h vc vt vf eq = rewrite eq in Refl

||| Semantic soundness of `where(false, t, f) = f` on `evalPureTyped`.
public export
whereFalseSound : (env : Env ctx Val) -> (h : Heap) ->
                  (vc : Var ctx TBool) -> (vt, vf : Var ctx a) ->
                  lookupVar env vc = VBool False ->
                  evalPureTyped {tenv} (EWhere a vc vt vf) env h = Right (lookupVar env vf)
whereFalseSound env h vc vt vf eq = rewrite eq in Refl

||| Semantic soundness of dead pure binding elimination before `TReturn (There v)`:
||| discarding an unused pure binding that succeeds yields the identical outcome & heap.
public export
dcePureReturnSound :
  {0 tenv : TypeEnv} -> {0 sigs : List FnSig} -> {0 cenv : ClosEnv} -> {ph : Phase} ->
  {joins, loops : List (List Ty)} -> {ctx : List Ty} -> {0 gctx : GuardCtx} -> {t, retT : Ty} ->
  (fuel : Nat) ->
  (jEnv : JoinEnv tenv sigs cenv ph joins retT) ->
  (lEnv : LoopEnv tenv sigs cenv ph loops retT) ->
  (vEnv : Env ctx Val) -> (h : Heap) ->
  (e : PureExpr tenv ctx gctx t) -> (v : Var ctx retT) -> (val : Val) ->
  evalPureTyped e vEnv h = Right val ->
  evalRegionTyped (S (S fuel)) jEnv lEnv vEnv (SPure e (TReturn (There v))) h =
  evalRegionTyped (S fuel) jEnv lEnv vEnv (TReturn v) h
dcePureReturnSound fuel jEnv lEnv vEnv h e v val ok = rewrite ok in Refl

-- 4. Perceus Heap-Conservation & Linear Capability Proofs Over `UOp.Eval`

lookupSetAssocSame : (a : Addr) -> (v : valT) -> (xs : List (Addr, valT)) ->
                     lookup a (setAssoc a v xs) = Just v
lookupSetAssocSame a v [] = rewrite eqNatRefl a in Refl
  where
    eqNatRefl : (n : Nat) -> (n == n) = True
    eqNatRefl Z = Refl
    eqNatRefl (S k) = eqNatRefl k
lookupSetAssocSame a v ((k, u) :: rest) with (a == k) proof eqak
  lookupSetAssocSame a v ((k, u) :: rest) | True = rewrite eqNatRefl a in Refl
    where
      eqNatRefl : (n : Nat) -> (n == n) = True
      eqNatRefl Z = Refl
      eqNatRefl (S m) = eqNatRefl m
  lookupSetAssocSame a v ((k, u) :: rest) | False =
    rewrite eqak in lookupSetAssocSame a v rest

||| `swapSlot` performs 0 allocations, 0 frees, and 0 RC ops on any valid swap.
public export
swapPreservesHeapCounters :
  (h : Heap) -> (a : Addr) -> (i, k : Nat) -> (h' : Heap) ->
  swapSlot h a i k = Right h' ->
  (h'.liveAllocCount = h.liveAllocCount,
   h'.allocsMade     = h.allocsMade,
   h'.rcOpsCount     = h.rcOpsCount)
swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq with (lookup a as)
  swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Nothing = absurd eq
  swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just ArrDead = absurd eq
  swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) with (i == k)
    swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | True with (listGet i slots)
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | True | Nothing = absurd eq
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | True | Just SlotVacated = absurd eq
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | True | Just (SlotVal _) =
        case eq of Refl => (Refl, Refl, Refl)
    swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False with (listGet i slots)
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Nothing with (listGet k slots)
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Nothing | Nothing = absurd eq
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Nothing | Just SlotVacated = absurd eq
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Nothing | Just (SlotVal _) = absurd eq
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just SlotVacated = absurd eq
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) with (listGet k slots)
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Nothing = absurd eq
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just SlotVacated = absurd eq
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) with (listSet i (SlotVal vk) slots)
          swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Nothing = absurd eq
          swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Just s1 with (listSet k (SlotVal vi) s1)
            swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Just s1 | Nothing = absurd eq
            swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Just s1 | Just slots' =
              case eq of Refl => (Refl, Refl, Refl)

||| Self-swap `swapSlot h a i i` on any live non-vacated slot is a pure identity on `Heap`.
public export
selfSwapIsIdentity :
  (h : Heap) -> (a : Addr) -> (i : Nat) -> (h' : Heap) ->
  swapSlot h a i i = Right h' -> h' = h
selfSwapIsIdentity h a i h' eq with (lookup a h.arrays)
  selfSwapIsIdentity h a i h' eq | Nothing = absurd eq
  selfSwapIsIdentity h a i h' eq | Just ArrDead = absurd eq
  selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) with (i == i) proof eqii
    selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) | True with (listGet i slots)
      selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) | True | Nothing = absurd eq
      selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) | True | Just SlotVacated = absurd eq
      selfSwapIsIdentity h a i h Refl | Just (ArrLive rc slots) | True | Just (SlotVal _) = Refl
    selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) | False =
      void (eqReflFalse i eqii)
      where
        eqReflFalse : (n : Nat) -> (n == n) = False -> Void
        eqReflFalse Z p = absurd p
        eqReflFalse (S m) p = eqReflFalse m p

-- Universal list-slot involution lemmas for `doubleSwapIsIdentity`

mapConsJust : (x : a) -> (my : Maybe (List a)) -> (zs : List a) ->
              map (x ::) my = Just zs ->
              (ys : List a ** (my = Just ys, zs = x :: ys))
mapConsJust _ Nothing  _ prf = absurd prf
mapConsJust _ (Just ys) _ Refl = (ys ** (Refl, Refl))

eqNatSymBool : (i, k : Nat) -> (i == k) = (k == i)
eqNatSymBool Z Z = Refl
eqNatSymBool Z (S _) = Refl
eqNatSymBool (S _) Z = Refl
eqNatSymBool (S i) (S k) = eqNatSymBool i k

listGetSetSame : (i : Nat) -> (v : a) -> (xs, ys : List a) ->
                 listSet i v xs = Just ys -> listGet i ys = Just v
listGetSetSame _ _ [] _ prf = absurd prf
listGetSetSame Z _ (_ :: _) _ Refl = Refl
listGetSetSame (S i) v (x :: xs) ys prf =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v xs) ys prf
  in rewrite eq2 in listGetSetSame i v xs ys' eq1

listGetSetOther : (i, k : Nat) -> (i == k) = False -> (v : a) -> (xs, ys : List a) ->
                  listSet i v xs = Just ys -> listGet k ys = listGet k xs
listGetSetOther _ _ _ _ [] _ prf = absurd prf
listGetSetOther Z Z neq _ (_ :: _) _ _ = absurd neq
listGetSetOther Z (S k) _ _ (_ :: _) _ Refl = Refl
listGetSetOther (S i) Z _ v (x :: xs) ys prf =
  let (_ ** (_, eq2)) = mapConsJust x (listSet i v xs) ys prf
  in rewrite eq2 in Refl
listGetSetOther (S i) (S k) neq v (x :: xs) ys prf =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v xs) ys prf
  in rewrite eq2 in listGetSetOther i k neq v xs ys' eq1

listSetOwn : (i : Nat) -> (v : a) -> (xs : List a) ->
             listGet i xs = Just v -> listSet i v xs = Just xs
listSetOwn _ _ [] prf = absurd prf
listSetOwn Z v (x :: xs) prf = case prf of Refl => Refl
listSetOwn (S i) v (x :: xs) prf =
  rewrite listSetOwn i v xs prf in Refl

listSetSetSame : (i : Nat) -> (v1, v2 : a) -> (xs, ys : List a) ->
                 listSet i v1 xs = Just ys -> listSet i v2 ys = listSet i v2 xs
listSetSetSame _ _ _ [] _ prf = absurd prf
listSetSetSame Z _ _ (_ :: _) _ Refl = Refl
listSetSetSame (S i) v1 v2 (x :: xs) ys prf =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v1 xs) ys prf
  in rewrite eq2 in rewrite listSetSetSame i v1 v2 xs ys' eq1 in Refl

listSetSetComm : (i, k : Nat) -> (i == k) = False -> (v1, v2 : a) -> (xs, ys, zs : List a) ->
                 listSet i v1 xs = Just ys -> listSet k v2 ys = Just zs ->
                 (ys' : List a ** (listSet k v2 xs = Just ys', listSet i v1 ys' = Just zs))
listSetSetComm _ _ _ _ _ [] _ _ p1 _ = absurd p1
listSetSetComm Z Z neq _ _ (_ :: _) _ _ _ _ = absurd neq
listSetSetComm Z (S k) _ v1 v2 (x :: xs) (v1 :: xs) zs Refl p2 =
  let (t ** (eq1, eq2)) = mapConsJust v1 (listSet k v2 xs) zs p2
  in (x :: t ** (rewrite eq1 in Refl, rewrite eq2 in Refl))
listSetSetComm (S i) Z _ v1 v2 (x :: xs) ys zs p1 p2 =
  let (t ** (eq1, eq2)) = mapConsJust x (listSet i v1 xs) ys p1
  in case eq2 of
       Refl => case p2 of
         Refl => (v2 :: xs ** (Refl, rewrite eq1 in Refl))
listSetSetComm (S i) (S k) neq v1 v2 (x :: xs) ys zs p1 p2 =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v1 xs) ys p1
  in case eq2 of
       Refl =>
         let (zs' ** (eq3, eq4)) = mapConsJust x (listSet k v2 ys') zs p2
             (mid ** (eq5, eq6)) = listSetSetComm i k neq v1 v2 xs ys' zs' eq1 eq3
         in (x :: mid ** (rewrite eq5 in Refl, rewrite eq6 in rewrite eq4 in Refl))

swapSlotsInvolution : (i, k : Nat) -> (i == k) = False -> (vi, vk : a) ->
                      (slots, s1, s2 : List a) ->
                      listGet i slots = Just vi -> listGet k slots = Just vk ->
                      listSet i vk slots = Just s1 -> listSet k vi s1 = Just s2 ->
                      (listGet i s2 = Just vk,
                       listGet k s2 = Just vi,
                       (t1 : List a ** (listSet i vi s2 = Just t1, listSet k vk t1 = Just slots)))
swapSlotsInvolution i k neq vi vk slots s1 s2 getI getK setI setK =
  let (t1 ** (setKOrig, setIT1)) = listSetSetComm i k neq vk vi slots s1 s2 setI setK
  in let neqRev : ((k == i) = False)
         neqRev = rewrite eqNatSymBool k i in neq
         getIS1 : (listGet i s1 = Just vk)
         getIS1 = listGetSetSame i vk slots s1 setI
         getIS2 : (listGet i s2 = Just vk)
         getIS2 = rewrite listGetSetOther k i neqRev vi s1 s2 setK in getIS1
         getKS2 : (listGet k s2 = Just vi)
         getKS2 = listGetSetSame k vi s1 s2 setK
         getIT1 : (listGet i t1 = Just vi)
         getIT1 = rewrite listGetSetOther k i neqRev vi slots t1 setKOrig in getI
         setIS2 : (listSet i vi s2 = Just t1)
         setIS2 = rewrite listSetSetSame i vk vi t1 s2 setIT1 in listSetOwn i vi t1 getIT1
         setKT1 : (listSet k vk t1 = Just slots)
         setKT1 = rewrite listSetSetSame k vi vk slots t1 setKOrig in listSetOwn k vk slots getK
     in (getIS2, getKS2, (t1 ** (setIS2, setKT1)))

||| Universal double-swap involution theorem: swapping indices `(i, k)` twice on
||| any live array restores the exact array state with 0 allocs and 0 RC ops.
public export
doubleSwapIsIdentity :
  (h : Heap) -> (a : Addr) -> (i, k : Nat) -> (h1, h2 : Heap) ->
  swapSlot h a i k = Right h1 ->
  swapSlot h1 a i k = Right h2 ->
  lookup a h2.arrays = lookup a h.arrays
doubleSwapIsIdentity (MkHeap na cs as hs ms fr tr live made rcOps) a i k h1 h2 eq1 eq2
    with (lookup a as) proof lkA
  _ | Nothing = absurd eq1
  _ | Just ArrDead = absurd eq1
  _ | Just (ArrLive rc slots) with (i == k) proof eqik
    _ | True with (listGet i slots) proof getIT
      _ | Nothing = absurd eq1
      _ | Just SlotVacated = absurd eq1
      _ | Just (SlotVal _) =
        case eq1 of
          Refl =>
            let step2 : (swapSlot (MkHeap na cs as hs ms fr tr live made rcOps) a i k = Right (MkHeap na cs as hs ms fr tr live made rcOps))
                step2 = rewrite lkA in rewrite eqik in rewrite getIT in Refl
                h2Eq : (h2 = MkHeap na cs as hs ms fr tr live made rcOps)
                h2Eq = case trans (sym eq2) step2 of Refl => Refl
            in rewrite h2Eq in lkA
    _ | False with (listGet i slots) proof getI
      _ | Nothing with (listGet k slots)
        _ | Nothing = absurd eq1
        _ | Just SlotVacated = absurd eq1
        _ | Just (SlotVal _) = absurd eq1
      _ | Just SlotVacated = absurd eq1
      _ | Just (SlotVal vi) with (listGet k slots) proof getK
        _ | Nothing = absurd eq1
        _ | Just SlotVacated = absurd eq1
        _ | Just (SlotVal vk) with (listSet i (SlotVal vk) slots) proof setI
          _ | Nothing = absurd eq1
          _ | Just s1 with (listSet k (SlotVal vi) s1) proof setK
            _ | Nothing = absurd eq1
            _ | Just s2 =
              case eq1 of
                Refl =>
                  let (getIS2, getKS2, (t1 ** (setIS2, setKT1))) =
                        swapSlotsInvolution i k eqik (SlotVal vi) (SlotVal vk) slots s1 s2 getI getK setI setK
                  in let lk1 : (lookup a (setAssoc a (ArrLive rc s2) as) = Just (ArrLive rc s2))
                         lk1 = lookupSetAssocSame a (ArrLive rc s2) as
                         step2 : (swapSlot (MkHeap na cs (setAssoc a (ArrLive rc s2) as) hs ms fr tr live made rcOps) a i k
                                    = Right (MkHeap na cs (setAssoc a (ArrLive rc slots) (setAssoc a (ArrLive rc s2) as)) hs ms fr tr live made rcOps))
                         step2 = rewrite lk1 in rewrite eqik in rewrite getIS2 in rewrite getKS2 in rewrite setIS2 in rewrite setKT1 in Refl
                         h2Eq : (h2 = MkHeap na cs (setAssoc a (ArrLive rc slots) (setAssoc a (ArrLive rc s2) as)) hs ms fr tr live made rcOps)
                         h2Eq = case trans (sym eq2) step2 of Refl => Refl
                     in rewrite h2Eq in
                        rewrite lookupSetAssocSame a (ArrLive rc slots) (setAssoc a (ArrLive rc s2) as) in
                        Refl

||| `exchangeSlot` performs 0 allocations, 0 hidden releases, and 0 RC ops.
public export
exchangePreservesHeapCounters :
  (h : Heap) -> (a : Addr) -> (idx : Nat) -> (newVal, oldVal : Val) -> (h' : Heap) ->
  exchangeSlot h a idx newVal = Right (oldVal, h') ->
  (h'.liveAllocCount = h.liveAllocCount,
   h'.allocsMade     = h.allocsMade,
   h'.rcOpsCount     = h.rcOpsCount)
exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq with (lookup a as)
  exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Nothing = absurd eq
  exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just ArrDead = absurd eq
  exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) with (listGet idx slots)
    exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Nothing = absurd eq
    exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Just SlotVacated = absurd eq
    exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Just (SlotVal _) with (listSet idx (SlotVal nv) slots)
      exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Just (SlotVal _) | Nothing = absurd eq
      exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Just (SlotVal _) | Just slots' =
        case eq of Refl => (Refl, Refl, Refl)

||| Perceus `resetCell` on a unique cell (`rc == 1`) mints `VToken (Just a)`
||| with 0 allocations, 0 frees, and 0 RC ops.
public export
resetUniqueMintsTokenZeroAlloc :
  (h : Heap) -> (a : Addr) -> (sid, cid : Nat) -> (fs : List Val) ->
  lookup a h.cells = Just (CellLive 1 sid cid fs) ->
  (h' : Heap ** (resetCell (VCell a) h = Right (VToken (Just a), h'),
                 h'.liveAllocCount = h.liveAllocCount,
                 h'.allocsMade     = h.allocsMade,
                 h'.rcOpsCount     = h.rcOpsCount))
resetUniqueMintsTokenZeroAlloc (MkHeap na cs as hs ms fr tr live made rcOps) a sid cid fs prf =
  (_ ** (rewrite prf in Refl, Refl, Refl, Refl))

||| Perceus `resetCell` on a shared cell (`rc >= 2`) decrements `rc` by 1,
||| preserves `liveAllocCount`, does 0 allocations, and yields `VToken Nothing`.
public export
resetSharedDecrementsAndMintsNull :
  (h : Heap) -> (a : Addr) -> (k, sid, cid : Nat) -> (fs : List Val) ->
  lookup a h.cells = Just (CellLive (S (S k)) sid cid fs) ->
  (h' : Heap ** (resetCell (VCell a) h = Right (VToken Nothing, h'),
                 h'.liveAllocCount = h.liveAllocCount,
                 h'.allocsMade     = h.allocsMade,
                 h'.rcOpsCount     = S h.rcOpsCount))
resetSharedDecrementsAndMintsNull (MkHeap na cs as hs ms fr tr live made rcOps) a k sid cid fs prf =
  (_ ** (rewrite prf in Refl, Refl, Refl, Refl))

||| `reuseCell` on a valid `CellToken` overwrites the cell in place with
||| strictly 0 new allocations, invariant `liveAllocCount`, and 0 RC ops.
public export
reuseTokenZeroAlloc :
  (h : Heap) -> (a : Addr) -> (s0, c0, sid, cid : Nat) -> (f0, fs : List Val) ->
  lookup a h.cells = Just (CellToken s0 c0 f0) ->
  (h' : Heap ** (reuseCell (VToken (Just a)) sid cid fs h = Right (VCell a, h'),
                 h'.liveAllocCount = h.liveAllocCount,
                 h'.allocsMade     = h.allocsMade,
                 h'.rcOpsCount     = h.rcOpsCount))
reuseTokenZeroAlloc (MkHeap na cs as hs ms fr tr live made rcOps) a s0 c0 sid cid f0 fs prf =
  (_ ** (rewrite prf in Refl, Refl, Refl, Refl))

||| End-to-end Perceus FBIP zero-allocation in-place update theorem:
||| `resetCell` followed by `reuseCell` on any unique (`rc == 1`) heap cell
||| overwrites the exact same cell address `a` with 0 new allocations, invariant
||| `liveAllocCount`, 0 RC ops, and the new constructor live at `a`.
public export
resetThenReuseZeroAlloc :
  (h : Heap) -> (a : Addr) -> (s0, c0, s1, c1 : Nat) -> (f0, f1 : List Val) ->
  lookup a h.cells = Just (CellLive 1 s0 c0 f0) ->
  (h1 : Heap ** (h2 : Heap **
    (resetCell (VCell a) h = Right (VToken (Just a), h1),
     reuseCell (VToken (Just a)) s1 c1 f1 h1 = Right (VCell a, h2),
     lookup a h2.cells = Just (CellLive 1 s1 c1 f1),
     h2.liveAllocCount = h.liveAllocCount,
     h2.allocsMade     = h.allocsMade,
     h2.rcOpsCount     = h.rcOpsCount)))
resetThenReuseZeroAlloc (MkHeap na cs as hs ms fr tr live made rcOps) a s0 c0 s1 c1 f0 f1 prf =
  let lk1 : (lookup a (setAssoc a (CellToken s0 c0 f0) cs) = Just (CellToken s0 c0 f0))
      lk1 = lookupSetAssocSame a (CellToken s0 c0 f0) cs
      lk2 : (lookup a (setAssoc a (CellLive 1 s1 c1 f1) (setAssoc a (CellToken s0 c0 f0) cs)) = Just (CellLive 1 s1 c1 f1))
      lk2 = lookupSetAssocSame a (CellLive 1 s1 c1 f1) (setAssoc a (CellToken s0 c0 f0) cs)
  in (_ ** (_ ** (rewrite prf in Refl, rewrite lk1 in Refl, lk2, Refl, Refl, Refl)))

||| Filling an empty TRMC hole once and immediately taking it yields the exact
||| written value, and double-filling or premature taking fails deterministically.
public export
holeFillThenTakeExact :
  (h : Heap) -> (a : Addr) -> (v : Val) ->
  lookup a h.holes = Just HoleEmpty ->
  (h1 : Heap ** (fillHole a v h = Right h1,
                 (h2 : Heap ** takeHole a h1 = Right (v, h2))))
holeFillThenTakeExact (MkHeap na cs as hs ms fr tr live made rcOps) a v prf =
  let lk : (lookup a (setAssoc a (HoleFilled v) hs) = Just (HoleFilled v))
      lk = lookupSetAssocSame a (HoleFilled v) hs
  in (_ ** (rewrite prf in Refl, (_ ** rewrite lk in Refl)))

public export
holePrematureTakeFaults :
  (h : Heap) -> (a : Addr) ->
  lookup a h.holes = Just HoleEmpty ->
  takeHole a h = Left (FaultPrematureHoleRead a)
holePrematureTakeFaults h a prf = rewrite prf in Refl

public export
holeDoubleFillFaults :
  (h : Heap) -> (a : Addr) -> (v0, v : Val) ->
  lookup a h.holes = Just (HoleFilled v0) ->
  fillHole a v h = Left (FaultDoubleHoleFill a)
holeDoubleFillFaults h a v0 v prf = rewrite prf in Refl

-- 5. General Niche Layout Round-Trip Proofs & Count-Free Sentinels

andFalseR : (b : Bool) -> (b && False) = False
andFalseR False = Refl
andFalseR True  = Refl

lteFalseImpliesLtFalse : (a, b : Nat) -> (a >= b) = False -> ((a >= b) && c) = False
lteFalseImpliesLtFalse _ _ p = rewrite p in Refl

||| General theorem: any payload word below `firstNiche` decodes to `untagged`.
public export
nichePayloadBelowUntagged :
  (untagged, firstNiche, nicheCount, word : Nat) ->
  (word >= firstNiche) = False ->
  decodeNicheWord untagged firstNiche nicheCount word = untagged
nichePayloadBelowUntagged untagged firstNiche nicheCount word h =
  rewrite h in Refl

||| General theorem: any payload word at or above `firstNiche + nicheCount` decodes to `untagged`.
public export
nichePayloadAboveUntagged :
  (untagged, firstNiche, nicheCount, word : Nat) ->
  (word < firstNiche + nicheCount) = False ->
  decodeNicheWord untagged firstNiche nicheCount word = untagged
nichePayloadAboveUntagged untagged firstNiche nicheCount word h =
  rewrite h in rewrite andFalseR (word >= firstNiche) in Refl

plusMinusLeft : (a, b : Nat) -> minus (a + b) a = b
plusMinusLeft Z     b = minusZeroRight b
plusMinusLeft (S a) b = plusMinusLeft a b

gtePlusLeft : (a, b : Nat) -> ((a + b) >= a) = True
gtePlusLeft Z     Z     = Refl
gtePlusLeft Z     (S _) = Refl
gtePlusLeft (S a) b     = gtePlusLeft a b

ltPlusLeft : (a, b, c : Nat) -> (b < c) = True -> ((a + b) < (a + c)) = True
ltPlusLeft Z     _ _ h = h
ltPlusLeft (S a) b c h = ltPlusLeft a b c h

||| General niche round-trip for every atom constructor below `untagged`:
||| encoding `ctor < untagged` into `firstNiche + ctor` and decoding recovers `ctor`.
public export
nicheAtomBelowRoundtrip :
  (untagged, firstNiche, nicheCount, ctor : Nat) ->
  (ctor < untagged) = True ->
  (ctor < nicheCount) = True ->
  decodeNicheWord untagged firstNiche nicheCount (firstNiche + ctor) = ctor
nicheAtomBelowRoundtrip untagged firstNiche nicheCount ctor hLtU hLtN =
  rewrite gtePlusLeft firstNiche ctor in
  rewrite ltPlusLeft firstNiche ctor nicheCount hLtN in
  rewrite plusMinusLeft firstNiche ctor in
  rewrite hLtU in Refl

||| General niche round-trip for every atom constructor above `untagged`:
||| encoding `S c` (with `c >= untagged`) into `firstNiche + c` and decoding recovers `S c`.
public export
nicheAtomAboveRoundtrip :
  (untagged, firstNiche, nicheCount, c : Nat) ->
  (c < untagged) = False ->
  (c < nicheCount) = True ->
  decodeNicheWord untagged firstNiche nicheCount (firstNiche + c) = S c
nicheAtomAboveRoundtrip untagged firstNiche nicheCount c hGeU hLtN =
  rewrite gtePlusLeft firstNiche c in
  rewrite ltPlusLeft firstNiche c nicheCount hLtN in
  rewrite plusMinusLeft firstNiche c in
  rewrite hGeU in Refl

public export
nicheZeroUncounted : wordHoldsHeapCell 0 = False
nicheZeroUncounted = Refl

public export
nicheOneUncounted : wordHoldsHeapCell 1 = False
nicheOneUncounted = Refl

evenDoubleOddFalse : (k : Nat) -> isEvenNat (S (k + k)) = False
evenDoubleOddFalse Z = Refl
evenDoubleOddFalse (S k) = rewrite sym (plusSuccRightSucc k k) in evenDoubleOddFalse k

public export
oddSmallBigUncounted : (k : Nat) -> wordHoldsHeapCell (S (k + k)) = False
oddSmallBigUncounted Z = Refl
oddSmallBigUncounted (S k) = rewrite sym (plusSuccRightSucc k k) in evenDoubleOddFalse k

public export
staticCountUncounted : (sat : Nat) -> headerIsCounted 0 sat = False
staticCountUncounted _ = Refl

public export
saturatedCountUncounted : (sat : Nat) -> headerIsCounted sat sat = False
saturatedCountUncounted Z = Refl
saturatedCountUncounted (S k) =
  rewrite ltIrrefl (S k) in rewrite andFalseR (S k > 0) in Refl
  where
    ltIrrefl : (n : Nat) -> (n < n) = False
    ltIrrefl Z = Refl
    ltIrrefl (S m) = ltIrrefl m

-- 6. Binary `.uir` Wire Codec Bijection Proofs

public export
wireByteRoundtrip : (b : Bits8) -> (rest : List Bits8) ->
                    decodeByte (encodeByte b ++ rest) = Right (b, rest)
wireByteRoundtrip _ _ = Refl

public export
wireBoolRoundtrip : (b : Bool) -> (rest : List Bits8) ->
                    decodeBool (encodeBool b ++ rest) = Right (b, rest)
wireBoolRoundtrip False _ = Refl
wireBoolRoundtrip True  _ = Refl

public export
wireWidthRoundtrip : (w : Width) -> widthFromCode (widthCode w) = Just w
wireWidthRoundtrip W8  = Refl
wireWidthRoundtrip W16 = Refl
wireWidthRoundtrip W32 = Refl
wireWidthRoundtrip W64 = Refl

public export
wireSignedRoundtrip : (s : Signedness) -> signedFromCode (signedCode s) = Just s
wireSignedRoundtrip Signed   = Refl
wireSignedRoundtrip Unsigned = Refl

public export
wireOwnershipRoundtrip : (m : OwnershipMode) -> ownershipFromCode (ownershipCode m) = Just m
wireOwnershipRoundtrip Borrow = Refl
wireOwnershipRoundtrip Owned  = Refl
wireOwnershipRoundtrip Unique = Refl

public export
wirePacked4Roundtrip : (k : Packed4Kind) -> packed4FromCode (packed4Code k) = Just k
wirePacked4Roundtrip P4E2M1 = Refl
wirePacked4Roundtrip P4S4   = Refl
wirePacked4Roundtrip P4U4   = Refl

public export
wireAluRoundtrip : (a : AluOp) -> (rest : List Bits8) -> decodeAluOp (encodeAluOp a ++ rest) = Right (a, rest)
wireAluRoundtrip AluNeg       _ = Refl
wireAluRoundtrip AluBitNot    _ = Refl
wireAluRoundtrip AluNot       _ = Refl
wireAluRoundtrip AluFNeg      _ = Refl
wireAluRoundtrip AluSqrt      _ = Refl
wireAluRoundtrip AluSin       _ = Refl
wireAluRoundtrip AluCos       _ = Refl
wireAluRoundtrip AluTan       _ = Refl
wireAluRoundtrip AluASin      _ = Refl
wireAluRoundtrip AluACos      _ = Refl
wireAluRoundtrip AluATan      _ = Refl
wireAluRoundtrip AluExp       _ = Refl
wireAluRoundtrip AluLog       _ = Refl
wireAluRoundtrip AluFloor     _ = Refl
wireAluRoundtrip AluCeil      _ = Refl
wireAluRoundtrip AluRecip     _ = Refl
wireAluRoundtrip AluPopcnt    _ = Refl
wireAluRoundtrip AluClz       _ = Refl
wireAluRoundtrip AluCtz       _ = Refl
wireAluRoundtrip AluBswap     _ = Refl
wireAluRoundtrip AluExp2      _ = Refl
wireAluRoundtrip AluLog2      _ = Refl
wireAluRoundtrip AluRsqrt     _ = Refl
wireAluRoundtrip AluSplat     _ = Refl
wireAluRoundtrip AluAdd       _ = Refl
wireAluRoundtrip AluSub       _ = Refl
wireAluRoundtrip AluMul       _ = Refl
wireAluRoundtrip AluUDiv      _ = Refl
wireAluRoundtrip AluURem      _ = Refl
wireAluRoundtrip AluEuclidDiv _ = Refl
wireAluRoundtrip AluEuclidMod _ = Refl
wireAluRoundtrip AluFAdd      _ = Refl
wireAluRoundtrip AluFSub      _ = Refl
wireAluRoundtrip AluFMul      _ = Refl
wireAluRoundtrip AluFDiv      _ = Refl
wireAluRoundtrip AluFPow      _ = Refl
wireAluRoundtrip AluAnd       _ = Refl
wireAluRoundtrip AluOr        _ = Refl
wireAluRoundtrip AluXor       _ = Refl
wireAluRoundtrip AluShlS      _ = Refl
wireAluRoundtrip AluShlU      _ = Refl
wireAluRoundtrip AluShrS      _ = Refl
wireAluRoundtrip AluShrU      _ = Refl
wireAluRoundtrip AluEq        _ = Refl
wireAluRoundtrip AluNe        _ = Refl
wireAluRoundtrip AluSLt       _ = Refl
wireAluRoundtrip AluSLe       _ = Refl
wireAluRoundtrip AluULt       _ = Refl
wireAluRoundtrip AluULe       _ = Refl
wireAluRoundtrip AluFEq       _ = Refl
wireAluRoundtrip AluFNe       _ = Refl
wireAluRoundtrip AluFLt       _ = Refl
wireAluRoundtrip AluFLe       _ = Refl
wireAluRoundtrip AluMin       _ = Refl
wireAluRoundtrip AluMax       _ = Refl
wireAluRoundtrip AluRotl      _ = Refl
wireAluRoundtrip AluMulHi     _ = Refl
wireAluRoundtrip AluLut4      _ = Refl
wireAluRoundtrip AluExtract   _ = Refl
wireAluRoundtrip AluZipLo     _ = Refl
wireAluRoundtrip AluZipHi     _ = Refl
wireAluRoundtrip AluFma       _ = Refl
wireAluRoundtrip (AluLop3 _)  _ = Refl
wireAluRoundtrip AluPrmt      _ = Refl
wireAluRoundtrip AluInsert    _ = Refl

public export
wireCastRoundtrip : (c : CastOp) -> castOpFromCode (castOpCode c) = Just c
wireCastRoundtrip CastZExt      = Refl
wireCastRoundtrip CastSExt      = Refl
wireCastRoundtrip CastTrunc     = Refl
wireCastRoundtrip CastSIToFP    = Refl
wireCastRoundtrip CastUIToFP    = Refl
wireCastRoundtrip CastFPToSI    = Refl
wireCastRoundtrip CastFPToUI    = Refl
wireCastRoundtrip CastBitcast   = Refl
wireCastRoundtrip CastNumWiden  = Refl
wireCastRoundtrip CastNumNarrow = Refl

public export
wireGuardRoundtrip : (g : GuardKind) -> guardKindFromCode (guardKindCode g) = Just g
wireGuardRoundtrip GuardNonZero     = Refl
wireGuardRoundtrip GuardInBounds    = Refl
wireGuardRoundtrip GuardInRange     = Refl
wireGuardRoundtrip GuardNonEmpty    = Refl
wireGuardRoundtrip GuardFinite      = Refl
wireGuardRoundtrip GuardFitsByte    = Refl
wireGuardRoundtrip GuardHoldsString = Refl
wireGuardRoundtrip GuardDistinctBuf = Refl

public export
wireCrashRoundtrip : (c : CrashCause) -> crashCauseFromCode (crashCauseCode c) = Just c
wireCrashRoundtrip CrashDivisionByZero         = Refl
wireCrashRoundtrip CrashIndexOutOfBounds       = Refl
wireCrashRoundtrip CrashStringIndexOutOfRange  = Refl
wireCrashRoundtrip CrashHeadOfEmptyString      = Refl
wireCrashRoundtrip CrashTailOfEmptyString      = Refl
wireCrashRoundtrip CrashByteRangeOutsideBuffer = Refl
wireCrashRoundtrip CrashNonFiniteCast          = Refl
wireCrashRoundtrip CrashNotAString             = Refl
wireCrashRoundtrip CrashNoClauseMatched        = Refl
wireCrashRoundtrip CrashSuspensionForcedItself = Refl
wireCrashRoundtrip CrashExitStatusOutOfRange   = Refl
wireCrashRoundtrip CrashPremiseFalse           = Refl
wireCrashRoundtrip CrashUserMessage            = Refl

public export
wireMemoRoundtrip : (m : MemoMode) -> memoModeFromCode (memoModeCode m) = Just m
wireMemoRoundtrip MemoShared  = Refl
wireMemoRoundtrip MemoConsume = Refl

public export
wireAxisRoundtrip : (a : AxisKind) -> axisKindFromCode (axisKindCode a) = Just a
wireAxisRoundtrip AxisLoop   = Refl
wireAxisRoundtrip AxisUnroll = Refl
wireAxisRoundtrip AxisUpcast = Refl
wireAxisRoundtrip AxisThread = Refl
wireAxisRoundtrip AxisGlobal = Refl
wireAxisRoundtrip AxisLocal  = Refl
wireAxisRoundtrip AxisWarp   = Refl
wireAxisRoundtrip AxisTensor = Refl

public export
wireAcOpRoundtrip : (a : AcOp) -> acOpFromCode (acOpCode a) = Just a
wireAcOpRoundtrip AcAdd = Refl
wireAcOpRoundtrip AcMul = Refl
wireAcOpRoundtrip AcMin = Refl
wireAcOpRoundtrip AcMax = Refl
wireAcOpRoundtrip AcAnd = Refl
wireAcOpRoundtrip AcOr  = Refl
wireAcOpRoundtrip AcXor = Refl

public export
wireAllocRoundtrip : (a : AllocKind) -> allocKindFromCode (allocKindCode a) = Just a
wireAllocRoundtrip AllocHeapUncounted = Refl
wireAllocRoundtrip AllocHeapObject    = Refl
wireAllocRoundtrip AllocBuffer        = Refl
wireAllocRoundtrip AllocIORef         = Refl
wireAllocRoundtrip AllocIOArray       = Refl
wireAllocRoundtrip AllocArena         = Refl
wireAllocRoundtrip AllocLocal         = Refl
wireAllocRoundtrip AllocShared        = Refl
wireAllocRoundtrip AllocPeer          = Refl

public export
wireMmaShapeRoundtrip : (s : MmaShape) -> mmaShapeFromCode (mmaShapeCode s) = Just s
wireMmaShapeRoundtrip Mma8x8x8   = Refl
wireMmaShapeRoundtrip Mma16x8x16 = Refl
wireMmaShapeRoundtrip Mma16x8x64 = Refl
wireMmaShapeRoundtrip Mma32x32   = Refl
wireMmaShapeRoundtrip Mma256x256 = Refl

public export
wireMmaDTypeRoundtrip : (d : MmaDType) -> mmaDTypeFromCode (mmaDTypeCode d) = Just d
wireMmaDTypeRoundtrip MmaF16F32    = Refl
wireMmaDTypeRoundtrip MmaBF16F32   = Refl
wireMmaDTypeRoundtrip MmaF32       = Refl
wireMmaDTypeRoundtrip MmaF8E4M3F32 = Refl
wireMmaDTypeRoundtrip MmaMxf4F32   = Refl
wireMmaDTypeRoundtrip MmaS8S32     = Refl

public export
wireShuffleRoundtrip : (m : ShuffleMode) -> shuffleModeFromCode (shuffleModeCode m) = Just m
wireShuffleRoundtrip ShflXor       = Refl
wireShuffleRoundtrip ShflDown      = Refl
wireShuffleRoundtrip ShflUp        = Refl
wireShuffleRoundtrip ShflIdx       = Refl
wireShuffleRoundtrip ShflBroadcast = Refl

public export
wireAsyncCopyRoundtrip : (k : AsyncCopyKind) -> asyncCopyKindFromCode (asyncCopyKindCode k) = Just k
wireAsyncCopyRoundtrip CopyGlobalToShared = Refl
wireAsyncCopyRoundtrip CopyTma2D          = Refl
wireAsyncCopyRoundtrip CopyVmemDma        = Refl
wireAsyncCopyRoundtrip CopyIciSend        = Refl
wireAsyncCopyRoundtrip CopyPeerStore      = Refl

public export
wireCacheHintRoundtrip : (c : CacheHint) -> cacheHintFromCode (cacheHintCode c) = Just c
wireCacheHintRoundtrip CacheDefault   = Refl
wireCacheHintRoundtrip CacheStreaming = Refl
wireCacheHintRoundtrip CachePersist   = Refl

public export
wireMemScopeRoundtrip : (s : MemScope) -> memScopeFromCode (memScopeCode s) = Just s
wireMemScopeRoundtrip ScopeThread = Refl
wireMemScopeRoundtrip ScopeWarp   = Refl
wireMemScopeRoundtrip ScopeCta    = Refl
wireMemScopeRoundtrip ScopeDevice = Refl
wireMemScopeRoundtrip ScopeSystem = Refl

public export
wireLoadRoundtrip : (l : LoadMode) -> loadModeFromCode (loadModeCode l) = Just l
wireLoadRoundtrip LoadBorrow         = Refl
wireLoadRoundtrip LoadMaybeCell      = Refl
wireLoadRoundtrip LoadUnalignedBytes = Refl

public export
wireStoreRoundtrip : (s : StoreMode) -> storeModeFromCode (storeModeCode s) = Just s
wireStoreRoundtrip StoreRaw            = Refl
wireStoreRoundtrip StoreUnalignedBytes = Refl

public export
wireDropRoundtrip : (d : DropKind) -> dropKindFromCode (dropKindCode d) = Just d
wireDropRoundtrip DropFull       = Refl
wireDropRoundtrip DropUniqueDeep = Refl
wireDropRoundtrip DropUnshare    = Refl
wireDropRoundtrip DropToken      = Refl
wireDropRoundtrip DropMaybeToken = Refl

public export
wireFrameRoundtrip : (f : FrameKind) -> frameKindFromCode (frameKindCode f) = Just f
wireFrameRoundtrip FramePush       = Refl
wireFrameRoundtrip FrameTop        = Refl
wireFrameRoundtrip FramePop        = Refl
wireFrameRoundtrip FrameFieldLoad  = Refl
wireFrameRoundtrip FrameFieldStore = Refl

public export
wireRgnKindRoundtrip : (r : RegionKind) -> rgnKindFromCode (rgnKindCode r) = Just r
wireRgnKindRoundtrip RgnFnBody     = Refl
wireRgnKindRoundtrip RgnJoin       = Refl
wireRgnKindRoundtrip RgnLoop       = Refl
wireRgnKindRoundtrip RgnSwitchArm  = Refl
wireRgnKindRoundtrip RgnLambda     = Refl
wireRgnKindRoundtrip RgnMemo       = Refl
wireRgnKindRoundtrip RgnArrayBody  = Refl
wireRgnKindRoundtrip RgnRangeBody  = Refl
wireRgnKindRoundtrip RgnReduceBody = Refl
wireRgnKindRoundtrip RgnUpdateBody = Refl
wireRgnKindRoundtrip RgnWaitResume = Refl
wireRgnKindRoundtrip RgnWaitCancel = Refl

-- 7. Erased-Premise Gate, Borrow Safety, Phase Boundaries & Fuel-Free TypeEnv Fixpoints

public export
untrustedImpossibleAlwaysCrashes :
  {0 tenv : TypeEnv} -> {0 sigs : List FnSig} -> {0 cenv : ClosEnv} -> {ph : Phase} ->
  {joins, loops : List (List Ty)} -> {ctx : List Ty} -> {0 gctx : GuardCtx} -> {retT : Ty} ->
  (t : PremiseTrust) -> Not (t = TrustedTotal) -> (loc : Loc) ->
  emitImpossible {tenv} {sigs} {cenv} {ph} {joins} {loops} {ctx} {gctx} {retT} t loc =
    TCrash CrashPremiseFalse loc Nothing
untrustedImpossibleAlwaysCrashes TrustedTotal neq _   = void (neq Refl)
untrustedImpossibleAlwaysCrashes Untrusted    _   loc = Refl

public export
record CallSiteFacts where
  constructor MkCallSiteFacts
  isTailCall       : Bool
  feedsReuse       : Bool
  crossesWaitUnpin : Bool
  isForkSite       : Bool
  ownerLiveAfter   : Bool

public export
mayBorrowArg : CallSiteFacts -> Bool
mayBorrowArg f =
     f.ownerLiveAfter
  && not f.isTailCall
  && not f.feedsReuse
  && not f.crossesWaitUnpin
  && not f.isForkSite

public export
borrowNeverBreaksMustTail : (f : CallSiteFacts) -> f.isTailCall = True -> mayBorrowArg f = False
borrowNeverBreaksMustTail (MkCallSiteFacts True _ _ _ live) Refl = andFalseR live

public export
borrowNeverFeedsReuse : (f : CallSiteFacts) -> f.feedsReuse = True -> mayBorrowArg f = False
borrowNeverFeedsReuse (MkCallSiteFacts tc True _ _ live) Refl =
  rewrite andFalseR (not tc) in andFalseR live

public export
borrowNeverCrossesWaitUnpin : (f : CallSiteFacts) -> f.crossesWaitUnpin = True -> mayBorrowArg f = False
borrowNeverCrossesWaitUnpin (MkCallSiteFacts tc fr True _ live) Refl =
  rewrite andFalseR (not fr) in rewrite andFalseR (not tc) in andFalseR live

public export
borrowNeverCrossesFork : (f : CallSiteFacts) -> f.isForkSite = True -> mayBorrowArg f = False
borrowNeverCrossesFork (MkCallSiteFacts tc fr wu True live) Refl =
  rewrite andFalseR (not wu) in rewrite andFalseR (not fr) in rewrite andFalseR (not tc) in andFalseR live

public export
closuresGonePostDefunc : (allowedInPhase PhPostDefunc OpLambda = False,
                          allowedInPhase PhPostDefunc OpApply  = False)
closuresGonePostDefunc = (Refl, Refl)

public export
arrayBuildGonePostArrays : allowedInPhase PhPostArrays OpArrayBuild = False
arrayBuildGonePostArrays = Refl

public export
rcAbsentPreMemory : (allowedInPhase PhPostTRMC OpDup      = False,
                     allowedInPhase PhPostTRMC OpDrop     = False,
                     allowedInPhase PhPostTRMC OpIsUnique = False,
                     allowedInPhase PhPostTRMC OpReset    = False,
                     allowedInPhase PhPostTRMC OpReuse    = False)
rcAbsentPreMemory = (Refl, Refl, Refl, Refl, Refl)

public export
framesAbsentPreFrames : allowedInPhase PhPostMemory OpFrameOp = False
framesAbsentPreFrames = Refl

-- Fuel-free Knaster-Tarski convergence proofs on recursive & deeply nested ADTs

public export
recursiveListEnv : TypeEnv
recursiveListEnv = MkTypeEnv
  [ MkSumMeta 1 [[], [TInt W64 Signed, TSum 1]] False
  , MkSumMeta 2 [[], [TIORef (TInt W64 Signed), TSum 2]] False
  , MkSumMeta 3 [[TSum 2]] False
  , MkSumMeta 4 [[TForeign 7]] False
  , MkSumMeta 5 [[TSum 4]] False
  , MkSumMeta 6 [[TSum 5]] False
  ]
  [ MkForeignMeta 7 True False ]

||| Recursive `List Int` (sum#1) converges to `isSendTy = True` with zero fuel.
public export
recursiveListIntIsSend : isSendTy UOp.Proofs.recursiveListEnv (TSum 1) = True
recursiveListIntIsSend = Refl

||| Deep wrapper around recursive `List (IORef Int)` (sum#3 -> sum#2) converges to `isSendTy = False`.
public export
deepWrapListIORefNotSend : isSendTy UOp.Proofs.recursiveListEnv (TSum 3) = False
deepWrapListIORefNotSend = Refl

||| 3-level wrapper around foreign destructor (sum#6 -> sum#5 -> sum#4 -> foreign#7) detects drop.
public export
deepForeignDropDetected : hasEffectfulDrop UOp.Proofs.recursiveListEnv (TSum 6) = True
deepForeignDropDetected = Refl

||| Undeclared sum IDs default conservatively (not Send, hasEffectfulDrop = True, coveredPromise = True).
public export
undeclaredSumConservative :
  (isSendTy UOp.Types.emptyTypeEnv (TSum 99) = False,
   hasEffectfulDrop UOp.Types.emptyTypeEnv (TSum 99) = True,
   coveredPromise UOp.Types.emptyTypeEnv (TSum 99) = True)
undeclaredSumConservative = (Refl, Refl, Refl)
