-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked soundness proofs for the Scoped-Region UOp kernel.
|||
||| Covers:
||| 1. Closed opcode cardinality, completeness, uniqueness (`NoDup`), and codecs.
||| 2. Unforgeability of linear capabilities (`TReuseTok`, `THolePtr`, `TSum`, `TLArray`).
||| 3. Scoped hash-consing soundness (op purity, scoped table dominance/isolation,
|||    heap independence and selection on the executable scalar evaluator).
||| 4. Perceus heap-conservation & linear capability proofs directly over `UOp.Eval`
|||    (`swapSlot`, `exchangeSlot`, `resetCell`, `reuseCell`, `fillHole`, `takeHole`).
||| 5. General niche layout round-trip proofs (arbitrary parameters) + sentinels.
||| 6. Binary `.uir` wire codec bijections for sub-enums and primitives.
||| 7. Phase boundaries and universal `TypeEnv` reachability/closure theorems.
module UOp.Proofs

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.SortedMap
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- Shared boolean proof helpers

0 splitAnd : {0 a, b : Bool} -> (a && b) = True -> (a = True, b = True)
splitAnd {a = True}  p = (Refl, p)
splitAnd {a = False} p = absurd p

0 notTrueIsFalse : {0 b : Bool} -> not b = True -> b = False
notTrueIsFalse {b = False} _ = Refl
notTrueIsFalse {b = True}  p = absurd p

-- 1. Closed Op Algebra, Completeness, NoDup & Codec Bijections

public export
data NoDup : List a -> Type where
  NDNil  : NoDup []
  NDCons : {0 x : a} -> {0 xs : List a} -> (Not (Elem x xs)) -> NoDup xs -> NoDup (x :: xs)

public export
0 opCountIs38 : length UOp.Op.allOps = 38
opCountIs38 = Refl

public export
0 opCountWithinCap : LTE (length UOp.Op.allOps) 45
opCountWithinCap = lteAddRight 38 {m = 7}

public export
0 retiredOpcodesAbsent : (opFromCode 1 = Nothing, opFromCode 5 = Nothing,
                          opFromCode 6 = Nothing, opFromCode 14 = Nothing,
                          opFromCode 15 = Nothing,
                          opFromCode 33 = Nothing, opFromCode 36 = Nothing)
retiredOpcodesAbsent = (Refl, Refl, Refl, Refl, Refl, Refl, Refl)

||| These are structural facts about an opcode. Admission establishes
||| definedness and permits only immediate operands to move as recipes.
public export
record ScalarFamily (o : Op) where
  constructor Inert
  pureKind  : opMayHaveEffect o = False
  noAlloc   : opAllocates o = False
  noRead    : opReadsMutable o = False
  noWrite   : opWritesMemory o = False
  noBarrier : opInvalidatesHeapReads o = False
  noBlock   : isBlockOp o = False

||| One exhaustive argument covers the inventory, codecs and the facts
||| used by hash-consing, inlining and GPU operation admission.
public export
record OpLaws (o : Op) where
  constructor CheckedOp
  present   : Elem o UOp.Op.allOps
  encoded   : opFromCode (opCode o) = Just o
  reflexive : (opCode o == opCode o) = True
  0 recipe  : opCanHashCons o = True -> ScalarFamily o
  0 device  : opAllocates o = True -> gpuOpAllowed o = True -> o = OpAlloc

0 inert : {0 o : Op} -> {auto 0 ok : opMayHaveEffect o = False} ->
          {auto 0 a : opAllocates o = False} -> {auto 0 r : opReadsMutable o = False} ->
          {auto 0 w : opWritesMemory o = False} -> {auto 0 b : opInvalidatesHeapReads o = False} ->
          {auto 0 f : isBlockOp o = False} -> opCanHashCons o = True -> ScalarFamily o
inert _ = Inert ok a r w b f

public export
0 opLaws : (o : Op) -> OpLaws o
opLaws OpConst       = CheckedOp %search Refl Refl inert absurd
opLaws OpAlu         = CheckedOp %search Refl Refl inert absurd
opLaws OpCast        = CheckedOp %search Refl Refl inert absurd
opLaws OpWhere       = CheckedOp %search Refl Refl inert absurd
opLaws OpJump        = CheckedOp %search Refl Refl absurd absurd
opLaws OpSwitch      = CheckedOp %search Refl Refl absurd absurd
opLaws OpReturn      = CheckedOp %search Refl Refl absurd absurd
opLaws OpCall        = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpTailCall    = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpGuard       = CheckedOp %search Refl Refl absurd absurd
opLaws OpCrash       = CheckedOp %search Refl Refl absurd absurd
opLaws OpCon         = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpField       = CheckedOp %search Refl Refl absurd absurd
opLaws OpTag         = CheckedOp %search Refl Refl absurd absurd
opLaws OpLambda      = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpApply       = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpMemoDelay   = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpMemoForce   = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpArrayBuild  = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpArrayIndex  = CheckedOp %search Refl Refl absurd absurd
opLaws OpArrayView   = CheckedOp %search Refl Refl absurd absurd
opLaws OpRange       = CheckedOp %search Refl Refl absurd absurd
opLaws OpReduce      = CheckedOp %search Refl Refl absurd absurd
opLaws OpSync     = CheckedOp %search Refl Refl absurd absurd
opLaws OpAlloc       = CheckedOp %search Refl Refl absurd (\_,_ => Refl)
opLaws OpLoad        = CheckedOp %search Refl Refl absurd absurd
opLaws OpStore       = CheckedOp %search Refl Refl absurd absurd
opLaws OpExchange    = CheckedOp %search Refl Refl absurd absurd
opLaws OpArrayUpdate = CheckedOp %search Refl Refl absurd absurd
opLaws OpShuffle     = CheckedOp %search Refl Refl absurd absurd
opLaws OpDup         = CheckedOp %search Refl Refl absurd absurd
opLaws OpDrop        = CheckedOp %search Refl Refl absurd absurd
opLaws OpIsUnique    = CheckedOp %search Refl Refl absurd absurd
opLaws OpReset       = CheckedOp %search Refl Refl absurd absurd
opLaws OpReuse       = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpHole        = CheckedOp %search Refl Refl absurd (\_ => absurd)
opLaws OpFrameOp     = CheckedOp %search Refl Refl absurd absurd
opLaws OpExtCall     = CheckedOp %search Refl Refl absurd (\_ => absurd)

public export
0 allOpsComplete : (o : Op) -> Elem o UOp.Op.allOps
allOpsComplete o = (opLaws o).present

public export
0 opCodeRoundtrip : (o : Op) -> opFromCode (opCode o) = Just o
opCodeRoundtrip o = (opLaws o).encoded

public export
0 opCodeInjective : (o1, o2 : Op) -> opCode o1 = opCode o2 -> o1 = o2
opCodeInjective o1 o2 eq =
  let h : (Just o1 = Just o2)
      h = trans (sym (opCodeRoundtrip o1)) (trans (cong opFromCode eq) (opCodeRoundtrip o2))
  in justInj h
  where
    justInj : {0 x, y : a} -> Just x = Just y -> x = y
    justInj Refl = Refl

0 elemOpCode : Op -> List Op -> Bool
elemOpCode _ []        = False
elemOpCode x (y :: ys) = (opCode x == opCode y) || elemOpCode x ys

0 distinctOpsList : List Op -> Bool
distinctOpsList []        = True
distinctOpsList (x :: xs) = not (elemOpCode x xs) && distinctOpsList xs

public export
0 allOpCodesDistinct : Bool
allOpCodesDistinct = distinctOpsList UOp.Op.allOps

public export
0 allOpCodesDistinctHolds : UOp.Proofs.allOpCodesDistinct = True
allOpCodesDistinctHolds = Refl

0 notElemByCode : (x : Op) -> (xs : List Op) -> elemOpCode x xs = False -> Not (Elem x xs)
notElemByCode x (x :: ys) h Here =
  absurd (replace {p = \b => (b || elemOpCode x ys) = False} (opLaws x).reflexive h)
notElemByCode x (y :: ys) h (There e) =
  notElemByCode x ys (orFalseR (opCode x == opCode y) (elemOpCode x ys) h) e
  where
    orFalseR : (a, b : Bool) -> (a || b) = False -> b = False
    orFalseR False _ p = p
    orFalseR True  _ p = absurd p

0 distinctOpsSound : (xs : List Op) -> distinctOpsList xs = True -> NoDup xs
distinctOpsSound []        _   = NDNil
distinctOpsSound (x :: xs) prf =
  let (hNot, hRest) = splitAnd prf
      hFalse        = notTrueIsFalse hNot
  in NDCons (notElemByCode x xs hFalse) (distinctOpsSound xs hRest)

public export
0 allOpsNoDup : NoDup UOp.Op.allOps
allOpsNoDup = distinctOpsSound UOp.Op.allOps allOpCodesDistinctHolds

-- 2. Unforgeability of Linear Capabilities & Arithmetic/Cast Soundness/Completeness

0 decEqRefl : {0 a : Type} -> (dec : (x, y : a) -> Dec (x = y)) -> (x : a) -> dec x x = Yes Refl
decEqRefl dec x with (dec x x)
  _ | Yes Refl = Refl
  _ | No  neq  = void (neq Refl)

0 boolTrueRestore : (b : Bool) -> (0 ok : b = True) -> b = True
boolTrueRestore True  _    = Refl
boolTrueRestore False Refl impossible

0 decideArithFloatJust : {0 t : Ty} -> (flt : IsArithFloat t) -> decideArithFloat t = Just flt
decideArithFloatJust AFF16  = Refl
decideArithFloatJust AFBF16 = Refl
decideArithFloatJust AFF32  = Refl
decideArithFloatJust AFF64  = Refl

-- Projecting from the conversion and its result alone is exact once
-- the input type is checked. In particular numeric narrowing into a
-- machine integer must read a managed value, even if the output is dead.
public export
CastFacts : CastOp -> Ty -> Ty -> Type
CastFacts op a b = (castTypesOk op a b = True,
                    scalarCast op b = not (isManagedTy a || isManagedTy b))

0 floatImmediate : {0 t : Ty} -> IsArithFloat t -> isManagedTy t = False
floatImmediate AFF16 = Refl
floatImmediate AFBF16 = Refl
floatImmediate AFF32 = Refl
floatImmediate AFF64 = Refl

public export
0 castFacts : {0 cop : CastOp} -> {0 a, b : Ty} -> CastTyping cop a b -> CastFacts cop a b
castFacts (CTZExt {w1} {w2} {ok}) =
  rewrite boolTrueRestore (widthBits w1 < widthBits w2) ok in (Refl, Refl)
castFacts (CTSExt {w1} {w2} {ok}) =
  rewrite boolTrueRestore (widthBits w1 < widthBits w2) ok in (Refl, Refl)
castFacts (CTTrunc {w1} {w2} {ok}) =
  rewrite boolTrueRestore (widthBits w2 < widthBits w1) ok in (Refl, Refl)
castFacts (CTSIToFP {flt = AFF16})  = (Refl, Refl)
castFacts (CTSIToFP {flt = AFBF16}) = (Refl, Refl)
castFacts (CTSIToFP {flt = AFF32})  = (Refl, Refl)
castFacts (CTSIToFP {flt = AFF64})  = (Refl, Refl)
castFacts (CTUIToFP {flt = AFF16})  = (Refl, Refl)
castFacts (CTUIToFP {flt = AFBF16}) = (Refl, Refl)
castFacts (CTUIToFP {flt = AFF32})  = (Refl, Refl)
castFacts (CTUIToFP {flt = AFF64})  = (Refl, Refl)
castFacts (CTFPToSI {flt = AFF16})  = (Refl, Refl)
castFacts (CTFPToSI {flt = AFBF16}) = (Refl, Refl)
castFacts (CTFPToSI {flt = AFF32})  = (Refl, Refl)
castFacts (CTFPToSI {flt = AFF64})  = (Refl, Refl)
castFacts (CTFPToUI {flt = AFF16})  = (Refl, Refl)
castFacts (CTFPToUI {flt = AFBF16}) = (Refl, Refl)
castFacts (CTFPToUI {flt = AFF32})  = (Refl, Refl)
castFacts (CTFPToUI {flt = AFF64})  = (Refl, Refl)
castFacts (CTBitcast bc) = go bc
  where
    goBitcastUIntFin : (w : Width) -> (b : Bits64) -> (0 _ : finBoundWidth b = w) ->
                       CastFacts CastBitcast (TInt w Unsigned) (TFin b)
    goBitcastUIntFin W8  b hw = rewrite hw in (Refl, Refl)
    goBitcastUIntFin W16 b hw = rewrite hw in (Refl, Refl)
    goBitcastUIntFin W32 b hw = rewrite hw in (Refl, Refl)
    goBitcastUIntFin W64 b hw = rewrite hw in (Refl, Refl)

    go : {0 x, y : Ty} -> (c : CanBitcast x y) -> CastFacts CastBitcast x y
    go (BitcastIntSign {w}) = rewrite decEqRefl decEqWidth w in (Refl, Refl)
    go BitcastI64F64        = (Refl, Refl)
    go BitcastF64I64        = (Refl, Refl)
    go BitcastI32F32        = (Refl, Refl)
    go BitcastF32I32        = (Refl, Refl)
    go BitcastI16F16        = (Refl, Refl)
    go BitcastF16I16        = (Refl, Refl)
    go BitcastI16BF16       = (Refl, Refl)
    go BitcastBF16I16       = (Refl, Refl)
    go BitcastI8F8E4M3      = (Refl, Refl)
    go BitcastF8E4M3I8      = (Refl, Refl)
    go BitcastI8F8E5M2      = (Refl, Refl)
    go BitcastF8E5M2I8      = (Refl, Refl)
    go BitcastI8Packed4     = (Refl, Refl)
    go BitcastPacked4I8     = (Refl, Refl)
    go BitcastCharU32       = (Refl, Refl)
    go (BitcastFinUInt {b}) = rewrite decEqRefl decEqWidth (finBoundWidth b) in (Refl, Refl)
    go (BitcastUIntFin {b}) = goBitcastUIntFin (finBoundWidth b) b Refl
castFacts CTNumWiden = (Refl, Refl)
castFacts CTFinWiden = (Refl, Refl)
castFacts (CTNumWidenFloat {a} {fltA} {fltB = AFF16} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank a < floatRank TF16) ok in rewrite floatImmediate fltA in (Refl, Refl)
castFacts (CTNumWidenFloat {a} {fltA} {fltB = AFBF16} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank a < floatRank TBF16) ok in rewrite floatImmediate fltA in (Refl, Refl)
castFacts (CTNumWidenFloat {a} {fltA} {fltB = AFF32} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank a < floatRank TF32) ok in rewrite floatImmediate fltA in (Refl, Refl)
castFacts (CTNumWidenFloat {a} {fltA} {fltB = AFF64} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank a < floatRank TF64) ok in rewrite floatImmediate fltA in (Refl, Refl)
castFacts CTIntChar = (Refl, Refl)
castFacts CTNumNarrow = (Refl, Refl)
castFacts (CTNumNarrowFloat {a} {fltA} {fltB = AFF16} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank TF16 < floatRank a) ok in rewrite floatImmediate fltA in (Refl, Refl)
castFacts (CTNumNarrowFloat {a} {fltA} {fltB = AFBF16} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank TBF16 < floatRank a) ok in rewrite floatImmediate fltA in (Refl, Refl)
castFacts (CTNumNarrowFloat {a} {fltA} {fltB = AFF32} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank TF32 < floatRank a) ok in rewrite floatImmediate fltA in (Refl, Refl)
castFacts (CTNumNarrowFloat {a} {fltA} {fltB = AFF64} {ok}) =
  rewrite decideArithFloatJust fltA in rewrite boolTrueRestore (floatRank TF64 < floatRank a) ok in rewrite floatImmediate fltA in (Refl, Refl)

||| Completeness of `castTypesOk`: every cast accepted by the verifier yields a
||| canonical `CastTyping` derivation.
public export
0 castTypesOkComplete : (cop : CastOp) -> (a, b : Ty) -> castTypesOk cop a b = True -> CastTyping cop a b
castTypesOkComplete cop a b prf with (decideCastTyping cop a b)
  _ | Just ct = ct
  _ | Nothing = absurd prf

||| Verifier mirror agrees: `castTypesOk` rejects `TReuseTok`, `THolePtr`, `TSum`,
||| and `TLArray` for EVERY cast op and EVERY input type in a single `Refl`!
public export
0 castTypesOkRejectsReuseTok : (cop : CastOp) -> (a : Ty) -> castTypesOk cop a TReuseTok = False
castTypesOkRejectsReuseTok _ _ = Refl

public export
0 castTypesOkRejectsHolePtr : (cop : CastOp) -> (a, b : Ty) -> castTypesOk cop a (THolePtr b) = False
castTypesOkRejectsHolePtr _ _ _ = Refl

public export
0 castTypesOkRejectsSum : (cop : CastOp) -> (a : Ty) -> (sid : Nat) -> castTypesOk cop a (TSum sid) = False
castTypesOkRejectsSum _ _ _ = Refl

public export
0 castTypesOkRejectsLArray : (cop : CastOp) -> (a : Ty) -> (r : Nat) -> (b : Ty) -> castTypesOk cop a (TLArray r b) = False
castTypesOkRejectsLArray _ _ _ _ = Refl

||| No cast operation can ever fabricate a `TReuseTok`.
public export
0 castNeverForgesReuseTok : {0 cop : CastOp} -> {0 a : Ty} -> CastTyping cop a TReuseTok -> Void
castNeverForgesReuseTok {cop} {a} ct =
  absurd (trans (sym (fst (castFacts ct))) (castTypesOkRejectsReuseTok cop a))

||| No cast operation can ever fabricate a `THolePtr`.
public export
0 castNeverForgesHolePtr : {0 cop : CastOp} -> {0 a, b : Ty} -> CastTyping cop a (THolePtr b) -> Void
castNeverForgesHolePtr {cop} {a} {b} ct =
  absurd (trans (sym (fst (castFacts ct))) (castTypesOkRejectsHolePtr cop a b))

||| No cast operation can ever fabricate a heap sum cell.
public export
0 castNeverForgesSum : {0 cop : CastOp} -> {0 a : Ty} -> {0 sid : Nat} -> CastTyping cop a (TSum sid) -> Void
castNeverForgesSum {cop} {a} {sid} ct =
  absurd (trans (sym (fst (castFacts ct))) (castTypesOkRejectsSum cop a sid))

||| No cast operation can ever fabricate a linear array handle.
public export
0 castNeverForgesLArray : {0 cop : CastOp} -> {0 a : Ty} -> {0 r : Nat} -> {0 b : Ty} -> CastTyping cop a (TLArray r b) -> Void
castNeverForgesLArray {cop} {a} {r} {b} ct =
  absurd (trans (sym (fst (castFacts ct))) (castTypesOkRejectsLArray cop a r b))

0 decideUnaryIntSound : (op : AluOp) -> (ctor : {w : Width} -> {s : Signedness} -> AluUnaryTyping op (TInt w s) (TInt w s)) ->
                        (w : Width) -> (s : Signedness) ->
                        isJust (decideUnaryInt op ctor [TInt w s] (TInt w s)) = True
decideUnaryIntSound _ _ w s =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl

0 decideUnaryFloatSound : (op : AluOp) -> (ctor : {t : Ty} -> {auto 0 flt : IsArithFloat t} -> AluUnaryTyping op t t) ->
                          {0 t : Ty} -> (flt : IsArithFloat t) ->
                          isJust (decideUnaryFloat op ctor [t] t) = True
decideUnaryFloatSound _ _ {t} flt =
  rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl

0 decideBinIntSound : (op : AluOp) -> (ctor : {w : Width} -> {s : Signedness} -> AluBinTyping op (TInt w s) (TInt w s) (TInt w s)) ->
                      (w : Width) -> (s : Signedness) ->
                      isJust (decideBinInt op ctor [TInt w s, TInt w s] (TInt w s)) = True
decideBinIntSound _ _ w s =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl

0 decideBinSignedIntSound : (op : AluOp) -> (sgn : Signedness) ->
                            (ctor : {w : Width} -> AluBinTyping op (TInt w sgn) (TInt w sgn) (TInt w sgn)) ->
                            (w : Width) ->
                            isJust (decideBinSignedInt op sgn ctor [TInt w sgn, TInt w sgn] (TInt w sgn)) = True
decideBinSignedIntSound _ sgn _ w =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness sgn in Refl

0 decideDivIntSound : (op : AluOp) -> (sgn : Signedness) ->
                      (ctor : {w : Width} -> AluDivTyping op (TInt w sgn)) ->
                      (w : Width) ->
                      isJust (decideDivInt op sgn ctor [TInt w sgn, TInt w sgn] (TInt w sgn)) = True
decideDivIntSound _ sgn _ w =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness sgn in Refl

0 decideBinFloatSound : (op : AluOp) -> (ctor : {t : Ty} -> {auto 0 flt : IsArithFloat t} -> AluBinTyping op t t t) ->
                        {0 t : Ty} -> (flt : IsArithFloat t) ->
                        isJust (decideBinFloat op ctor [t, t] t) = True
decideBinFloatSound _ _ {t} flt =
  rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl

0 decideIntCmpSound : (op : AluOp) -> (ctor : {w : Width} -> {s : Signedness} -> AluBinTyping op (TInt w s) (TInt w s) TBool) ->
                      (w : Width) -> (s : Signedness) ->
                      isJust (decideIntCmp op ctor [TInt w s, TInt w s] TBool) = True
decideIntCmpSound _ _ w s =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl

0 decideSignedIntCmpSound : (op : AluOp) -> (sgn : Signedness) ->
                            (ctor : {w : Width} -> AluBinTyping op (TInt w sgn) (TInt w sgn) TBool) ->
                            (w : Width) ->
                            isJust (decideSignedIntCmp op sgn ctor [TInt w sgn, TInt w sgn] TBool) = True
decideSignedIntCmpSound _ sgn _ w =
  rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness sgn in Refl

0 decideFloatCmpSound : (op : AluOp) -> (ctor : {t : Ty} -> {auto 0 flt : IsArithFloat t} -> AluBinTyping op t t TBool) ->
                        {0 t : Ty} -> (flt : IsArithFloat t) ->
                        isJust (decideFloatCmp op ctor [t, t] TBool) = True
decideFloatCmpSound _ _ {t} flt =
  rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl

0 decidePrimScalarJust : {0 t : Ty} -> (sc : IsPrimScalar t) -> decidePrimScalar t = Just sc
decidePrimScalarJust PSInt        = Refl
decidePrimScalarJust PSBool       = Refl
decidePrimScalarJust (PSFloat fl) = case fl of
  AFF16  => Refl
  AFBF16 => Refl
  AFF32  => Refl
  AFF64  => Refl

0 decideVecZipSound : (op : AluOp) -> (ctor : {n : Nat} -> {el : Ty} -> {auto 0 sc : IsPrimScalar el} -> AluBinTyping op (TVec n el) (TVec n el) (TVec n el)) ->
                      (n : Nat) -> {0 el : Ty} -> (sc : IsPrimScalar el) ->
                      isJust (decideVecZip op ctor [TVec n el, TVec n el] (TVec n el)) = True
decideVecZipSound _ _ n {el} sc =
  rewrite decidePrimScalarJust sc in
  rewrite decEqRefl decEq n in
  rewrite decEqRefl decEqTy el in Refl

||| Soundness of `AluTyping` with respect to `aluTypesOk`.
public export
0 aluTypingSound : {0 op : AluOp} -> {0 args : List Ty} -> {0 res : Ty} ->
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
aluTypingSound (ATBin (ABTEqFin {b}))          = rewrite decEqRefl decEq b in Refl
aluTypingSound (ATBin (ABTNeInt {w} {s}))      = decideIntCmpSound       AluNe     ABTNeInt  w s
aluTypingSound (ATBin ABTNeBool)               = Refl
aluTypingSound (ATBin ABTNeChar)               = Refl
aluTypingSound (ATBin (ABTNeFin {b}))          = rewrite decEqRefl decEq b in Refl
aluTypingSound (ATBin (ABTSLt {w}))            = decideSignedIntCmpSound AluSLt    Signed   ABTSLt w
aluTypingSound (ATBin (ABTSLe {w}))            = decideSignedIntCmpSound AluSLe    Signed   ABTSLe w
aluTypingSound (ATBin (ABTULt {w}))            = decideSignedIntCmpSound AluULt    Unsigned ABTULt w
aluTypingSound (ATBin (ABTULe {w}))            = decideSignedIntCmpSound AluULe    Unsigned ABTULe w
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
0 aluTypesOkComplete : (op : AluOp) -> (args : List Ty) -> (res : Ty) ->
                       aluTypesOk op args res = True -> AluTyping op args res
aluTypesOkComplete op args res prf with (decideAluTyping op args res)
  _ | Just at = at
  _ | Nothing = absurd prf

||| Universal ALU result classification: every well-typed `OpAlu` produces
||| either a primitive numeric/bool scalar (`IsPrimScalar`) or a 1-level vector
||| of primitive scalars — NEVER a linear capability (`TReuseTok`, `THolePtr`),
||| heap object (`TSum`, `TLArray`), or nested `TVec`.
public export
0 aluResultIsPrimOrVec : {0 op : AluOp} -> {0 args : List Ty} -> {0 res : Ty} ->
                         AluTyping op args res ->
                         Either (IsPrimScalar res) (n : Nat ** el : Ty ** (IsPrimScalar el, res = TVec n el))
aluResultIsPrimOrVec (ATUnary u)   = unaryRes u
  where
    unaryRes : {0 o : AluOp} -> {0 a, r : Ty} -> AluUnaryTyping o a r ->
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
    binRes : {0 o : AluOp} -> {0 a, c, r : Ty} -> AluBinTyping o a c r ->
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
    binRes ABTEqFin                = Left PSBool
    binRes ABTNeInt                = Left PSBool
    binRes ABTNeBool               = Left PSBool
    binRes ABTNeChar               = Left PSBool
    binRes ABTNeFin                = Left PSBool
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
    divRes : {0 o : AluOp} -> {0 a : Ty} -> AluDivTyping o a ->
             Either (IsPrimScalar a) (n : Nat ** el : Ty ** (IsPrimScalar el, a = TVec n el))
    divRes ADTUDiv      = Left PSInt
    divRes ADTURem      = Left PSInt
    divRes ADTEuclidDiv = Left PSInt
    divRes ADTEuclidMod = Left PSInt
aluResultIsPrimOrVec (ATTernary t) = ternRes t
  where
    ternRes : {0 o : AluOp} -> {0 a, b, c, r : Ty} -> AluTernaryTyping o a b c r ->
              Either (IsPrimScalar r) (n : Nat ** el : Ty ** (IsPrimScalar el, r = TVec n el))
    ternRes (ATTFma {flt})            = Left (PSFloat flt)
    ternRes ATTLop3                   = Left PSInt
    ternRes ATTPrmt                   = Left PSInt
    ternRes (ATTInsert {n} {el} {sc}) = Right (n ** el ** (sc, Refl))

0 primScalarNotReuseTok : IsPrimScalar TReuseTok -> Void
primScalarNotReuseTok (PSFloat f) = case f of {}

0 primScalarNotHolePtr : IsPrimScalar (THolePtr b) -> Void
primScalarNotHolePtr (PSFloat f) = case f of {}

0 primScalarNotVec : IsPrimScalar (TVec n el) -> Void
primScalarNotVec (PSFloat f) = case f of {}

||| No ALU operation (including `AluLut4`, `AluExtract`, `AluSplat`, and float ops)
||| can ever fabricate a linear `TReuseTok`.
public export
0 aluNeverForgesReuseTok : {0 op : AluOp} -> {0 args : List Ty} -> AluTyping op args TReuseTok -> Void
aluNeverForgesReuseTok at = case aluResultIsPrimOrVec at of
  Left sc                  => primScalarNotReuseTok sc
  Right (_ ** _ ** (_, eq)) => case eq of Refl impossible

||| No ALU operation can ever fabricate a linear TRMC `THolePtr`.
public export
0 aluNeverForgesHolePtr : {0 op : AluOp} -> {0 args : List Ty} -> {0 b : Ty} -> AluTyping op args (THolePtr b) -> Void
aluNeverForgesHolePtr at = case aluResultIsPrimOrVec at of
  Left sc                  => primScalarNotHolePtr sc
  Right (_ ** _ ** (_, eq)) => case eq of Refl impossible

||| No ALU operation can ever construct a vector of linear capabilities or nested vectors.
public export
0 aluNeverBuildsCapVec : {0 op : AluOp} -> {0 args : List Ty} -> {0 n : Nat} ->
                         AluTyping op args (TVec n TReuseTok) -> Void
aluNeverBuildsCapVec at = case aluResultIsPrimOrVec at of
  Left sc => primScalarNotVec sc
  Right (_ ** _ ** (sc, eq)) => case eq of Refl => primScalarNotReuseTok sc

public export
0 aluNeverBuildsNestedVec : {0 op : AluOp} -> {0 args : List Ty} -> {0 n, m : Nat} -> {0 el : Ty} ->
                            AluTyping op args (TVec n (TVec m el)) -> Void
aluNeverBuildsNestedVec at = case aluResultIsPrimOrVec at of
  Left sc => primScalarNotVec sc
  Right (_ ** _ ** (sc, eq)) => case eq of Refl => primScalarNotVec sc

||| Verifier mirror: `aluTypesOk` rejects `TReuseTok` and `THolePtr` universally.
public export
0 aluTypesOkRejectsReuseTok : (op : AluOp) -> (args : List Ty) -> aluTypesOk op args TReuseTok = False
aluTypesOkRejectsReuseTok op args with (aluTypesOk op args TReuseTok) proof eq
  _ | False = Refl
  _ | True  = void (aluNeverForgesReuseTok (aluTypesOkComplete op args TReuseTok eq))

public export
0 aluTypesOkRejectsHolePtr : (op : AluOp) -> (args : List Ty) -> (b : Ty) -> aluTypesOk op args (THolePtr b) = False
aluTypesOkRejectsHolePtr op args b with (aluTypesOk op args (THolePtr b)) proof eq
  _ | False = Refl
  _ | True  = void (aluNeverForgesHolePtr (aluTypesOkComplete op args (THolePtr b) eq))

public export
0 lut4AndSplatSafety :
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
0 fp8NotArithFloat : (isArithFloatTy TF8E4M3 = False, isArithFloatTy TF8E5M2 = False)
fp8NotArithFloat = (Refl, Refl)

public export
0 fp8ArithCastRejected :
  (castTypesOk CastNumWiden  TF8E4M3 TF32 = False,
   castTypesOk CastNumNarrow TF32 TF8E4M3 = False,
   castTypesOk CastSIToFP (TInt W32 Signed) TF8E4M3 = False,
   castTypesOk CastFPToSI TF8E5M2 (TInt W32 Signed) = False)
fp8ArithCastRejected = (Refl, Refl, Refl, Refl)

public export
0 fp8BitcastAllowed :
  (castTypesOk CastBitcast (TInt W8 Unsigned) TF8E4M3 = True,
   castTypesOk CastBitcast TF8E4M3 (TInt W8 Unsigned) = True,
   castTypesOk CastBitcast (TInt W8 Unsigned) TF8E5M2 = True,
   castTypesOk CastBitcast TF8E5M2 (TInt W8 Unsigned) = True)
fp8BitcastAllowed = (Refl, Refl, Refl, Refl)

public export
0 fp8AluRejected :
  (aluTypesOk AluFAdd [TF8E4M3, TF8E4M3] TF8E4M3 = False,
   aluTypesOk AluFNeg [TF8E5M2] TF8E5M2 = False)
fp8AluRejected = (Refl, Refl)

public export
0 f16Bf16ConversionRejected :
  (castTypesOk CastNumWiden  TF16  TBF16 = False,
   castTypesOk CastNumNarrow TF16  TBF16 = False,
   castTypesOk CastNumWiden  TBF16 TF16  = False,
   castTypesOk CastNumNarrow TBF16 TF16  = False)
f16Bf16ConversionRejected = (Refl, Refl, Refl, Refl)

public export
0 arithFloatWidenNarrowAllowed :
  (castTypesOk CastNumWiden  TF16  TF32  = True,
   castTypesOk CastNumWiden  TBF16 TF32  = True,
   castTypesOk CastNumWiden  TF32  TF64  = True,
   castTypesOk CastNumNarrow TF64  TF16  = True,
   castTypesOk CastNumNarrow TF64  TBF16 = True)
arithFloatWidenNarrowAllowed = (Refl, Refl, Refl, Refl, Refl)

-- 3. Scoped Hash-Consing & Pure Operational Semantics Soundness

public export
0 projectionsAreBindings : (opRole OpField = RoleStmt, opRole OpTag = RoleStmt,
                            opRole OpArrayIndex = RoleStmt, opRole OpArrayView = RoleStmt)
projectionsAreBindings = (Refl, Refl, Refl, Refl)

public export
0 conNeverConsed : opCanHashCons OpCon = False
conNeverConsed = Refl

public export
0 resetNeverConsed : opCanHashCons OpReset = False
resetNeverConsed = Refl

public export
0 reuseNeverConsed : opCanHashCons OpReuse = False
reuseNeverConsed = Refl

public export
0 holeNeverConsed : opCanHashCons OpHole = False
holeNeverConsed = Refl

public export
0 storeNeverConsed : opCanHashCons OpStore = False
storeNeverConsed = Refl

||| Indirect closure invocation (`OpApply`) and memory barriers (`OpSync`)
||| both invalidate cached heap reads under the single invalidation law.
public export
0 applyInvalidatesHeapReads : opInvalidatesHeapReads OpApply = True
applyInvalidatesHeapReads = Refl

public export
0 barrierInvalidatesHeapReads : opInvalidatesHeapReads OpSync = True
barrierInvalidatesHeapReads = Refl

public export
0 holeInvalidationExact : (i : Nat) ->
  (instInvalidatesHeapReads (InstHole HoleRoot)      = False,
   instInvalidatesHeapReads (InstHole (HoleField i)) = False,
   instInvalidatesHeapReads (InstHole HoleTake)      = False,
   instInvalidatesHeapReads (InstHole HoleFill)      = True)
holeInvalidationExact _ = (Refl, Refl, Refl, Refl)

||| Structured region-executing statements invalidate cached heap reads universally
||| across arbitrary array ranks, axis kinds, reduction steps, and FP contracts.
public export
0 structuredRegionsInvalidateHeapReads : (rank : Nat) -> (ax : AxisKind) -> (r : RegionId) ->
                                         (step : ScalarStep) -> (fp : FpContract) ->
  (instInvalidatesHeapReads (InstArrayBuild rank r) = True,
   instInvalidatesHeapReads (InstRange ax r)        = True,
   instInvalidatesHeapReads (InstReduce step fp r)  = True)
structuredRegionsInvalidateHeapReads _ _ _ _ _ = (Refl, Refl, Refl)

||| Imported calls have no builtin opcode and never retain a read fact.
public export
0 importInvalidates : (key : String) -> instInvalidatesHeapReads (InstExtCall (RustCall key)) = True
importInvalidates _ = Refl

||| Entering an isolated region clears all outer hash-cons scopes, preventing
||| pure nodes inside `RgnLambda`/`RgnMemo`/`RgnUpdateBody` from referencing
||| outer `UOpId`s (`ErrIsolationBreach`).
public export
0 isolatedRegionClearsOuterScopes : (k : PureKey) -> (st : BuildState) ->
                                    lookupScope k (enterIsolatedRegionState st).scopes = Nothing
isolatedRegionClearsOuterScopes _ st = rewrite isolatedRegionScopesEmpty st in Refl

||| Fact-context soundness: no non-guard binder extension (`shiftFacts`) can
||| ever fabricate a `FNonZero Here` fact on the fresh head variable, and
||| isolated regions (`fctx = []`) admit zero unguarded divisions.
public export
0 shiftFactsNeverContainsHere : {0 ctx : List Ty} -> {0 w : Width} -> {0 s : Signedness} ->
                                (fs : FactCtx ctx) ->
                                Not (Elem (FNonZero {ctx = TInt w s :: ctx} Here) (shiftFacts {u = TInt w s} fs))
shiftFactsNeverContainsHere fs el = go fs el Refl
  where
    0 weakenNotHere : (f : Fact ctx) -> Not (weakenFact {u = TInt w s} f = FNonZero Here)
    weakenNotHere (FNonZero _)      Refl impossible
    weakenNotHere (FFinite _)       Refl impossible
    weakenNotHere (FNonEmpty _)     Refl impossible
    weakenNotHere (FFitsByte _)     Refl impossible
    weakenNotHere (FInBounds _ _)   Refl impossible
    weakenNotHere (FInRange _ _ _)  Refl impossible
    weakenNotHere (FGuardTag _ _)   Refl impossible
    weakenNotHere (FTag _ _)        Refl impossible
    weakenNotHere (FHoleFilled _)   Refl impossible

    0 go : {0 target : Fact (TInt w s :: ctx)} -> (gs : FactCtx ctx) ->
           Elem target (shiftFacts {u = TInt w s} gs) -> target = FNonZero Here -> Void
    go []       _         _  impossible
    go (g :: _) Here      eq = weakenNotHere g eq
    go (_ :: r) (There e) eq = go r e eq

public export
0 unguardedDivImpossible : (v : Var ctx (TInt w s)) -> Not (Elem (FNonZero v) [])
unguardedDivImpossible _ _ impossible

public export
0 extHashConsSound : (bs : BuiltinSym) -> extCanHashCons (builtinExtSym bs) = True ->
                     ((builtinExtSym bs).effects = UOp.Effects.pureEff,
                      (builtinExtSym bs).mem = MemNone,
                      (builtinExtSym bs).allocates = False)
extHashConsSound bs prf =
  let (pEff, rest) = splitAnd prf
      (pMem, pAlloc) = splitAnd rest
  in (canEliminateOnlyPure (builtinExtSym bs).effects pEff,
      memEqNone (builtinExtSym bs).mem pMem,
      notTrueIsFalse pAlloc)
  where
    memEqNone : (m : MemEffect) -> (m == MemNone) = True -> m = MemNone
    memEqNone MemNone       _ = Refl
    memEqNone MemRead       p = absurd p
    memEqNone MemArgMemRead p = absurd p
    memEqNone MemWrite      p = absurd p

||| Any hash-consable `BuiltinSym` never invalidates cached heap reads.
public export
0 extHashConsNeverInvalidates : (bs : BuiltinSym) -> extCanHashCons (builtinExtSym bs) = True ->
                                extSymInvalidatesHeapReads (builtinExtSym bs) = False
extHashConsNeverInvalidates bs prf =
  let (_, pMem, _) = extHashConsSound bs prf
  in rewrite pMem in Refl

||| Popping a child scope discards every pure node inserted inside that child,
||| guaranteeing sibling switch arms can never leak SSA definitions to each other.
public export
0 popScopeDiscardsChildBindings : (k : PureKey) -> (u : UOpId) -> (st : ScopedTable) ->
                                  popScope (insertScope k u (pushScope st)) = st
popScopeDiscardsChildBindings _ _ _ = Refl

||| The expression table can only produce scalar recipes. A scheduled
||| projection has no key to evict when its backing storage changes.
public export
0 recipeRole : (u : UOpId) -> (r : RegionId) -> (key : PureKey) ->
               opRole (recipeNode u r key).op = RolePure
recipeRole _ _ (PKConst _)       = Refl
recipeRole _ _ (PKAlu _ _ _)     = Refl
recipeRole _ _ (PKCast _ _ _)    = Refl
recipeRole _ _ (PKWhere _ _ _ _) = Refl

public export
0 bindingHasNoKey : (u : UOpId) -> (r : RegionId) -> (key : PureKey) ->
                    (n : UOpNode) -> opRole n.op = RoleStmt ->
                    Not (recipeNode u r key = n)
bindingHasNoKey u r key _ stmt Refl =
  distinct (trans (sym (recipeRole u r key)) stmt)
  where
    distinct : RolePure = RoleStmt -> Void
    distinct Refl impossible

||| The executable interner cannot manufacture a scheduled cast or
||| selection, even through a rewrite or the dynamic frontend builder.
public export
0 internable : (u : UOpId) -> (r : RegionId) -> (key : PureKey) ->
               floatingRecipe (recipeNode u r key) = True
internable _ _ (PKConst _) = Refl
internable _ _ (PKAlu _ _ _) = Refl
internable _ _ (PKCast _ _ _ {scalar}) = scalar
internable _ _ (PKWhere t _ _ _ {scalar}) = cong not scalar

public export
0 recipeFacts : (u : UOpId) -> (r : RegionId) -> (key : PureKey) ->
                ScalarFamily (recipeNode u r key).op
recipeFacts u r key = (opLaws _).recipe (cong (== RolePure) (recipeRole u r key))

||| All three operands have been demanded before selection.
public export
0 whereSound : (u : UOpId) -> (r : RegionId) -> (ty : Ty) -> {auto 0 scalar : isManagedTy ty = False} ->
               (c, x, y : UOpId) ->
               (b : Bool) -> (t, f : Val) ->
               evalPureNode (recipeNode u r (PKWhere ty c x y {scalar})) [VBool b, t, f] =
               Right (if b then t else f)
whereSound _ _ _ _ _ _ True _ _ = Refl
whereSound _ _ _ _ _ _ False _ _ = Refl

||| Discarding a successful scalar result preserves the continuation for
||| every heap. The premise does not permit erasing input demands or guards.
public export
0 discardSuccessfulRecipe : (u : UOpId) -> (r : RegionId) -> (key : PureKey) ->
                            (vs : List Val) -> (v : Val) ->
                            evalPureNode (recipeNode u r key) vs = Right v ->
                            (h : Heap) -> (next : Heap -> Either MachineFault Val) ->
                            (evalPureNode (recipeNode u r key) vs >>= (\_ => next h)) = next h
discardSuccessfulRecipe u r key vs v ok h next = rewrite ok in Refl

-- 4. Perceus Heap-Conservation & Linear Capability Proofs Over `UOp.Eval`

0 eqCellAddrSelf : (a : CellAddr) -> (a == a) = True
eqCellAddrSelf (MkCellAddr n) = equalNatSelf n

0 eqArrAddrSelf : (a : ArrAddr) -> (a == a) = True
eqArrAddrSelf (MkArrAddr n) = equalNatSelf n

0 eqHoleAddrSelf : (a : HoleAddr) -> (a == a) = True
eqHoleAddrSelf (MkHoleAddr n) = equalNatSelf n

0 lookupSetAssocSame : Eq k => (0 reflEq : (x : k) -> (x == x) = True) ->
                       (a : k) -> (v : valT) -> (xs : List (k, valT)) ->
                       lookup a (setAssoc a v xs) = Just v
lookupSetAssocSame reflEq a v [] = rewrite reflEq a in Refl
lookupSetAssocSame reflEq a v ((k, u) :: rest) with (a == k) proof eqak
  lookupSetAssocSame reflEq a v ((k, u) :: rest) | True = rewrite reflEq a in Refl
  lookupSetAssocSame reflEq a v ((k, u) :: rest) | False =
    rewrite eqak in lookupSetAssocSame reflEq a v rest

||| `swapSlot` performs 0 allocations, 0 frees, and 0 RC ops on any valid swap.
public export
0 swapPreservesHeapCounters :
  (h : Heap) -> (a : ArrAddr) -> (i, k : Nat) -> (h' : Heap) ->
  swapSlot h a i k = Right h' ->
  (h'.liveAllocCount = h.liveAllocCount,
   h'.allocsMade     = h.allocsMade,
   h'.rcOpsCount     = h.rcOpsCount)
swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq with (lookup a as)
  swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Nothing = absurd eq
  swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just ArrDead = absurd eq
  swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) with (i == k)
    swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | True with (listGet i slots)
      swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | True | Nothing = absurd eq
      swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | True | Just SlotVacated = absurd eq
      swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | True | Just (SlotVal _) =
        case eq of Refl => (Refl, Refl, Refl)
    swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False with (listGet i slots)
      swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Nothing with (listGet k slots)
        swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Nothing | Nothing = absurd eq
        swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Nothing | Just SlotVacated = absurd eq
        swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Nothing | Just (SlotVal _) = absurd eq
      swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Just SlotVacated = absurd eq
      swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Just (SlotVal vi) with (listGet k slots)
        swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Just (SlotVal vi) | Nothing = absurd eq
        swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Just (SlotVal vi) | Just SlotVacated = absurd eq
        swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Just (SlotVal vi) | Just (SlotVal vk) with (listSet i (SlotVal vk) slots)
          swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Nothing = absurd eq
          swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Just s1 with (listSet k (SlotVal vi) s1)
            swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Just s1 | Nothing = absurd eq
            swapPreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h' eq | Just (ArrLive extra slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Just s1 | Just slots' =
              case eq of Refl => (Refl, Refl, Refl)

||| Self-swap `swapSlot h a i i` on any live non-vacated slot is a pure identity on `Heap`.
public export
0 selfSwapIsIdentity :
  (h : Heap) -> (a : ArrAddr) -> (i : Nat) -> (h' : Heap) ->
  swapSlot h a i i = Right h' -> h' = h
selfSwapIsIdentity h a i h' eq with (lookup a h.arrays)
  selfSwapIsIdentity h a i h' eq | Nothing = absurd eq
  selfSwapIsIdentity h a i h' eq | Just ArrDead = absurd eq
  selfSwapIsIdentity h a i h' eq | Just (ArrLive extra slots) with (i == i) proof eqii
    selfSwapIsIdentity h a i h' eq | Just (ArrLive extra slots) | True with (listGet i slots)
      selfSwapIsIdentity h a i h' eq | Just (ArrLive extra slots) | True | Nothing = absurd eq
      selfSwapIsIdentity h a i h' eq | Just (ArrLive extra slots) | True | Just SlotVacated = absurd eq
      selfSwapIsIdentity h a i h Refl | Just (ArrLive extra slots) | True | Just (SlotVal _) = Refl
    selfSwapIsIdentity h a i h' eq | Just (ArrLive extra slots) | False =
      absurd (trans (sym (equalNatSelf i)) eqii)

-- Universal list-slot involution lemmas for `doubleSwapIsIdentity`

0 mapConsJust : (x : a) -> (my : Maybe (List a)) -> (zs : List a) ->
                map (x ::) my = Just zs ->
                (ys : List a ** (my = Just ys, zs = x :: ys))
mapConsJust _ Nothing  _ prf = absurd prf
mapConsJust _ (Just ys) _ Refl = (ys ** (Refl, Refl))

0 eqNatSymBool : (i, k : Nat) -> (i == k) = (k == i)
eqNatSymBool Z Z = Refl
eqNatSymBool Z (S _) = Refl
eqNatSymBool (S _) Z = Refl
eqNatSymBool (S i) (S k) = eqNatSymBool i k

0 listGetSetSame : (i : Nat) -> (v : a) -> (xs, ys : List a) ->
                   listSet i v xs = Just ys -> listGet i ys = Just v
listGetSetSame _ _ [] _ prf = absurd prf
listGetSetSame Z _ (_ :: _) _ Refl = Refl
listGetSetSame (S i) v (x :: xs) ys prf =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v xs) ys prf
  in rewrite eq2 in listGetSetSame i v xs ys' eq1

0 listGetSetOther : (i, k : Nat) -> (i == k) = False -> (v : a) -> (xs, ys : List a) ->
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

0 listSetOwn : (i : Nat) -> (v : a) -> (xs : List a) ->
               listGet i xs = Just v -> listSet i v xs = Just xs
listSetOwn _ _ [] prf = absurd prf
listSetOwn Z v (x :: xs) prf = case prf of Refl => Refl
listSetOwn (S i) v (x :: xs) prf =
  rewrite listSetOwn i v xs prf in Refl

0 listSetSetSame : (i : Nat) -> (v1, v2 : a) -> (xs, ys : List a) ->
                   listSet i v1 xs = Just ys -> listSet i v2 ys = listSet i v2 xs
listSetSetSame _ _ _ [] _ prf = absurd prf
listSetSetSame Z _ _ (_ :: _) _ Refl = Refl
listSetSetSame (S i) v1 v2 (x :: xs) ys prf =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v1 xs) ys prf
  in rewrite eq2 in rewrite listSetSetSame i v1 v2 xs ys' eq1 in Refl

0 listSetSetComm : (i, k : Nat) -> (i == k) = False -> (v1, v2 : a) -> (xs, ys, zs : List a) ->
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

0 swapSlotsInvolution : (i, k : Nat) -> (i == k) = False -> (vi, vk : a) ->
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
0 doubleSwapIsIdentity :
  (h : Heap) -> (a : ArrAddr) -> (i, k : Nat) -> (h1, h2 : Heap) ->
  swapSlot h a i k = Right h1 ->
  swapSlot h1 a i k = Right h2 ->
  lookup a h2.arrays = lookup a h.arrays
doubleSwapIsIdentity (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k h1 h2 eq1 eq2
    with (lookup a as) proof lkA
  _ | Nothing = absurd eq1
  _ | Just ArrDead = absurd eq1
  _ | Just (ArrLive extra slots) with (i == k) proof eqik
    _ | True with (listGet i slots) proof getIT
      _ | Nothing = absurd eq1
      _ | Just SlotVacated = absurd eq1
      _ | Just (SlotVal _) =
        case eq1 of
          Refl =>
            let step2 : (swapSlot (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a i k = Right (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps))
                step2 = rewrite lkA in rewrite eqik in rewrite getIT in Refl
                h2Eq : (h2 = MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps)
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
                  in let lk1 : (lookup a (setAssoc a (ArrLive extra s2) as) = Just (ArrLive extra s2))
                         lk1 = lookupSetAssocSame eqArrAddrSelf a (ArrLive extra s2) as
                         step2 : (swapSlot (MkHeap nc na nh nm cs (setAssoc a (ArrLive extra s2) as) hs ms roots fr tr live made rcOps) a i k
                                    = Right (MkHeap nc na nh nm cs (setAssoc a (ArrLive extra slots) (setAssoc a (ArrLive extra s2) as)) hs ms roots fr tr live made rcOps))
                         step2 = rewrite lk1 in rewrite eqik in rewrite getIS2 in rewrite getKS2 in rewrite setIS2 in rewrite setKT1 in Refl
                         h2Eq : (h2 = MkHeap nc na nh nm cs (setAssoc a (ArrLive extra slots) (setAssoc a (ArrLive extra s2) as)) hs ms roots fr tr live made rcOps)
                         h2Eq = case trans (sym eq2) step2 of Refl => Refl
                     in rewrite h2Eq in
                        rewrite lookupSetAssocSame eqArrAddrSelf a (ArrLive extra slots) (setAssoc a (ArrLive extra s2) as) in
                        Refl

||| `exchangeSlot` performs 0 allocations, 0 hidden releases, and 0 RC ops.
public export
0 exchangePreservesHeapCounters :
  (h : Heap) -> (a : ArrAddr) -> (idx : Nat) -> (newVal, oldVal : Val) -> (h' : Heap) ->
  exchangeSlot h a idx newVal = Right (oldVal, h') ->
  (h'.liveAllocCount = h.liveAllocCount,
   h'.allocsMade     = h.allocsMade,
   h'.rcOpsCount     = h.rcOpsCount)
exchangePreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a idx nv ov h' eq with (lookup a as)
  exchangePreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a idx nv ov h' eq | Nothing = absurd eq
  exchangePreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a idx nv ov h' eq | Just ArrDead = absurd eq
  exchangePreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive extra slots) with (listGet idx slots)
    exchangePreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive extra slots) | Nothing = absurd eq
    exchangePreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive extra slots) | Just SlotVacated = absurd eq
    exchangePreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive extra slots) | Just (SlotVal _) with (listSet idx (SlotVal nv) slots)
      exchangePreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive extra slots) | Just (SlotVal _) | Nothing = absurd eq
      exchangePreservesHeapCounters (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive extra slots) | Just (SlotVal _) | Just slots' =
        case eq of Refl => (Refl, Refl, Refl)

||| Perceus `resetCell` on a unique cell (`extra == 0`, i.e. `rc == 1`) mints
||| `VToken (Just a)` with 0 allocations, 0 frees, and 0 RC ops.
public export
0 resetUniqueMintsTokenZeroAlloc :
  (h : Heap) -> (a : CellAddr) -> (sid, cid : Nat) -> (fs : List Val) ->
  lookup a h.cells = Just (CellLive 0 sid cid fs) ->
  (h' : Heap ** (resetCell (VCell a) h = Right (VToken (Just a), h'),
                 h'.liveAllocCount = h.liveAllocCount,
                 h'.allocsMade     = h.allocsMade,
                 h'.rcOpsCount     = h.rcOpsCount))
resetUniqueMintsTokenZeroAlloc (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a sid cid fs prf =
  (_ ** (rewrite prf in Refl, Refl, Refl, Refl))

||| Perceus `resetCell` on a shared cell (`extra == S k`, i.e. `rc >= 2`) decrements
||| `extra` by 1, preserves `liveAllocCount`, does 0 allocations, and yields `VToken Nothing`.
public export
0 resetSharedDecrementsAndMintsNull :
  (h : Heap) -> (a : CellAddr) -> (k, sid, cid : Nat) -> (fs : List Val) ->
  lookup a h.cells = Just (CellLive (S k) sid cid fs) ->
  (h' : Heap ** (resetCell (VCell a) h = Right (VToken Nothing, h'),
                 h'.liveAllocCount = h.liveAllocCount,
                 h'.allocsMade     = h.allocsMade,
                 h'.rcOpsCount     = S h.rcOpsCount))
resetSharedDecrementsAndMintsNull (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a k sid cid fs prf =
  (_ ** (rewrite prf in Refl, Refl, Refl, Refl))

||| `reuseCell` on a valid `CellToken` overwrites the cell in place with
||| strictly 0 new allocations, invariant `liveAllocCount`, and 0 RC ops.
public export
0 reuseTokenZeroAlloc :
  (h : Heap) -> (a : CellAddr) -> (s0, c0, sid, cid : Nat) -> (f0, fs : List Val) ->
  lookup a h.cells = Just (CellToken s0 c0 f0) ->
  (h' : Heap ** (reuseCell (VToken (Just a)) sid cid fs h = Right (VCell a, h'),
                 h'.liveAllocCount = h.liveAllocCount,
                 h'.allocsMade     = h.allocsMade,
                 h'.rcOpsCount     = h.rcOpsCount))
reuseTokenZeroAlloc (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a s0 c0 sid cid f0 fs prf =
  (_ ** (rewrite prf in Refl, Refl, Refl, Refl))

||| End-to-end Perceus FBIP zero-allocation in-place update theorem:
||| `resetCell` followed by `reuseCell` on any unique (`extra == 0`) heap cell
||| overwrites the exact same cell address `a` with 0 new allocations, invariant
||| `liveAllocCount`, 0 RC ops, and the new constructor live at `a`.
public export
0 resetThenReuseZeroAlloc :
  (h : Heap) -> (a : CellAddr) -> (s0, c0, s1, c1 : Nat) -> (f0, f1 : List Val) ->
  lookup a h.cells = Just (CellLive 0 s0 c0 f0) ->
  (h1 : Heap ** (h2 : Heap **
    (resetCell (VCell a) h = Right (VToken (Just a), h1),
     reuseCell (VToken (Just a)) s1 c1 f1 h1 = Right (VCell a, h2),
     lookup a h2.cells = Just (CellLive 0 s1 c1 f1),
     h2.liveAllocCount = h.liveAllocCount,
     h2.allocsMade     = h.allocsMade,
     h2.rcOpsCount     = h.rcOpsCount)))
resetThenReuseZeroAlloc (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a s0 c0 s1 c1 f0 f1 prf =
  let lk1 : (lookup a (setAssoc a (CellToken s0 c0 f0) cs) = Just (CellToken s0 c0 f0))
      lk1 = lookupSetAssocSame eqCellAddrSelf a (CellToken s0 c0 f0) cs
      lk2 : (lookup a (setAssoc a (CellLive 0 s1 c1 f1) (setAssoc a (CellToken s0 c0 f0) cs)) = Just (CellLive 0 s1 c1 f1))
      lk2 = lookupSetAssocSame eqCellAddrSelf a (CellLive 0 s1 c1 f1) (setAssoc a (CellToken s0 c0 f0) cs)
  in (_ ** (_ ** (rewrite prf in Refl, rewrite lk1 in Refl, lk2, Refl, Refl, Refl)))

||| Filling an empty TRMC hole once and immediately taking it yields the exact
||| written value, and double-filling or premature taking fails deterministically.
public export
0 holeFillThenTakeExact :
  (h : Heap) -> (a : HoleAddr) -> (v : Val) ->
  lookup a h.holes = Just HoleEmpty ->
  (h1 : Heap ** (fillHole a v h = Right h1,
                 (h2 : Heap ** takeHole a h1 = Right (v, h2))))
holeFillThenTakeExact (MkHeap nc na nh nm cs as hs ms roots fr tr live made rcOps) a v prf =
  let lk : (lookup a (setAssoc a (HoleFilled v) hs) = Just (HoleFilled v))
      lk = lookupSetAssocSame eqHoleAddrSelf a (HoleFilled v) hs
  in (_ ** (rewrite prf in Refl, (_ ** rewrite lk in Refl)))

public export
0 holePrematureTakeFaults :
  (h : Heap) -> (a : HoleAddr) ->
  lookup a h.holes = Just HoleEmpty ->
  takeHole a h = Left (FaultPrematureHoleRead a)
holePrematureTakeFaults h a prf = rewrite prf in Refl

public export
0 holeDoubleFillFaults :
  (h : Heap) -> (a : HoleAddr) -> (v0, v : Val) ->
  lookup a h.holes = Just (HoleFilled v0) ->
  fillHole a v h = Left (FaultDoubleHoleFill a)
holeDoubleFillFaults h a v0 v prf = rewrite prf in Refl

-- 5. General Niche Layout Round-Trip Proofs & Count-Free Sentinels

0 andFalseR : (b : Bool) -> (b && False) = False
andFalseR False = Refl
andFalseR True  = Refl

-- The two disjoint domains used by tag extraction and reference counting.
public export
0 nichePayload : (payload, atoms, address : Nat) ->
                 (address < atomLimit payload atoms) = False ->
                 decodeNicheWord payload atoms address = payload
nichePayload payload atoms address above = rewrite above in Refl

0 beforeLast : (tag, last : Nat) -> (tag < S last) = True ->
               (tag == last) = False -> (tag < last) = True
beforeLast Z Z _ ne = absurd ne
beforeLast Z (S _) _ _ = Refl
beforeLast (S Z) Z lt _ = absurd lt
beforeLast (S (S _)) Z lt _ = absurd lt
beforeLast (S t) (S n) lt ne = beforeLast t n lt ne

public export
0 atomOrdinal : (payload, atoms, tag : Nat) ->
                (tag < S atoms) = True -> (tag == payload) = False ->
                (tag < atomLimit payload atoms) = True
atomOrdinal u n tag valid distinct with (u == n) proof eq
  _ | False = valid
  _ | True = beforeLast tag n valid
                (replace {p = \k => (tag == k) = False} (equalNatSound u n eq) distinct)

public export
0 nicheAtom : (payload, atoms, tag : Nat) ->
              (tag < S atoms) = True -> (tag == payload) = False ->
              decodeNicheWord payload atoms tag = tag
nicheAtom u n tag valid distinct = rewrite atomOrdinal u n tag valid distinct in Refl

public export
0 nicheZeroUncounted : wordHoldsHeapCell 0 = False
nicheZeroUncounted = Refl

public export
0 nicheOneUncounted : wordHoldsHeapCell 1 = False
nicheOneUncounted = Refl

0 evenDoubleOddFalse : (k : Nat) -> isEvenNat (S (k + k)) = False
evenDoubleOddFalse Z = Refl
evenDoubleOddFalse (S k) = rewrite sym (plusSuccRightSucc k k) in evenDoubleOddFalse k

public export
0 oddSmallBigUncounted : (k : Nat) -> wordHoldsHeapCell (S (k + k)) = False
oddSmallBigUncounted Z = Refl
oddSmallBigUncounted (S k) = rewrite sym (plusSuccRightSucc k k) in evenDoubleOddFalse k

public export
0 staticCountUncounted : (sat : Nat) -> headerIsCounted 0 sat = False
staticCountUncounted _ = Refl

public export
0 saturatedCountUncounted : (sat : Nat) -> headerIsCounted sat sat = False
saturatedCountUncounted Z = Refl
saturatedCountUncounted (S k) =
  rewrite ltIrrefl (S k) in rewrite andFalseR (S k > 0) in Refl
  where
    ltIrrefl : (n : Nat) -> (n < n) = False
    ltIrrefl Z = Refl
    ltIrrefl (S m) = ltIrrefl m

-- 6. Binary `.uir` Wire Codec Bijection Proofs

public export
0 wireByteRoundtrip : (b : Bits8) -> (rest : List Bits8) ->
                      decodeByte (encodeByte b ++ rest) = Right (b, rest)
wireByteRoundtrip _ _ = Refl

public export
0 wireBoolRoundtrip : (b : Bool) -> (rest : List Bits8) ->
                      decodeBool (encodeBool b ++ rest) = Right (b, rest)
wireBoolRoundtrip False _ = Refl
wireBoolRoundtrip True  _ = Refl

public export
0 wireWidthRoundtrip : (w : Width) -> widthFromCode (widthCode w) = Just w
wireWidthRoundtrip W8  = Refl
wireWidthRoundtrip W16 = Refl
wireWidthRoundtrip W32 = Refl
wireWidthRoundtrip W64 = Refl

public export
0 wireSignedRoundtrip : (s : Signedness) -> signedFromCode (signedCode s) = Just s
wireSignedRoundtrip Signed   = Refl
wireSignedRoundtrip Unsigned = Refl

public export
0 wireOwnershipRoundtrip : (m : OwnershipMode) -> ownershipFromCode (ownershipCode m) = Just m
wireOwnershipRoundtrip Borrow = Refl
wireOwnershipRoundtrip Owned  = Refl
wireOwnershipRoundtrip Unique = Refl

public export
0 wirePacked4Roundtrip : (k : Packed4Kind) -> packed4FromCode (packed4Code k) = Just k
wirePacked4Roundtrip P4E2M1 = Refl
wirePacked4Roundtrip P4S4   = Refl
wirePacked4Roundtrip P4U4   = Refl

public export
0 wireAluRoundtrip : (a : AluOp) -> (rest : List Bits8) -> decodeAluOp (encodeAluOp a ++ rest) = Right (a, rest)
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
0 wireCastRoundtrip : (c : CastOp) -> castOpFromCode (castOpCode c) = Just c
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
0 wireGuardRoundtrip : (g : GuardKind) -> guardKindFromCode (guardKindCode g) = Just g
wireGuardRoundtrip GuardNonZero  = Refl
wireGuardRoundtrip GuardInBounds = Refl
wireGuardRoundtrip GuardInRange  = Refl
wireGuardRoundtrip GuardNonEmpty = Refl
wireGuardRoundtrip GuardFinite   = Refl
wireGuardRoundtrip GuardFitsByte = Refl
wireGuardRoundtrip GuardTag      = Refl

public export
0 wireCrashRoundtrip : (c : CrashCause) -> crashCauseFromCode (crashCauseCode c) = Just c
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
0 wireAxisRoundtrip : (a : AxisKind) -> axisKindFromCode (axisKindCode a) = Just a
wireAxisRoundtrip AxisLoop   = Refl
wireAxisRoundtrip AxisUnroll = Refl
wireAxisRoundtrip AxisUpcast = Refl
wireAxisRoundtrip AxisThread = Refl
wireAxisRoundtrip AxisGlobal = Refl
wireAxisRoundtrip AxisLocal  = Refl
wireAxisRoundtrip AxisWarp   = Refl
wireAxisRoundtrip AxisTensor = Refl

public export
0 wireAcOpRoundtrip : (a : AcOp) -> acOpFromCode (acOpCode a) = Just a
wireAcOpRoundtrip AcAdd = Refl
wireAcOpRoundtrip AcMul = Refl
wireAcOpRoundtrip AcMin = Refl
wireAcOpRoundtrip AcMax = Refl
wireAcOpRoundtrip AcAnd = Refl
wireAcOpRoundtrip AcOr  = Refl
wireAcOpRoundtrip AcXor = Refl

public export
0 wireAllocRoundtrip : (a : AllocKind) -> allocKindFromCode (allocKindCode a) = Just a
wireAllocRoundtrip AllocHeapUncounted = Refl
wireAllocRoundtrip AllocHeapObject    = Refl
wireAllocRoundtrip AllocBuffer        = Refl
wireAllocRoundtrip AllocIORef         = Refl
wireAllocRoundtrip AllocArena         = Refl
wireAllocRoundtrip AllocLocal         = Refl
wireAllocRoundtrip AllocShared        = Refl
wireAllocRoundtrip AllocPeer          = Refl
wireAllocRoundtrip AllocBuilder       = Refl
wireAllocRoundtrip AllocCaf           = Refl

public export
0 wireShuffleRoundtrip : (m : ShuffleMode) -> shuffleModeFromCode (shuffleModeCode m) = Just m
wireShuffleRoundtrip ShflXor       = Refl
wireShuffleRoundtrip ShflDown      = Refl
wireShuffleRoundtrip ShflUp        = Refl
wireShuffleRoundtrip ShflIdx       = Refl
wireShuffleRoundtrip ShflBroadcast = Refl

public export
0 wireCacheHintRoundtrip : (c : CacheHint) -> cacheHintFromCode (cacheHintCode c) = Just c
wireCacheHintRoundtrip CacheDefault   = Refl
wireCacheHintRoundtrip CacheStreaming = Refl
wireCacheHintRoundtrip CachePersist   = Refl

public export
0 wireMemScopeRoundtrip : (s : MemScope) -> memScopeFromCode (memScopeCode s) = Just s
wireMemScopeRoundtrip ScopeThread = Refl
wireMemScopeRoundtrip ScopeWarp   = Refl
wireMemScopeRoundtrip ScopeCta    = Refl
wireMemScopeRoundtrip ScopeDevice = Refl
wireMemScopeRoundtrip ScopeSystem = Refl

public export
0 wireSyncRoundtrip : (s : Sync) -> syncFromCode (syncCode s) = Just s
wireSyncRoundtrip FenceThread = Refl
wireSyncRoundtrip FenceDevice = Refl
wireSyncRoundtrip FenceSystem = Refl
wireSyncRoundtrip ArriveWarp  = Refl
wireSyncRoundtrip ArriveCta   = Refl

public export
0 wireDropRoundtrip : (d : DropKind) -> dropKindFromCode (dropKindCode d) = Just d
wireDropRoundtrip DropFull       = Refl
wireDropRoundtrip DropUniqueDeep = Refl
wireDropRoundtrip DropUnshare    = Refl
wireDropRoundtrip DropToken      = Refl
wireDropRoundtrip DropMaybeToken = Refl

public export
0 wireFrameRoundtrip : (f : FrameKind) -> frameKindFromCode (frameKindCode f) = Just f
wireFrameRoundtrip FramePush       = Refl
wireFrameRoundtrip FrameTop        = Refl
wireFrameRoundtrip FramePop        = Refl
wireFrameRoundtrip FrameFieldLoad  = Refl
wireFrameRoundtrip FrameFieldStore = Refl

public export
0 wireRgnKindRoundtrip : (r : RegionKind) -> rgnKindFromCode (rgnKindCode r) = Just r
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

-- 7. Phase Boundaries and Universal `TypeEnv` Reachability/Closure Theorems

public export
0 closuresGonePostDefunc : (allowedInPhase PhPostDefunc OpLambda = False,
                            allowedInPhase PhPostDefunc OpApply  = False)
closuresGonePostDefunc = (Refl, Refl)

public export
0 arrayBuildOwnsInitialization :
  (allowedInPhase PhPostFrames OpArrayBuild = True,
   opRole OpArrayBuild = RoleStmt, opCanHashCons OpArrayBuild = False,
   opAllocates OpArrayBuild = True, opInvalidatesHeapReads OpArrayBuild = True)
arrayBuildOwnsInitialization = (Refl, Refl, Refl, Refl, Refl)

public export
0 memoBeforeOwnership :
  (allowedInPhase PhPostArrays OpMemoDelay = True, allowedInPhase PhPostArrays OpMemoForce = True)
memoBeforeOwnership = (Refl, Refl)

public export
0 memoAbsentAfterOwnership :
  (allowedInPhase PhPostMemory OpMemoDelay = False, allowedInPhase PhPostMemory OpMemoForce = False,
   allowedInPhase PhPostTRMC OpMemoDelay = False, allowedInPhase PhPostTRMC OpMemoForce = False,
   allowedInPhase PhPostFrames OpMemoDelay = False, allowedInPhase PhPostFrames OpMemoForce = False)
memoAbsentAfterOwnership = (Refl, Refl, Refl, Refl, Refl, Refl)

public export
0 rcAbsentPreMemory : (allowedInPhase PhPostArrays OpDup      = False,
                       allowedInPhase PhPostArrays OpDrop     = False,
                       allowedInPhase PhPostArrays OpIsUnique = False,
                       allowedInPhase PhPostArrays OpReset    = False,
                       allowedInPhase PhPostArrays OpReuse    = False)
rcAbsentPreMemory = (Refl, Refl, Refl, Refl, Refl)

public export
0 holesStartAtTRMC : (allowedInPhase PhPostMemory OpHole = False,
                      allowedInPhase PhPostTRMC OpHole = True,
                      allowedInPhase PhPostFrames OpHole = True)
holesStartAtTRMC = (Refl, Refl, Refl)

public export
0 framesAbsentPreFrames : allowedInPhase PhPostTRMC OpFrameOp = False
framesAbsentPreFrames = Refl

-- Universal soundness, undeclared-sum conservativity, and field-closure theorems
-- over arbitrary `e : TypeEnv` (including mutual recursion and arbitrary cycles).

||| Inductive witness that type `t` reaches an obstruction under reachability
||| policy `k` in environment `e`.
public export
data Obstructed : Reachability -> TypeEnv -> Ty -> Type where
  ObsLocalClosure  : Obstructed LocalOnly    e (TClosure cid)
  ObsLocalBuffer   : Obstructed LocalOnly    e TBuffer
  ObsLocalIORef    : Obstructed LocalOnly    e (TIORef a)
  ObsLocalIOArray  : Obstructed LocalOnly    e (TIOArray a)
  ObsLocalHolePtr  : Obstructed LocalOnly    e (THolePtr a)
  ObsLocalReuseTok : Obstructed LocalOnly    e TReuseTok
  ObsPromLArray    : Obstructed PromisedCell e (TLArray rk a)
  ObsPromClosure   : Obstructed PromisedCell e (TClosure cid)
  ObsUndeclared    : {0 sid : _} -> lookupSum sid e.sums = Nothing ->
                     Obstructed k e (TSum sid)
  ObsSumPromised   : {0 sid : _} -> {0 sm : SumMeta} ->
                     lookupSum sid e.sums = Just sm -> sm.hasInPlacePromise = True ->
                     Obstructed PromisedCell e (TSum sid)
  ObsSumField      : {0 sid : _} -> {0 sm : SumMeta} -> {0 fs : List Ty} -> {0 f : Ty} ->
                     lookupSum sid e.sums = Just sm -> Elem fs sm.ctors -> Elem f fs ->
                     Obstructed k e f -> Obstructed k e (TSum sid)
  ObsProd          : {0 xs : List Ty} -> {0 x : Ty} ->
                     Elem x xs -> Obstructed k e x -> Obstructed k e (TProd xs)
  ObsArray         : Obstructed k e t -> Obstructed k e (TArray rk t)
  ObsLocalLArray   : Obstructed LocalOnly e t -> Obstructed LocalOnly e (TLArray rk t)
  ObsVec           : Obstructed k e t -> Obstructed k e (TVec n t)
  ObsMemo          : Obstructed k e t -> Obstructed k e (TMemo t)

0 SumId : Type
SumId = Nat

0 SumSet : Type
SumSet = List SumId

0 splitBool : (b : Bool) -> Either (b = True) (b = False)
splitBool True  = Left Refl
splitBool False = Right Refl

0 SubList : SumSet -> SumSet -> Type
SubList xs ys = (x : SumId) -> elem x xs = True -> elem x ys = True

0 subRefl : {0 xs : SumSet} -> SubList xs xs
subRefl _ h = h

0 subTrans : {0 xs, ys, zs : SumSet} -> SubList xs ys -> SubList ys zs -> SubList xs zs
subTrans f g x h = g x (f x h)

0 orTrueR : (b : Bool) -> (b || True) = True
orTrueR False = Refl
orTrueR True  = Refl

0 elemConsHead : (s : SumId) -> (xs : SumSet) -> elem s (s :: xs) = True
elemConsHead s xs = rewrite equalNatSelf s in Refl

0 elemConsTail : (s : SumId) -> (xs : SumSet) -> SubList xs (s :: xs)
elemConsTail s xs x h = rewrite h in orTrueR (equalNat x s)

0 elemConsSplit : (s, x : SumId) -> (xs : SumSet) ->
                  elem x (s :: xs) = True -> elem x xs = False -> x = s
elemConsSplit s x xs hIn hOut with (equalNat x s) proof eq
  _ | True  = equalNatSound x s eq
  _ | False = absurd (trans (sym hIn) hOut)

0 SafeTy : Reachability -> SumSet -> Ty -> Type
0 SafeFields : Reachability -> SumSet -> List Ty -> Type

SafeTy _                  _  TUnit           = ()
SafeTy _                  _  TBool           = ()
SafeTy _                  _  (TInt _ _)      = ()
SafeTy _                  _  TF64            = ()
SafeTy _                  _  TChar           = ()
SafeTy _                  _  TBig            = ()
SafeTy _                  _  TStr            = ()
SafeTy _                  _  TBuilder        = ()
SafeTy _                  _  TF32            = ()
SafeTy _                  _  TF16            = ()
SafeTy _                  _  TBF16           = ()
SafeTy _                  _  TF8E4M3         = ()
SafeTy _                  _  TF8E5M2         = ()
SafeTy _                  _  (TPacked4 _)    = ()
SafeTy _                  _  (TFin _)        = ()
SafeTy _                  ok (TSum sid)      = elem sid ok = True
SafeTy k                  ok (TProd xs)      = SafeFields k ok xs
SafeTy k                  ok (TArray _ t)    = SafeTy k ok t
SafeTy k                  ok (TVec _ t)      = SafeTy k ok t
SafeTy k                  ok (TMemo t)       = SafeTy k ok t
SafeTy PromisedCell       _  (TLArray _ _)   = Void
SafeTy LocalOnly          ok (TLArray _ t)   = SafeTy LocalOnly ok t
SafeTy (Undeclared known) ok (TLArray _ t)   = SafeTy (Undeclared known) ok t
SafeTy (Undeclared known) ok (TIORef t)      = SafeTy (Undeclared known) ok t
SafeTy (Undeclared known) ok (TIOArray t)    = SafeTy (Undeclared known) ok t
SafeTy (Undeclared known) ok (THolePtr t)    = SafeTy (Undeclared known) ok t
SafeTy (Undeclared known) _  (TClosure cid)  = known cid = True
SafeTy LocalOnly          _  (TClosure _)    = Void
SafeTy PromisedCell       _  (TClosure _)    = Void
SafeTy LocalOnly          _  TBuffer         = Void
SafeTy LocalOnly          _  (TIORef _)      = Void
SafeTy LocalOnly          _  (TIOArray _)    = Void
SafeTy LocalOnly          _  (THolePtr _)    = Void
SafeTy LocalOnly          _  TReuseTok       = Void
SafeTy PromisedCell       _  TBuffer         = ()
SafeTy PromisedCell       _  (TIORef _)      = ()
SafeTy PromisedCell       _  (TIOArray _)    = ()
SafeTy PromisedCell       _  (THolePtr _)    = ()
SafeTy PromisedCell       _  TReuseTok       = ()
SafeTy (Undeclared _)     _  TBuffer         = ()
SafeTy (Undeclared _)     _  TReuseTok       = ()

SafeFields _ _  []        = ()
SafeFields k ok (x :: xs) = (SafeTy k ok x, SafeFields k ok xs)

0 SafeCtors : Reachability -> SumSet -> List (List Ty) -> Type
SafeCtors _ _  []           = ()
SafeCtors k ok (fs :: rest) = (SafeFields k ok fs, SafeCtors k ok rest)

0 SumSafe : Reachability -> SumSet -> SumMeta -> Type
SumSafe PromisedCell ok sm = (sm.hasInPlacePromise = False, SafeCtors PromisedCell ok sm.ctors)
SumSafe k            ok sm = SafeCtors k ok sm.ctors

0 SumVerified : Reachability -> TypeEnv -> SumSet -> SumId -> Type
SumVerified k e ok sid = (sm : SumMeta ** (lookupSum sid e.sums = Just sm, SumSafe k ok sm))

0 ClosedDelta : Reachability -> TypeEnv -> SumSet -> SumSet -> Type
ClosedDelta k e s0 s1 =
  (SubList s0 s1, (x : SumId) -> elem x s1 = True -> elem x s0 = False -> SumVerified k e s1 x)

0 safeTyMono : (k : Reachability) -> {0 s1, s2 : SumSet} -> SubList s1 s2 -> (t : Ty) -> SafeTy k s1 t -> SafeTy k s2 t
0 safeFieldsMono : (k : Reachability) -> {0 s1, s2 : SumSet} -> SubList s1 s2 -> (xs : List Ty) -> SafeFields k s1 xs -> SafeFields k s2 xs

safeTyMono _                  sub (TSum sid)      h = sub sid h
safeTyMono k                  sub (TProd xs)      h = safeFieldsMono k sub xs h
safeTyMono k                  sub (TArray _ t)    h = safeTyMono k sub t h
safeTyMono PromisedCell       _   (TLArray _ _)   h = h
safeTyMono LocalOnly          sub (TLArray _ t)   h = safeTyMono LocalOnly sub t h
safeTyMono (Undeclared known) sub (TLArray _ t)   h = safeTyMono (Undeclared known) sub t h
safeTyMono k                  sub (TVec _ t)      h = safeTyMono k sub t h
safeTyMono k                  sub (TMemo t)       h = safeTyMono k sub t h
safeTyMono (Undeclared known) sub (TIORef t)      h = safeTyMono (Undeclared known) sub t h
safeTyMono (Undeclared known) sub (TIOArray t)    h = safeTyMono (Undeclared known) sub t h
safeTyMono (Undeclared known) sub (THolePtr t)    h = safeTyMono (Undeclared known) sub t h
safeTyMono (Undeclared known) _   (TClosure _)    h = h
safeTyMono LocalOnly          _   (TClosure _)    h = h
safeTyMono PromisedCell       _   (TClosure _)    h = h
safeTyMono LocalOnly          _   TBuffer         h = h
safeTyMono LocalOnly          _   (TIORef _)      h = h
safeTyMono LocalOnly          _   (TIOArray _)    h = h
safeTyMono LocalOnly          _   (THolePtr _)    h = h
safeTyMono LocalOnly          _   TReuseTok       h = h
safeTyMono PromisedCell       _   TBuffer         h = h
safeTyMono PromisedCell       _   (TIORef _)      h = h
safeTyMono PromisedCell       _   (TIOArray _)    h = h
safeTyMono PromisedCell       _   (THolePtr _)    h = h
safeTyMono PromisedCell       _   TReuseTok       h = h
safeTyMono (Undeclared _)     _   TBuffer         h = h
safeTyMono (Undeclared _)     _   TReuseTok       h = h
safeTyMono _                  _   TUnit           h = h
safeTyMono _                  _   TBool           h = h
safeTyMono _                  _   (TInt _ _)      h = h
safeTyMono _                  _   TF64            h = h
safeTyMono _                  _   TChar           h = h
safeTyMono _                  _   TBig            h = h
safeTyMono _                  _   TStr            h = h
safeTyMono _                  _   TBuilder        h = h
safeTyMono _                  _   TF32            h = h
safeTyMono _                  _   TF16            h = h
safeTyMono _                  _   TBF16           h = h
safeTyMono _                  _   TF8E4M3         h = h
safeTyMono _                  _   TF8E5M2         h = h
safeTyMono _                  _   (TPacked4 _)    h = h
safeTyMono _                  _   (TFin _)        h = h

safeFieldsMono _ _   []        ()       = ()
safeFieldsMono k sub (x :: xs) (hx, hxs) = (safeTyMono k sub x hx, safeFieldsMono k sub xs hxs)

0 safeCtorsMono : (k : Reachability) -> {0 s1, s2 : SumSet} -> SubList s1 s2 -> (cs : List (List Ty)) ->
                  SafeCtors k s1 cs -> SafeCtors k s2 cs
safeCtorsMono _ _   []           ()       = ()
safeCtorsMono k sub (fs :: rest) (hf, hr) = (safeFieldsMono k sub fs hf, safeCtorsMono k sub rest hr)

0 sumSafeMono : (k : Reachability) -> {0 s1, s2 : SumSet} -> SubList s1 s2 -> (sm : SumMeta) ->
                SumSafe k s1 sm -> SumSafe k s2 sm
sumSafeMono PromisedCell       sub sm (np, cs) = (np, safeCtorsMono PromisedCell sub sm.ctors cs)
sumSafeMono LocalOnly          sub sm cs       = safeCtorsMono LocalOnly sub sm.ctors cs
sumSafeMono (Undeclared known) sub sm cs       = safeCtorsMono (Undeclared known) sub sm.ctors cs

0 sumVerifiedMono : (k : Reachability) -> (e : TypeEnv) -> {0 s1, s2 : SumSet} -> SubList s1 s2 ->
                    {0 sid : SumId} -> SumVerified k e s1 sid -> SumVerified k e s2 sid
sumVerifiedMono k e sub (sm ** (lk, sf)) = (sm ** (lk, sumSafeMono k sub sm sf))

0 closedDeltaRefl : {0 k : Reachability} -> {0 e : TypeEnv} -> {0 s : SumSet} -> ClosedDelta k e s s
closedDeltaRefl = (subRefl, \_, hT, hF => absurd (trans (sym hT) hF))

0 closedDeltaTrans : (k : Reachability) -> (e : TypeEnv) -> {0 s0, s1, s2 : SumSet} ->
                     ClosedDelta k e s0 s1 -> ClosedDelta k e s1 s2 -> ClosedDelta k e s0 s2
closedDeltaTrans k e (sub01, d01) (sub12, d12) =
  (subTrans sub01 sub12, \x, hx2, hx0 =>
    case splitBool (elem x s1) of
      Left  hx1T => sumVerifiedMono k e sub12 (d01 x hx1T hx0)
      Right hx1F => d12 x hx2 hx1F)

0 inspectScalarClosed : (k : Reachability) -> (e : TypeEnv) ->
                        (visit : SumId -> SumSet -> Maybe SumSet) ->
                        (t : Ty) -> (s0, s1 : SumSet) ->
                        SafeTy k s1 t ->
                        inspectTy LocalOnly visit t s0 = Just s0 ->
                        inspectTy PromisedCell visit t s0 = Just s0 ->
                        ((fn : SumId -> Bool) -> inspectTy (Undeclared fn) visit t s0 = Just s0) ->
                        inspectTy k visit t s0 = Just s1 ->
                        (SafeTy k s1 t, ClosedDelta k e s0 s1)
inspectScalarClosed LocalOnly      e _ _ s0 s1 sf p _ _ prf =
  case trans (sym p) prf of Refl => (sf, closedDeltaRefl {k = LocalOnly} {e})
inspectScalarClosed PromisedCell   e _ _ s0 s1 sf _ p _ prf =
  case trans (sym p) prf of Refl => (sf, closedDeltaRefl {k = PromisedCell} {e})
inspectScalarClosed (Undeclared f) e _ _ s0 s1 sf _ _ p prf =
  case trans (sym (p f)) prf of Refl => (sf, closedDeltaRefl {k = Undeclared f} {e})

0 inspectTyClosed : (k : Reachability) -> (e : TypeEnv) ->
                    (visit : SumId -> SumSet -> Maybe SumSet) ->
                    ((sid : SumId) -> (s0, s1 : SumSet) -> visit sid s0 = Just s1 -> (elem sid s1 = True, ClosedDelta k e s0 s1)) ->
                    (t : Ty) -> (s0, s1 : SumSet) -> inspectTy k visit t s0 = Just s1 ->
                    (SafeTy k s1 t, ClosedDelta k e s0 s1)
0 inspectFieldsClosed : (k : Reachability) -> (e : TypeEnv) ->
                        (visit : SumId -> SumSet -> Maybe SumSet) ->
                        ((sid : SumId) -> (s0, s1 : SumSet) -> visit sid s0 = Just s1 -> (elem sid s1 = True, ClosedDelta k e s0 s1)) ->
                        (xs : List Ty) -> (s0, s1 : SumSet) -> inspectFields k visit xs s0 = Just s1 ->
                        (SafeFields k s1 xs, ClosedDelta k e s0 s1)

inspectTyClosed _                  _ _     vOk (TSum sid)      s0 s1 prf = vOk sid s0 s1 prf
inspectTyClosed k                  e visit vOk (TProd xs)      s0 s1 prf = inspectFieldsClosed k e visit vOk xs s0 s1 prf
inspectTyClosed k                  e visit vOk (TArray _ t)    s0 s1 prf = inspectTyClosed k e visit vOk t s0 s1 prf
inspectTyClosed PromisedCell       _ _     _   (TLArray _ _)   _  _  prf = absurd prf
inspectTyClosed LocalOnly          e visit vOk (TLArray _ t)   s0 s1 prf = inspectTyClosed LocalOnly e visit vOk t s0 s1 prf
inspectTyClosed (Undeclared known) e visit vOk (TLArray _ t)   s0 s1 prf = inspectTyClosed (Undeclared known) e visit vOk t s0 s1 prf
inspectTyClosed PromisedCell       e visit vOk (TVec _ t)      s0 s1 prf = inspectTyClosed PromisedCell e visit vOk t s0 s1 prf
inspectTyClosed LocalOnly          e visit vOk (TVec _ t)      s0 s1 prf = inspectTyClosed LocalOnly e visit vOk t s0 s1 prf
inspectTyClosed (Undeclared known) e visit vOk (TVec _ t)      s0 s1 prf = inspectTyClosed (Undeclared known) e visit vOk t s0 s1 prf
inspectTyClosed PromisedCell       e visit vOk (TMemo t)       s0 s1 prf = inspectTyClosed PromisedCell e visit vOk t s0 s1 prf
inspectTyClosed LocalOnly          e visit vOk (TMemo t)       s0 s1 prf = inspectTyClosed LocalOnly e visit vOk t s0 s1 prf
inspectTyClosed (Undeclared known) e visit vOk (TMemo t)       s0 s1 prf = inspectTyClosed (Undeclared known) e visit vOk t s0 s1 prf
inspectTyClosed (Undeclared known) e visit vOk (TIORef t)      s0 s1 prf = inspectTyClosed (Undeclared known) e visit vOk t s0 s1 prf
inspectTyClosed (Undeclared known) e visit vOk (TIOArray t)    s0 s1 prf = inspectTyClosed (Undeclared known) e visit vOk t s0 s1 prf
inspectTyClosed (Undeclared known) e visit vOk (THolePtr t)    s0 s1 prf = inspectTyClosed (Undeclared known) e visit vOk t s0 s1 prf
inspectTyClosed (Undeclared known) e _     _   (TClosure cid)  s0 s1 prf with (known cid) proof kc
  _ | True  = case prf of Refl => (Refl, closedDeltaRefl {k = Undeclared known} {e})
  _ | False = absurd prf
inspectTyClosed LocalOnly          _ _     _   (TClosure _)    _  _  prf = absurd prf
inspectTyClosed PromisedCell       _ _     _   (TClosure _)    _  _  prf = absurd prf
inspectTyClosed LocalOnly          _ _     _   TBuffer         _  _  prf = absurd prf
inspectTyClosed LocalOnly          _ _     _   (TIORef _)      _  _  prf = absurd prf
inspectTyClosed LocalOnly          _ _     _   (TIOArray _)    _  _  prf = absurd prf
inspectTyClosed LocalOnly          _ _     _   (THolePtr _)    _  _  prf = absurd prf
inspectTyClosed LocalOnly          _ _     _   TReuseTok       _  _  prf = absurd prf
inspectTyClosed PromisedCell       e _     _   TBuffer         s0 s0 Refl = ((), closedDeltaRefl {k = PromisedCell} {e})
inspectTyClosed PromisedCell       e _     _   (TIORef _)      s0 s0 Refl = ((), closedDeltaRefl {k = PromisedCell} {e})
inspectTyClosed PromisedCell       e _     _   (TIOArray _)    s0 s0 Refl = ((), closedDeltaRefl {k = PromisedCell} {e})
inspectTyClosed PromisedCell       e _     _   (THolePtr _)    s0 s0 Refl = ((), closedDeltaRefl {k = PromisedCell} {e})
inspectTyClosed PromisedCell       e _     _   TReuseTok       s0 s0 Refl = ((), closedDeltaRefl {k = PromisedCell} {e})
inspectTyClosed (Undeclared f)     e _     _   TBuffer         s0 s0 Refl = ((), closedDeltaRefl {k = Undeclared f} {e})
inspectTyClosed (Undeclared f)     e _     _   TReuseTok       s0 s0 Refl = ((), closedDeltaRefl {k = Undeclared f} {e})
inspectTyClosed k                  e visit _   TUnit           s0 s1 prf = inspectScalarClosed k e visit TUnit        s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TBool           s0 s1 prf = inspectScalarClosed k e visit TBool        s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   (TInt w sg)     s0 s1 prf = inspectScalarClosed k e visit (TInt w sg)  s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TF64            s0 s1 prf = inspectScalarClosed k e visit TF64         s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TChar           s0 s1 prf = inspectScalarClosed k e visit TChar        s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TBig            s0 s1 prf = inspectScalarClosed k e visit TBig         s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TStr            s0 s1 prf = inspectScalarClosed k e visit TStr         s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TBuilder        s0 s1 prf = inspectScalarClosed k e visit TBuilder     s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TF32            s0 s1 prf = inspectScalarClosed k e visit TF32         s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TF16            s0 s1 prf = inspectScalarClosed k e visit TF16         s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TBF16           s0 s1 prf = inspectScalarClosed k e visit TBF16        s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TF8E4M3         s0 s1 prf = inspectScalarClosed k e visit TF8E4M3      s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   TF8E5M2         s0 s1 prf = inspectScalarClosed k e visit TF8E5M2      s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   (TPacked4 pk)   s0 s1 prf = inspectScalarClosed k e visit (TPacked4 pk) s0 s1 () Refl Refl (\_ => Refl) prf
inspectTyClosed k                  e visit _   (TFin b)        s0 s1 prf = inspectScalarClosed k e visit (TFin b)      s0 s1 () Refl Refl (\_ => Refl) prf

inspectFieldsClosed _ _ _     _   []        s0 s0 Refl = ((), closedDeltaRefl)
inspectFieldsClosed k e visit vOk (x :: xs) s0 s2 prf with (inspectTy k visit x s0) proof hx
  _ | Nothing = absurd prf
  _ | Just s1 =
    let (sfX, d01)  = inspectTyClosed k e visit vOk x s0 s1 hx
        (sfXs, d12) = inspectFieldsClosed k e visit vOk xs s1 s2 prf
    in ((safeTyMono k (fst d12) x sfX, sfXs), closedDeltaTrans k e d01 d12)

0 inspectCtorsClosed : (k : Reachability) -> (e : TypeEnv) ->
                       (visit : SumId -> SumSet -> Maybe SumSet) ->
                       ((sid : SumId) -> (s0, s1 : SumSet) -> visit sid s0 = Just s1 -> (elem sid s1 = True, ClosedDelta k e s0 s1)) ->
                       (cs : List (List Ty)) -> (s0, s1 : SumSet) -> inspectCtors k visit cs s0 = Just s1 ->
                       (SafeCtors k s1 cs, ClosedDelta k e s0 s1)
inspectCtorsClosed _ _ _     _   []           s0 s0 Refl = ((), closedDeltaRefl)
inspectCtorsClosed k e visit vOk (fs :: rest) s0 s2 prf with (inspectFields k visit fs s0) proof hf
  _ | Nothing = absurd prf
  _ | Just s1 =
    let (sfF, d01) = inspectFieldsClosed k e visit vOk fs s0 s1 hf
        (sfR, d12) = inspectCtorsClosed k e visit vOk rest s1 s2 prf
    in ((safeFieldsMono k (fst d12) fs sfF, sfR), closedDeltaTrans k e d01 d12)

0 inspectSumClosed : (k : Reachability) -> (e : TypeEnv) ->
                     (visit : SumId -> SumSet -> Maybe SumSet) ->
                     ((sid : SumId) -> (s0, s1 : SumSet) -> visit sid s0 = Just s1 -> (elem sid s1 = True, ClosedDelta k e s0 s1)) ->
                     (sm : SumMeta) -> (s0, s1 : SumSet) -> inspectSum k visit sm s0 = Just s1 ->
                     (SumSafe k s1 sm, ClosedDelta k e s0 s1)
inspectSumClosed PromisedCell e visit vOk sm s0 s1 prf with (sm.hasInPlacePromise)
  _ | True  = absurd prf
  _ | False =
    let (sfC, dl) = inspectCtorsClosed PromisedCell e visit vOk sm.ctors s0 s1 prf
    in ((Refl, sfC), dl)
inspectSumClosed LocalOnly e visit vOk sm s0 s1 prf =
  inspectCtorsClosed LocalOnly e visit vOk sm.ctors s0 s1 prf
inspectSumClosed (Undeclared known) e visit vOk sm s0 s1 prf =
  inspectCtorsClosed (Undeclared known) e visit vOk sm.ctors s0 s1 prf

0 visitSumClosed : (k : Reachability) -> (e : TypeEnv) -> (rem : List SumMeta) ->
                   (sid : SumId) -> (s0, s1 : SumSet) -> visitSum k e rem sid s0 = Just s1 ->
                   (elem sid s1 = True, ClosedDelta k e s0 s1)
visitSumClosed _ _ [] sid s0 s1 prf with (elem sid s0) proof hIn
  _ | True  = case prf of Refl => (hIn, closedDeltaRefl)
  _ | False = absurd prf
visitSumClosed k e (_ :: rest) sid s0 s1 prf with (elem sid s0) proof hIn
  _ | True  = case prf of Refl => (hIn, closedDeltaRefl)
  _ | False with (lookupSum sid e.sums) proof lk
    _ | Nothing = absurd prf
    _ | Just sm =
      let (sfSm, (sub1, d1)) = inspectSumClosed k e (visitSum k e rest) (visitSumClosed k e rest) sm (sid :: s0) s1 prf
          sub0 : SubList s0 s1
          sub0 = subTrans {ys = sid :: s0} (elemConsTail sid s0) sub1
          d0 : (x : SumId) -> elem x s1 = True -> elem x s0 = False -> SumVerified k e s1 x
          d0 x hx1 hx0 =
            case splitBool (elem x (sid :: s0)) of
              Right hxOut => d1 x hx1 hxOut
              Left  hxIn  => rewrite elemConsSplit sid x s0 hxIn hx0 in (sm ** (lk, sfSm))
      in (sub1 sid (elemConsHead sid s0), (sub0, d0))

0 elemSafeFields : {0 k : Reachability} -> {0 ok : SumSet} -> {0 xs : List Ty} -> {0 x : Ty} ->
                   SafeFields k ok xs -> Elem x xs -> SafeTy k ok x
elemSafeFields (hx, _)   Here      = hx
elemSafeFields (_,  hxs) (There e) = elemSafeFields hxs e

0 elemSafeCtors : {0 k : Reachability} -> {0 ok : SumSet} -> {0 cs : List (List Ty)} -> {0 fs : List Ty} ->
                  SafeCtors k ok cs -> Elem fs cs -> SafeFields k ok fs
elemSafeCtors (hf, _)  Here      = hf
elemSafeCtors (_,  hr) (There e) = elemSafeCtors hr e

0 sumSafeCtors : {0 k : Reachability} -> {0 ok : SumSet} -> {0 sm : SumMeta} ->
                 SumSafe k ok sm -> SafeCtors k ok sm.ctors
sumSafeCtors {k = PromisedCell} (_, cs) = cs
sumSafeCtors {k = LocalOnly}    cs      = cs
sumSafeCtors {k = Undeclared _} cs      = cs

0 obstructedRefutesSafe : {0 k : Reachability} -> {0 e : TypeEnv} -> {0 ok : SumSet} -> {0 t : Ty} ->
                          ((s : SumId) -> elem s ok = True -> SumVerified k e ok s) ->
                          SafeTy k ok t -> Obstructed k e t -> Void
obstructedRefutesSafe _      safe ObsLocalClosure  = safe
obstructedRefutesSafe _      safe ObsLocalBuffer   = safe
obstructedRefutesSafe _      safe ObsLocalIORef    = safe
obstructedRefutesSafe _      safe ObsLocalIOArray  = safe
obstructedRefutesSafe _      safe ObsLocalHolePtr  = safe
obstructedRefutesSafe _      safe ObsLocalReuseTok = safe
obstructedRefutesSafe _      safe ObsPromLArray    = safe
obstructedRefutesSafe _      safe ObsPromClosure   = safe
obstructedRefutesSafe closed safe (ObsUndeclared {sid} missing) =
  let (_ ** (lk, _)) = closed sid safe
  in absurd (trans (sym lk) missing)
obstructedRefutesSafe closed safe (ObsSumPromised {sid} lk promT) =
  let (_ ** (lk', (promF, _))) = closed sid safe
  in case trans (sym lk') lk of
       Refl => absurd (trans (sym promF) promT)
obstructedRefutesSafe closed safe (ObsSumField {sid} lk cIn fIn obsF) =
  let (_ ** (lk', sfSm)) = closed sid safe
  in case trans (sym lk') lk of
       Refl =>
         let sfF = elemSafeFields (elemSafeCtors (sumSafeCtors sfSm) cIn) fIn
         in obstructedRefutesSafe closed sfF obsF
obstructedRefutesSafe closed safe (ObsProd xIn obsX) =
  obstructedRefutesSafe closed (elemSafeFields safe xIn) obsX
obstructedRefutesSafe closed safe (ObsArray obsT)       = obstructedRefutesSafe closed safe obsT
obstructedRefutesSafe closed safe (ObsLocalLArray obsT) = obstructedRefutesSafe closed safe obsT
obstructedRefutesSafe closed safe (ObsVec obsT)         = obstructedRefutesSafe closed safe obsT
obstructedRefutesSafe closed safe (ObsMemo obsT)        = obstructedRefutesSafe closed safe obsT

0 inspectTyObstructedNothing : (k : Reachability) -> (e : TypeEnv) -> (t : Ty) ->
                               Obstructed k e t -> inspectTy k (visitSum k e e.sums) t [] = Nothing
inspectTyObstructedNothing k e t obs with (inspectTy k (visitSum k e e.sums) t []) proof res
  _ | Nothing = Refl
  _ | Just ok =
    let (sfT, (_, d)) = inspectTyClosed k e (visitSum k e e.sums) (visitSumClosed k e e.sums) t [] ok res
    in void (obstructedRefutesSafe (\s, hs => d s hs Refl) sfT obs)

||| Universal soundness of `isSendTy`: any type reaching a local-only or undeclared
||| obstruction in an arbitrary `TypeEnv` is rejected (`isSendTy e t = False`).
export
0 isSendTyObstructedFalse : (e : TypeEnv) -> (t : Ty) ->
                            Obstructed LocalOnly e t -> isSendTy e t = False
isSendTyObstructedFalse e t obs =
  rewrite inspectTyObstructedNothing LocalOnly e t obs in Refl

||| Universal soundness of `coveredPromise`: any type reaching a linear array,
||| closure, in-place-promised sum, or undeclared sum in an arbitrary `TypeEnv`
||| is conservatively flagged (`coveredPromise e t = True`).
export
0 coveredPromiseObstructedTrue : (e : TypeEnv) -> (t : Ty) ->
                                 Obstructed PromisedCell e t -> coveredPromise e t = True
coveredPromiseObstructedTrue e t obs =
  rewrite inspectTyObstructedNothing PromisedCell e t obs in Refl

||| Universal undeclared-sum conservativity for EVERY `TypeEnv` and EVERY
||| undeclared `sumId`: never `Send`, always treated as promise-covered.
export
0 undeclaredSumConservativity : (e : TypeEnv) -> {0 sid : _} ->
                                lookupSum sid e.sums = Nothing ->
                                (isSendTy e (TSum sid) = False,
                                 coveredPromise e (TSum sid) = True)
undeclaredSumConservativity e missing =
  (isSendTyObstructedFalse e (TSum sid) (ObsUndeclared missing),
   coveredPromiseObstructedTrue e (TSum sid) (ObsUndeclared missing))

-- Universal field-closure completeness for closed obstruction-free sets

0 unseenCount : List SumMeta -> SumSet -> Nat
unseenCount [] _ = 0
unseenCount (sm :: rest) seen =
  (if elem sm.sumId seen then 0 else 1) + unseenCount rest seen

0 unseenEmpty : (xs : List SumMeta) -> unseenCount xs [] = length xs
unseenEmpty []        = Refl
unseenEmpty (_ :: xs) = cong S (unseenEmpty xs)

0 unseenMono : (xs : List SumMeta) -> (s1, s2 : SumSet) -> SubList s1 s2 ->
               LTE (unseenCount xs s2) (unseenCount xs s1)
unseenMono [] _ _ _ = LTEZero
unseenMono (sm :: rest) s1 s2 sub with (elem sm.sumId s1) proof h1
  _ | True  =
    rewrite sub sm.sumId h1 in unseenMono rest s1 s2 sub
  _ | False with (elem sm.sumId s2)
    _ | True  = lteSuccRight (unseenMono rest s1 s2 sub)
    _ | False = LTESucc (unseenMono rest s1 s2 sub)

0 unseenStrictDrop : (xs : List SumMeta) -> {0 sid : SumId} -> (sm : SumMeta) -> (seen : SumSet) ->
                     lookupSum sid xs = Just sm -> elem sid seen = False ->
                     LTE (S (unseenCount xs (sid :: seen))) (unseenCount xs seen)
unseenStrictDrop [] _ _ lk _ = absurd lk
unseenStrictDrop (m :: rest) {sid} sm seen lk notIn with (equalNat m.sumId sid) proof eq
  _ | True =
    let idEq : (m.sumId = sid)
        idEq = equalNatSound m.sumId sid eq
    in rewrite idEq in
       rewrite notIn in
       LTESucc (unseenMono rest seen (sid :: seen) (elemConsTail sid seen))
  _ | False with (elem m.sumId seen)
    _ | True  = unseenStrictDrop rest sm seen lk notIn
    _ | False = LTESucc (unseenStrictDrop rest sm seen lk notIn)

0 inspectScalarSucceeds : (k : Reachability) -> (visit : SumId -> SumSet -> Maybe SumSet) ->
                          (t : Ty) -> (s0 : SumSet) ->
                          inspectTy LocalOnly visit t s0 = Just s0 ->
                          inspectTy PromisedCell visit t s0 = Just s0 ->
                          ((fn : SumId -> Bool) -> inspectTy (Undeclared fn) visit t s0 = Just s0) ->
                          (s1 : SumSet ** (inspectTy k visit t s0 = Just s1, SubList s0 s1))
inspectScalarSucceeds LocalOnly      _ _ s0 p _ _ = (s0 ** (p, subRefl))
inspectScalarSucceeds PromisedCell   _ _ s0 _ p _ = (s0 ** (p, subRefl))
inspectScalarSucceeds (Undeclared f) _ _ s0 _ _ p = (s0 ** (p f, subRefl))

0 inspectTySucceeds : (k : Reachability) -> (e : TypeEnv) -> {0 ok : SumSet} -> {0 bound : SumId} ->
                      (visit : SumId -> SumSet -> Maybe SumSet) ->
                      ((sid : SumId) -> (s0 : SumSet) -> LTE (unseenCount e.sums s0) bound -> elem sid ok = True ->
                        (s1 : SumSet ** (visit sid s0 = Just s1, SubList s0 s1))) ->
                      (t : Ty) -> (s0 : SumSet) -> LTE (unseenCount e.sums s0) bound -> SafeTy k ok t ->
                      (s1 : SumSet ** (inspectTy k visit t s0 = Just s1, SubList s0 s1))
0 inspectFieldsSucceeds : (k : Reachability) -> (e : TypeEnv) -> {0 ok : SumSet} -> {0 bound : SumId} ->
                          (visit : SumId -> SumSet -> Maybe SumSet) ->
                          ((sid : SumId) -> (s0 : SumSet) -> LTE (unseenCount e.sums s0) bound -> elem sid ok = True ->
                            (s1 : SumSet ** (visit sid s0 = Just s1, SubList s0 s1))) ->
                          (xs : List Ty) -> (s0 : SumSet) -> LTE (unseenCount e.sums s0) bound -> SafeFields k ok xs ->
                          (s1 : SumSet ** (inspectFields k visit xs s0 = Just s1, SubList s0 s1))

inspectTySucceeds _                  _ _     vOk (TSum sid)      s0 le sf = vOk sid s0 le sf
inspectTySucceeds k                  e visit vOk (TProd xs)      s0 le sf = inspectFieldsSucceeds k e visit vOk xs s0 le sf
inspectTySucceeds k                  e visit vOk (TArray _ t)    s0 le sf = inspectTySucceeds k e visit vOk t s0 le sf
inspectTySucceeds PromisedCell       _ _     _   (TLArray _ _)   _  _  sf = absurd sf
inspectTySucceeds LocalOnly          e visit vOk (TLArray _ t)   s0 le sf = inspectTySucceeds LocalOnly e visit vOk t s0 le sf
inspectTySucceeds (Undeclared known) e visit vOk (TLArray _ t)   s0 le sf = inspectTySucceeds (Undeclared known) e visit vOk t s0 le sf
inspectTySucceeds PromisedCell       e visit vOk (TVec _ t)      s0 le sf = inspectTySucceeds PromisedCell e visit vOk t s0 le sf
inspectTySucceeds LocalOnly          e visit vOk (TVec _ t)      s0 le sf = inspectTySucceeds LocalOnly e visit vOk t s0 le sf
inspectTySucceeds (Undeclared known) e visit vOk (TVec _ t)      s0 le sf = inspectTySucceeds (Undeclared known) e visit vOk t s0 le sf
inspectTySucceeds PromisedCell       e visit vOk (TMemo t)       s0 le sf = inspectTySucceeds PromisedCell e visit vOk t s0 le sf
inspectTySucceeds LocalOnly          e visit vOk (TMemo t)       s0 le sf = inspectTySucceeds LocalOnly e visit vOk t s0 le sf
inspectTySucceeds (Undeclared known) e visit vOk (TMemo t)       s0 le sf = inspectTySucceeds (Undeclared known) e visit vOk t s0 le sf
inspectTySucceeds (Undeclared known) e visit vOk (TIORef t)      s0 le sf = inspectTySucceeds (Undeclared known) e visit vOk t s0 le sf
inspectTySucceeds (Undeclared known) e visit vOk (TIOArray t)    s0 le sf = inspectTySucceeds (Undeclared known) e visit vOk t s0 le sf
inspectTySucceeds (Undeclared known) e visit vOk (THolePtr t)    s0 le sf = inspectTySucceeds (Undeclared known) e visit vOk t s0 le sf
inspectTySucceeds (Undeclared known) _ _     _   (TClosure cid)  s0 _  sf = (s0 ** (rewrite sf in Refl, subRefl))
inspectTySucceeds LocalOnly          _ _     _   (TClosure _)    _  _  sf = absurd sf
inspectTySucceeds PromisedCell       _ _     _   (TClosure _)    _  _  sf = absurd sf
inspectTySucceeds LocalOnly          _ _     _   TBuffer         _  _  sf = absurd sf
inspectTySucceeds LocalOnly          _ _     _   (TIORef _)      _  _  sf = absurd sf
inspectTySucceeds LocalOnly          _ _     _   (TIOArray _)    _  _  sf = absurd sf
inspectTySucceeds LocalOnly          _ _     _   (THolePtr _)    _  _  sf = absurd sf
inspectTySucceeds LocalOnly          _ _     _   TReuseTok       _  _  sf = absurd sf
inspectTySucceeds PromisedCell       _ _     _   TBuffer         s0 _  _  = (s0 ** (Refl, subRefl))
inspectTySucceeds PromisedCell       _ _     _   (TIORef _)      s0 _  _  = (s0 ** (Refl, subRefl))
inspectTySucceeds PromisedCell       _ _     _   (TIOArray _)    s0 _  _  = (s0 ** (Refl, subRefl))
inspectTySucceeds PromisedCell       _ _     _   (THolePtr _)    s0 _  _  = (s0 ** (Refl, subRefl))
inspectTySucceeds PromisedCell       _ _     _   TReuseTok       s0 _  _  = (s0 ** (Refl, subRefl))
inspectTySucceeds (Undeclared _)     _ _     _   TBuffer         s0 _  _  = (s0 ** (Refl, subRefl))
inspectTySucceeds (Undeclared _)     _ _     _   TReuseTok       s0 _  _  = (s0 ** (Refl, subRefl))
inspectTySucceeds k                  _ visit _   TUnit           s0 _  _  = inspectScalarSucceeds k visit TUnit        s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TBool           s0 _  _  = inspectScalarSucceeds k visit TBool        s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   (TInt w sg)     s0 _  _  = inspectScalarSucceeds k visit (TInt w sg)  s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TF64            s0 _  _  = inspectScalarSucceeds k visit TF64         s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TChar           s0 _  _  = inspectScalarSucceeds k visit TChar        s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TBig            s0 _  _  = inspectScalarSucceeds k visit TBig         s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TStr            s0 _  _  = inspectScalarSucceeds k visit TStr         s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TBuilder        s0 _  _  = inspectScalarSucceeds k visit TBuilder     s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TF32            s0 _  _  = inspectScalarSucceeds k visit TF32         s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TF16            s0 _  _  = inspectScalarSucceeds k visit TF16         s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TBF16           s0 _  _  = inspectScalarSucceeds k visit TBF16        s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TF8E4M3         s0 _  _  = inspectScalarSucceeds k visit TF8E4M3      s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   TF8E5M2         s0 _  _  = inspectScalarSucceeds k visit TF8E5M2      s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   (TPacked4 pk)   s0 _  _  = inspectScalarSucceeds k visit (TPacked4 pk) s0 Refl Refl (\_ => Refl)
inspectTySucceeds k                  _ visit _   (TFin b)        s0 _  _  = inspectScalarSucceeds k visit (TFin b)      s0 Refl Refl (\_ => Refl)

inspectFieldsSucceeds _ _ _     _   []        s0 _  ()       = (s0 ** (Refl, subRefl))
inspectFieldsSucceeds k e visit vOk (x :: xs) s0 le (sx, sxs) =
  let (s1 ** (eq1, sub1)) = inspectTySucceeds k e visit vOk x s0 le sx
      le1 = transitive (unseenMono e.sums s0 s1 sub1) le
      (s2 ** (eq2, sub2)) = inspectFieldsSucceeds k e visit vOk xs s1 le1 sxs
  in (s2 ** (rewrite eq1 in eq2, subTrans sub1 sub2))

0 inspectCtorsSucceeds : (k : Reachability) -> (e : TypeEnv) -> {0 ok : SumSet} -> {0 bound : SumId} ->
                         (visit : SumId -> SumSet -> Maybe SumSet) ->
                         ((sid : SumId) -> (s0 : SumSet) -> LTE (unseenCount e.sums s0) bound -> elem sid ok = True ->
                           (s1 : SumSet ** (visit sid s0 = Just s1, SubList s0 s1))) ->
                         (cs : List (List Ty)) -> (s0 : SumSet) -> LTE (unseenCount e.sums s0) bound -> SafeCtors k ok cs ->
                         (s1 : SumSet ** (inspectCtors k visit cs s0 = Just s1, SubList s0 s1))
inspectCtorsSucceeds _ _ _     _   []           s0 _  ()       = (s0 ** (Refl, subRefl))
inspectCtorsSucceeds k e visit vOk (fs :: rest) s0 le (sf, sr) =
  let (s1 ** (eq1, sub1)) = inspectFieldsSucceeds k e visit vOk fs s0 le sf
      le1 = transitive (unseenMono e.sums s0 s1 sub1) le
      (s2 ** (eq2, sub2)) = inspectCtorsSucceeds k e visit vOk rest s1 le1 sr
  in (s2 ** (rewrite eq1 in eq2, subTrans sub1 sub2))

0 inspectSumSucceeds : (k : Reachability) -> (e : TypeEnv) -> {0 ok : SumSet} -> {0 bound : SumId} ->
                       (visit : SumId -> SumSet -> Maybe SumSet) ->
                       ((sid : SumId) -> (s0 : SumSet) -> LTE (unseenCount e.sums s0) bound -> elem sid ok = True ->
                         (s1 : SumSet ** (visit sid s0 = Just s1, SubList s0 s1))) ->
                       (sm : SumMeta) -> (s0 : SumSet) -> LTE (unseenCount e.sums s0) bound -> SumSafe k ok sm ->
                       (s1 : SumSet ** (inspectSum k visit sm s0 = Just s1, SubList s0 s1))
inspectSumSucceeds PromisedCell e visit vOk sm s0 le (np, cs) =
  let (s1 ** (eq, sub)) = inspectCtorsSucceeds PromisedCell e visit vOk sm.ctors s0 le cs
  in (s1 ** (rewrite np in eq, sub))
inspectSumSucceeds LocalOnly e visit vOk sm s0 le cs =
  inspectCtorsSucceeds LocalOnly e visit vOk sm.ctors s0 le cs
inspectSumSucceeds (Undeclared known) e visit vOk sm s0 le cs =
  inspectCtorsSucceeds (Undeclared known) e visit vOk sm.ctors s0 le cs

0 visitSumSucceeds : (k : Reachability) -> (e : TypeEnv) -> {0 ok : SumSet} ->
                     ((s : SumId) -> elem s ok = True -> SumVerified k e ok s) ->
                     (rem : List SumMeta) -> (sid : SumId) -> (s0 : SumSet) ->
                     LTE (unseenCount e.sums s0) (length rem) -> elem sid ok = True ->
                     (s1 : SumSet ** (visitSum k e rem sid s0 = Just s1, SubList s0 s1))
visitSumSucceeds k e closed [] sid s0 le inOk with (elem sid s0) proof hIn
  _ | True  = (s0 ** (Refl, subRefl))
  _ | False =
    let (sm ** (lk, _)) = closed sid inOk
    in absurd (transitive (unseenStrictDrop e.sums sm s0 lk hIn) le)
visitSumSucceeds k e closed (_ :: rest) sid s0 le inOk with (elem sid s0) proof hIn
  _ | True  = (s0 ** (Refl, subRefl))
  _ | False =
    let (sm ** (lk, sfSm)) = closed sid inOk
        leNext = fromLteSucc (transitive (unseenStrictDrop e.sums sm s0 lk hIn) le)
        (s1 ** (eq, sub1)) = inspectSumSucceeds k e (visitSum k e rest) (visitSumSucceeds k e closed rest) sm (sid :: s0) leNext sfSm
    in (s1 ** (rewrite lk in eq, subTrans {ys = sid :: s0} (elemConsTail sid s0) sub1))

0 sumFieldClosedCore : (k : Reachability) -> (e : TypeEnv) -> {0 sid : SumId} -> {0 sm : SumMeta} ->
                       {0 fs : List Ty} -> {0 f : Ty} ->
                       isJust (inspectTy k (visitSum k e e.sums) (TSum sid) []) = True ->
                       lookupSum sid e.sums = Just sm -> Elem fs sm.ctors -> Elem f fs ->
                       isJust (inspectTy k (visitSum k e e.sums) f []) = True
sumFieldClosedCore k e {sid} {sm} {fs} {f} okPrf lk cIn fIn with (visitSum k e e.sums sid []) proof res
  _ | Nothing = absurd okPrf
  _ | Just ok =
    let (inOk, (_, d)) = visitSumClosed k e e.sums sid [] ok res
        closed : (s : SumId) -> elem s ok = True -> SumVerified k e ok s
        closed s hs = d s hs Refl
    in case closed sid inOk of
         (_ ** (lk', sfSm)) =>
           case trans (sym lk') lk of
             Refl =>
               let sfF = elemSafeFields (elemSafeCtors (sumSafeCtors sfSm) cIn) fIn
                   le0 : LTE (unseenCount e.sums []) (length e.sums)
                   le0 = rewrite unseenEmpty e.sums in reflexive
               in case inspectTySucceeds k e (visitSum k e e.sums) (visitSumSucceeds k e closed e.sums) f [] le0 sfF of
                    (_ ** (eqF, _)) => rewrite eqF in Refl

||| Universal field-closure law for `isSendTy` over any `TypeEnv`: if a sum type
||| is `Send`, every field of every one of its constructors is also `Send`.
export
0 isSendTyFieldClosed : (e : TypeEnv) -> {0 sid : _} -> {0 sm : SumMeta} ->
                        {0 fs : List Ty} -> {0 f : Ty} ->
                        isSendTy e (TSum sid) = True ->
                        lookupSum sid e.sums = Just sm -> Elem fs sm.ctors -> Elem f fs ->
                        isSendTy e f = True
isSendTyFieldClosed e = sumFieldClosedCore LocalOnly e

||| Universal field-closure law for `coveredPromise` over any `TypeEnv`: if a sum
||| type is promise-free (`coveredPromise = False`), every field of every one of
||| its constructors is also promise-free (equivalently, any promise-covered field
||| makes the enclosing sum promise-covered).
export
0 coveredPromiseFieldClosed : (e : TypeEnv) -> {0 sid : _} -> {0 sm : SumMeta} ->
                              {0 fs : List Ty} -> {0 f : Ty} ->
                              coveredPromise e (TSum sid) = False ->
                              lookupSum sid e.sums = Just sm -> Elem fs sm.ctors -> Elem f fs ->
                              coveredPromise e f = False
coveredPromiseFieldClosed e {sid} {sm} {fs} {f} covF lk cIn fIn =
  isJustTrueToIsNothingFalse _
    (sumFieldClosedCore PromisedCell e (isNothingFalseToIsJust _ covF) lk cIn fIn)
  where
    0 isNothingFalseToIsJust : (m : Maybe a) -> isNothing m = False -> isJust m = True
    isNothingFalseToIsJust (Just _) _ = Refl
    isNothingFalseToIsJust Nothing  p = absurd p

    0 isJustTrueToIsNothingFalse : (m : Maybe a) -> isJust m = True -> isNothing m = False
    isJustTrueToIsNothingFalse (Just _) _ = Refl
    isJustTrueToIsNothingFalse Nothing  p = absurd p
