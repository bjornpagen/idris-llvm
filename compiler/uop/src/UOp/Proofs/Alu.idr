-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Proofs.Alu

import Data.Maybe
import Decidable.Equality
import UOp.Bits
import UOp.Op
import UOp.Types

%default total

export
0 decEqRefl : {0 a : Type} -> (dec : (x, y : a) -> Dec (x = y)) -> (x : a) -> dec x x = Yes Refl
decEqRefl dec x with (dec x x)
  _ | Yes Refl = Refl
  _ | No  neq  = void (neq Refl)

export
0 boolTrueRestore : (b : Bool) -> (0 ok : b = True) -> b = True
boolTrueRestore True  _    = Refl
boolTrueRestore False Refl impossible

export
0 decideArithFloatJust : {0 t : Ty} -> (flt : IsArithFloat t) -> decideArithFloat t = Just flt
decideArithFloatJust AFF16  = Refl
decideArithFloatJust AFBF16 = Refl
decideArithFloatJust AFF32  = Refl
decideArithFloatJust AFF64  = Refl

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

0 decideBinSignedSound : (op : AluOp) -> (sgn : Signedness) ->
                         (ctor : {w : Width} -> AluTyping op [TInt w sgn, TInt w sgn] (TInt w sgn)) ->
                         (w : Width) ->
                         isJust (decideBinSigned op sgn ctor [TInt w sgn, TInt w sgn] (TInt w sgn)) = True
decideBinSignedSound _ sgn _ w =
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

0 decideVecZipSound : (op : AluOp) ->
                      (ctor : {n : Nat} -> {el : Ty} -> {auto 0 pos : n > 0 = True} -> {auto 0 sc : IsPrimScalar el} ->
                       AluBinTyping op (TVec n el) (TVec n el) (TVec n el)) ->
                      (n : Nat) -> (0 pos : n > 0 = True) -> {0 el : Ty} -> (sc : IsPrimScalar el) ->
                      isJust (decideVecZip op ctor [TVec n el, TVec n el] (TVec n el)) = True
decideVecZipSound _ _ n pos {el} sc =
  rewrite boolTrueRestore (n > 0) pos in
  rewrite decEqRefl decEq n in
  rewrite decidePrimScalarJust sc in
  rewrite decEqRefl decEqTy el in Refl

||| A derivation fixes the input count, verifier verdict and result class.
||| Only primitive scalars and single-level vectors of them are possible.
public export
record AluFacts (op : AluOp) (args : List Ty) (res : Ty) where
  constructor MkAluFacts
  0 inputCount : aluArity op = length args
  0 ok  : aluTypesOk op args res = True
  0 cls : Either (IsPrimScalar res) (n : Nat ** el : Ty ** (n > 0 = True, IsPrimScalar el, res = TVec n el))

public export
0 aluFacts : {0 op : AluOp} -> {0 args : List Ty} -> {0 res : Ty} ->
             AluTyping op args res -> AluFacts op args res
aluFacts (ATUnary (AUTNeg {w} {s}))      = MkAluFacts Refl (decideUnaryIntSound   AluNeg    AUTNeg    w s) (Left PSInt)
aluFacts (ATUnary (AUTBitNot {w} {s}))   = MkAluFacts Refl (decideUnaryIntSound   AluBitNot AUTBitNot w s) (Left PSInt)
aluFacts (ATUnary AUTNot)                = MkAluFacts Refl Refl (Left PSBool)
aluFacts (ATUnary (AUTFNeg {flt}))       = MkAluFacts Refl (decideUnaryFloatSound AluFNeg   AUTFNeg   flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTSqrt {flt}))       = MkAluFacts Refl (decideUnaryFloatSound AluSqrt   AUTSqrt   flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTSin {flt}))        = MkAluFacts Refl (decideUnaryFloatSound AluSin    AUTSin    flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTCos {flt}))        = MkAluFacts Refl (decideUnaryFloatSound AluCos    AUTCos    flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTTan {flt}))        = MkAluFacts Refl (decideUnaryFloatSound AluTan    AUTTan    flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTASin {flt}))       = MkAluFacts Refl (decideUnaryFloatSound AluASin   AUTASin   flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTACos {flt}))       = MkAluFacts Refl (decideUnaryFloatSound AluACos   AUTACos   flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTATan {flt}))       = MkAluFacts Refl (decideUnaryFloatSound AluATan   AUTATan   flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTExp {flt}))        = MkAluFacts Refl (decideUnaryFloatSound AluExp    AUTExp    flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTLog {flt}))        = MkAluFacts Refl (decideUnaryFloatSound AluLog    AUTLog    flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTFloor {flt}))      = MkAluFacts Refl (decideUnaryFloatSound AluFloor  AUTFloor  flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTCeil {flt}))       = MkAluFacts Refl (decideUnaryFloatSound AluCeil   AUTCeil   flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTRecip {flt}))      = MkAluFacts Refl (decideUnaryFloatSound AluRecip  AUTRecip  flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTPopcnt {w} {s}))   = MkAluFacts Refl (decideUnaryIntSound   AluPopcnt AUTPopcnt w s) (Left PSInt)
aluFacts (ATUnary (AUTClz {w} {s}))      = MkAluFacts Refl (decideUnaryIntSound   AluClz    AUTClz    w s) (Left PSInt)
aluFacts (ATUnary (AUTCtz {w} {s}))      = MkAluFacts Refl (decideUnaryIntSound   AluCtz    AUTCtz    w s) (Left PSInt)
aluFacts (ATUnary (AUTBswap {w} {s}))    = MkAluFacts Refl (decideUnaryIntSound   AluBswap  AUTBswap  w s) (Left PSInt)
aluFacts (ATUnary (AUTExp2 {flt}))       = MkAluFacts Refl (decideUnaryFloatSound AluExp2   AUTExp2   flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTLog2 {flt}))       = MkAluFacts Refl (decideUnaryFloatSound AluLog2   AUTLog2   flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTRsqrt {flt}))      = MkAluFacts Refl (decideUnaryFloatSound AluRsqrt  AUTRsqrt  flt) (Left (PSFloat flt))
aluFacts (ATUnary (AUTSplat {n} {el} {pos} {sc})) =
  MkAluFacts Refl (rewrite boolTrueRestore (n > 0) pos in rewrite decidePrimScalarJust sc in rewrite decEqRefl decEqTy el in Refl)
             (Right (n ** el ** (pos, sc, Refl)))
aluFacts (ATBin (ABTAdd {w} {s}))        = MkAluFacts Refl (decideBinIntSound       AluAdd    ABTAdd    w s) (Left PSInt)
aluFacts (ATBin (ABTSub {w} {s}))        = MkAluFacts Refl (decideBinIntSound       AluSub    ABTSub    w s) (Left PSInt)
aluFacts (ATBin (ABTMul {w} {s}))        = MkAluFacts Refl (decideBinIntSound       AluMul    ABTMul    w s) (Left PSInt)
aluFacts (ATBin (ABTAnd {w} {s}))        = MkAluFacts Refl (decideBinIntSound       AluAnd    ABTAnd    w s) (Left PSInt)
aluFacts (ATBin (ABTOr {w} {s}))         = MkAluFacts Refl (decideBinIntSound       AluOr     ABTOr     w s) (Left PSInt)
aluFacts (ATBin (ABTXor {w} {s}))        = MkAluFacts Refl (decideBinIntSound       AluXor    ABTXor    w s) (Left PSInt)
aluFacts (ATBin (ABTShlS {w}))           = MkAluFacts Refl (decideBinSignedSound AluShlS   Signed   (ATBin ABTShlS) w) (Left PSInt)
aluFacts (ATBin (ABTShlU {w}))           = MkAluFacts Refl (decideBinSignedSound AluShlU   Unsigned (ATBin ABTShlU) w) (Left PSInt)
aluFacts (ATBin (ABTShrS {w}))           = MkAluFacts Refl (decideBinSignedSound AluShrS   Signed   (ATBin ABTShrS) w) (Left PSInt)
aluFacts (ATBin (ABTShrU {w}))           = MkAluFacts Refl (decideBinSignedSound AluShrU   Unsigned (ATBin ABTShrU) w) (Left PSInt)
aluFacts (ATBin (ABTMin {w} {s}))        = MkAluFacts Refl (decideBinIntSound       AluMin    ABTMin    w s) (Left PSInt)
aluFacts (ATBin (ABTMinFloat {flt = AFF16}))  = MkAluFacts Refl Refl (Left (PSFloat AFF16))
aluFacts (ATBin (ABTMinFloat {flt = AFBF16})) = MkAluFacts Refl Refl (Left (PSFloat AFBF16))
aluFacts (ATBin (ABTMinFloat {flt = AFF32}))  = MkAluFacts Refl Refl (Left (PSFloat AFF32))
aluFacts (ATBin (ABTMinFloat {flt = AFF64}))  = MkAluFacts Refl Refl (Left (PSFloat AFF64))
aluFacts (ATBin (ABTMax {w} {s}))        = MkAluFacts Refl (decideBinIntSound       AluMax    ABTMax    w s) (Left PSInt)
aluFacts (ATBin (ABTMaxFloat {flt = AFF16}))  = MkAluFacts Refl Refl (Left (PSFloat AFF16))
aluFacts (ATBin (ABTMaxFloat {flt = AFBF16})) = MkAluFacts Refl Refl (Left (PSFloat AFBF16))
aluFacts (ATBin (ABTMaxFloat {flt = AFF32}))  = MkAluFacts Refl Refl (Left (PSFloat AFF32))
aluFacts (ATBin (ABTMaxFloat {flt = AFF64}))  = MkAluFacts Refl Refl (Left (PSFloat AFF64))
aluFacts (ATBin (ABTRotl {w} {s}))       = MkAluFacts Refl (decideBinIntSound       AluRotl   ABTRotl   w s) (Left PSInt)
aluFacts (ATBin (ABTMulHi {w} {s}))      = MkAluFacts Refl (decideBinIntSound       AluMulHi  ABTMulHi  w s) (Left PSInt)
aluFacts (ATBin (ABTFAdd {flt}))         = MkAluFacts Refl (decideBinFloatSound     AluFAdd   ABTFAdd   flt) (Left (PSFloat flt))
aluFacts (ATBin (ABTFSub {flt}))         = MkAluFacts Refl (decideBinFloatSound     AluFSub   ABTFSub   flt) (Left (PSFloat flt))
aluFacts (ATBin (ABTFMul {flt}))         = MkAluFacts Refl (decideBinFloatSound     AluFMul   ABTFMul   flt) (Left (PSFloat flt))
aluFacts (ATBin (ABTFDiv {flt}))         = MkAluFacts Refl (decideBinFloatSound     AluFDiv   ABTFDiv   flt) (Left (PSFloat flt))
aluFacts (ATBin (ABTFPow {flt}))         = MkAluFacts Refl (decideBinFloatSound     AluFPow   ABTFPow   flt) (Left (PSFloat flt))
aluFacts (ATBin (ABTEqInt {w} {s}))      = MkAluFacts Refl (decideIntCmpSound       AluEq     ABTEqInt  w s) (Left PSBool)
aluFacts (ATBin ABTEqBool)               = MkAluFacts Refl Refl (Left PSBool)
aluFacts (ATBin ABTEqChar)               = MkAluFacts Refl Refl (Left PSBool)
aluFacts (ATBin (ABTEqFin {b} {valid})) =
  MkAluFacts Refl (rewrite decEqRefl decEq b in rewrite boolTrueRestore (isValidFinBound b) valid in Refl) (Left PSBool)
aluFacts (ATBin (ABTNeInt {w} {s}))      = MkAluFacts Refl (decideIntCmpSound       AluNe     ABTNeInt  w s) (Left PSBool)
aluFacts (ATBin ABTNeBool)               = MkAluFacts Refl Refl (Left PSBool)
aluFacts (ATBin ABTNeChar)               = MkAluFacts Refl Refl (Left PSBool)
aluFacts (ATBin (ABTNeFin {b} {valid})) =
  MkAluFacts Refl (rewrite decEqRefl decEq b in rewrite boolTrueRestore (isValidFinBound b) valid in Refl) (Left PSBool)
aluFacts (ATBin (ABTSLt {w}))            = MkAluFacts Refl (decideSignedIntCmpSound AluSLt    Signed   ABTSLt w) (Left PSBool)
aluFacts (ATBin (ABTSLe {w}))            = MkAluFacts Refl (decideSignedIntCmpSound AluSLe    Signed   ABTSLe w) (Left PSBool)
aluFacts (ATBin (ABTULt {w}))            = MkAluFacts Refl (decideSignedIntCmpSound AluULt    Unsigned ABTULt w) (Left PSBool)
aluFacts (ATBin (ABTULe {w}))            = MkAluFacts Refl (decideSignedIntCmpSound AluULe    Unsigned ABTULe w) (Left PSBool)
aluFacts (ATBin (ABTFEq {flt}))          = MkAluFacts Refl (decideFloatCmpSound     AluFEq    ABTFEq    flt) (Left PSBool)
aluFacts (ATBin (ABTFNe {flt}))          = MkAluFacts Refl (decideFloatCmpSound     AluFNe    ABTFNe    flt) (Left PSBool)
aluFacts (ATBin (ABTFLt {flt}))          = MkAluFacts Refl (decideFloatCmpSound     AluFLt    ABTFLt    flt) (Left PSBool)
aluFacts (ATBin (ABTFLe {flt}))          = MkAluFacts Refl (decideFloatCmpSound     AluFLe    ABTFLe    flt) (Left PSBool)
aluFacts (ATBin (ABTLut4 {wIdx} {wTbl} {wDst} {okIdx} {okDst})) =
  MkAluFacts Refl (rewrite boolTrueRestore (widthBits wIdx <= widthBits wTbl) okIdx in
              rewrite boolTrueRestore (widthBits wDst <= widthBits wTbl) okDst in Refl) (Left PSInt)
aluFacts (ATBin (ABTExtract {n} {el} {pos} {sc})) =
  MkAluFacts Refl (rewrite boolTrueRestore (n > 0) pos in rewrite decidePrimScalarJust sc in rewrite decEqRefl decEqTy el in Refl) (Left sc)
aluFacts (ATBin (ABTZipLo {n} {el} {pos} {sc})) = MkAluFacts Refl (decideVecZipSound AluZipLo ABTZipLo n pos sc) (Right (n ** el ** (pos, sc, Refl)))
aluFacts (ATBin (ABTZipHi {n} {el} {pos} {sc})) = MkAluFacts Refl (decideVecZipSound AluZipHi ABTZipHi n pos sc) (Right (n ** el ** (pos, sc, Refl)))
aluFacts (ATDiv (ADTUDiv {w}))      = MkAluFacts Refl (decideBinSignedSound AluUDiv      Unsigned (ATDiv ADTUDiv)      w) (Left PSInt)
aluFacts (ATDiv (ADTURem {w}))      = MkAluFacts Refl (decideBinSignedSound AluURem      Unsigned (ATDiv ADTURem)      w) (Left PSInt)
aluFacts (ATDiv (ADTEuclidDiv {w})) = MkAluFacts Refl (decideBinSignedSound AluEuclidDiv Signed   (ATDiv ADTEuclidDiv) w) (Left PSInt)
aluFacts (ATDiv (ADTEuclidMod {w})) = MkAluFacts Refl (decideBinSignedSound AluEuclidMod Signed   (ATDiv ADTEuclidMod) w) (Left PSInt)
aluFacts (ATTernary (ATTFma {t} {flt})) =
  MkAluFacts Refl (rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl) (Left (PSFloat flt))
aluFacts (ATTernary (ATTLop3 {w} {s})) =
  MkAluFacts Refl (rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl) (Left PSInt)
aluFacts (ATTernary (ATTPrmt {s})) =
  MkAluFacts Refl (rewrite decEqRefl decEqSignedness s in Refl) (Left PSInt)
aluFacts (ATTernary (ATTInsert {n} {el} {pos} {sc})) =
  MkAluFacts Refl (rewrite boolTrueRestore (n > 0) pos in rewrite decidePrimScalarJust sc in rewrite decEqRefl decEq n in rewrite decEqRefl decEqTy el in Refl)
             (Right (n ** el ** (pos, sc, Refl)))

public export
0 typedArity : AluTyping op args r -> aluArity op = length args
typedArity at = (aluFacts at).inputCount
