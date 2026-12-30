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
0 boolTrueRestore : (b : Bool) -> (0 ok : b = True) -> decBoolTrue b = Just ok
boolTrueRestore True  Refl = Refl
boolTrueRestore False Refl impossible

export
0 decideArithFloatJust : {0 t : Ty} -> (flt : IsArithFloat t) -> decideArithFloat t = Just flt
decideArithFloatJust AFF16  = Refl
decideArithFloatJust AFBF16 = Refl
decideArithFloatJust AFF32  = Refl
decideArithFloatJust AFF64  = Refl

0 decidePrimScalarJust : {0 t : Ty} -> (sc : IsPrimScalar t) -> decidePrimScalar t = Just sc
decidePrimScalarJust PSInt        = Refl
decidePrimScalarJust PSBool       = Refl
decidePrimScalarJust (PSFloat fl) = case fl of
  AFF16  => Refl
  AFBF16 => Refl
  AFF32  => Refl
  AFF64  => Refl

0 ruleArityEq : (op : AluOp) -> (0 ok : (aluSpec op).rule = rl) -> aluArity op = ruleArity rl
ruleArityEq _ ok = rewrite ok in Refl

0 sameInt1Ok : (w : Width) -> (s : Signedness) ->
               (ctor : {w' : Width} -> {s' : Signedness} -> AluTyping op [TInt w' s'] (TInt w' s')) ->
               isJust (decideSameInt1 [TInt w s] (TInt w s) ctor) = True
sameInt1Ok w s _ = rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl

0 sameInt2Ok : (w : Width) -> (s : Signedness) ->
               (ctor : {w' : Width} -> {s' : Signedness} -> AluTyping op [TInt w' s', TInt w' s'] (TInt w' s')) ->
               isJust (decideSameInt2 [TInt w s, TInt w s] (TInt w s) ctor) = True
sameInt2Ok w s _ = rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl

0 signed2Ok : (sgn : Signedness) -> (w : Width) ->
              (ctor : {w' : Width} -> AluTyping op [TInt w' sgn, TInt w' sgn] (TInt w' sgn)) ->
              isJust (decideSigned2 sgn [TInt w sgn, TInt w sgn] (TInt w sgn) ctor) = True
signed2Ok sgn w _ = rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness sgn in Refl

0 sameFloat1Ok : {0 t : Ty} -> (flt : IsArithFloat t) ->
                 (ctor : {t' : Ty} -> {auto 0 flt' : IsArithFloat t'} -> AluTyping op [t'] t') ->
                 isJust (decideSameFloat1 [t] t ctor) = True
sameFloat1Ok {t} flt _ = rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl

0 sameFloat2Ok : {0 t : Ty} -> (flt : IsArithFloat t) ->
                 (ctor : {t' : Ty} -> {auto 0 flt' : IsArithFloat t'} -> AluTyping op [t', t'] t') ->
                 isJust (decideSameFloat2 [t, t] t ctor) = True
sameFloat2Ok {t} flt _ = rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl

||| A derivation fixes the input count, verifier verdict and result class.
||| Only primitive scalars and single-level vectors of them are possible.
public export
record AluFacts (op : AluOp) (args : List Ty) (res : Ty) where
  constructor MkAluFacts
  0 inputCount : aluArity op = length args
  0 ok  : aluTypesOk op args res = True
  0 cls : Either (IsPrimScalar res) (n : Nat ** el : Ty ** (n > 0 = True, IsPrimScalar el, res = TVec n el))

0 ruleOk : {0 rl : AluRule} -> (op : AluOp) -> (args : List Ty) -> (res : Ty) ->
           (0 ok : (aluSpec op).rule = rl) ->
           (0 check : (0 eq : (aluSpec op).rule = rl) -> isJust (decideAluByRule rl op eq args res) = True) ->
           aluTypesOk op args res = True
ruleOk op args res ok check = go (aluSpec op).rule rl Refl ok check
  where
    0 go : (0 cur, tgt : AluRule) -> (0 eq : (aluSpec op).rule = cur) -> (0 same : cur = tgt) ->
           (0 f : (0 eq' : (aluSpec op).rule = tgt) -> isJust (decideAluByRule tgt op eq' args res) = True) ->
           isJust (decideAluByRule cur op eq args res) = True
    go _ _ eq Refl f = f eq

public export
0 aluFacts : {0 op : AluOp} -> {0 args : List Ty} -> {0 res : Ty} ->
             AluTyping op args res -> AluFacts op args res
aluFacts (ATUnary (AUTInt op {ok} {w} {s})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TInt w s] (TInt w s) ok (\eq => sameInt1Ok w s (ATUnary (AUTInt op {ok = eq})))) (Left PSInt)
aluFacts (ATUnary AUTNot) = MkAluFacts Refl Refl (Left PSBool)
aluFacts (ATUnary (AUTFloat op {ok} {t} {flt})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [t] t ok (\eq => sameFloat1Ok flt (ATUnary (AUTFloat op {ok = eq})))) (Left (PSFloat flt))
aluFacts (ATUnary (AUTSplat {n} {el} {pos} {sc})) =
  MkAluFacts Refl (rewrite boolTrueRestore (n > 0) pos in rewrite decidePrimScalarJust sc in rewrite decEqRefl decEqTy el in Refl)
             (Right (n ** el ** (pos, sc, Refl)))
aluFacts (ATBin (ABTInt op {ok} {w} {s})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TInt w s, TInt w s] (TInt w s) ok (\eq => sameInt2Ok w s (ATBin (ABTInt op {ok = eq})))) (Left PSInt)
aluFacts (ATBin (ABTIntOrFloatInt op {ok} {w} {s})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TInt w s, TInt w s] (TInt w s) ok (\eq => sameInt2Ok w s (ATBin (ABTIntOrFloatInt op {ok = eq})))) (Left PSInt)
aluFacts (ATBin (ABTIntOrFloatFlt op {ok} {t} {flt})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [t, t] t ok (\_ => case flt of AFF16 => Refl; AFBF16 => Refl; AFF32 => Refl; AFF64 => Refl)) (Left (PSFloat flt))
aluFacts (ATBin (ABTShift op sgn {ok} {w})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TInt w sgn, TInt w sgn] (TInt w sgn) ok (\eq => signed2Ok sgn w (ATBin (ABTShift op sgn {ok = eq})))) (Left PSInt)
aluFacts (ATBin (ABTFloat op {ok} {t} {flt})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [t, t] t ok (\eq => sameFloat2Ok flt (ATBin (ABTFloat op {ok = eq})))) (Left (PSFloat flt))
aluFacts (ATBin (ABTEqNeInt op {ok} {w} {s})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TInt w s, TInt w s] TBool ok (\_ => rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness s in Refl)) (Left PSBool)
aluFacts (ATBin (ABTEqNeBool op {ok})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TBool, TBool] TBool ok (\_ => Refl)) (Left PSBool)
aluFacts (ATBin (ABTEqNeChar op {ok})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TChar, TChar] TBool ok (\_ => Refl)) (Left PSBool)
aluFacts (ATBin (ABTEqNeFin op {ok} {b} {valid})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TFin b, TFin b] TBool ok (\_ => rewrite decEqRefl decEq b in rewrite boolTrueRestore (isValidFinBound b) valid in Refl)) (Left PSBool)
aluFacts (ATBin (ABTSignedCmp op sgn {ok} {w})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TInt w sgn, TInt w sgn] TBool ok (\_ => rewrite decEqRefl decEqWidth w in rewrite decEqRefl decEqSignedness sgn in Refl)) (Left PSBool)
aluFacts (ATBin (ABTFloatCmp op {ok} {t} {flt})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [t, t] TBool ok (\_ => rewrite decideArithFloatJust flt in rewrite decEqRefl decEqTy t in Refl)) (Left PSBool)
aluFacts (ATBin (ABTLut4 {wIdx} {wTbl} {wDst} {okIdx} {okDst})) =
  MkAluFacts Refl (rewrite boolTrueRestore (widthBits wIdx <= widthBits wTbl) okIdx in
              rewrite boolTrueRestore (widthBits wDst <= widthBits wTbl) okDst in Refl) (Left PSInt)
aluFacts (ATBin (ABTExtract {n} {el} {pos} {sc})) =
  MkAluFacts Refl (rewrite boolTrueRestore (n > 0) pos in rewrite decidePrimScalarJust sc in rewrite decEqRefl decEqTy el in Refl) (Left sc)
aluFacts (ATBin (ABTZip op {ok} {n} {el} {pos} {sc})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TVec n el, TVec n el] (TVec n el) ok (\_ => rewrite boolTrueRestore (n > 0) pos in rewrite decEqRefl decEq n in rewrite decidePrimScalarJust sc in rewrite decEqRefl decEqTy el in Refl)) (Right (n ** el ** (pos, sc, Refl)))
aluFacts (ATDiv (ADTDiv op sgn {ok} {w})) =
  MkAluFacts (ruleArityEq op ok) (ruleOk op [TInt w sgn, TInt w sgn] (TInt w sgn) ok (\eq => signed2Ok sgn w (ATDiv (ADTDiv op sgn {ok = eq})))) (Left PSInt)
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
