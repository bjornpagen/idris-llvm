-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Universal structural round-trip proofs for the canonical binary `.uir`
||| wire format (`UOp.Wire`), culminating in `wireFnRoundtrip`:
||| `decodeFn (encodeFn g) = Right g` for every `FnGraph`.
module UOp.WireProofs

import Data.List
import Data.Nat
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Proofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

||| Primitive numeric/string round-trip laws (the 6 leaf codecs over primitive
||| `Bits*`/`Integer`/`Char`/`String` arithmetic; all structural framing, tags,
||| length prefixes, nesting bounds, and combinators are proved universally below).
public export
record WirePrimLaws where
  constructor MkWirePrimLaws
  natLaw  : (n : Nat) -> (rest : List Bits8) -> decodeNat (encodeNat n ++ rest) = Right (n, rest)
  intLaw  : (i : Integer) -> (rest : List Bits8) -> decodeInteger (encodeInteger i ++ rest) = Right (i, rest)
  b16Law  : (b : Bits16) -> (rest : List Bits8) -> decodeBits16LE (encodeBits16LE b ++ rest) = Right (b, rest)
  b64Law  : (b : Bits64) -> (rest : List Bits8) -> decodeBits64LE (encodeBits64LE b ++ rest) = Right (b, rest)
  charLaw : (c : Char) -> (rest : List Bits8) -> decodeChar (encodeChar c ++ rest) = Right (c, rest)
  strLaw  : (s : String) -> (rest : List Bits8) -> decodeString (encodeString s ++ rest) = Right (s, rest)

-- Combinator round-trip proofs

public export
wireTagRoundtrip : (nm : String) -> (enc : a -> Bits8) -> (dec : Bits8 -> Maybe a) ->
                   ((x : a) -> dec (enc x) = Just x) ->
                   (x : a) -> (rest : List Bits8) ->
                   decodeTag nm dec (enc x :: rest) = Right (x, rest)
wireTagRoundtrip _ enc dec law x rest = rewrite law x in Refl

public export
wirePairRoundtrip :
  (encA : a -> List Bits8) -> (decA : List Bits8 -> Either String (a, List Bits8)) ->
  (encB : b -> List Bits8) -> (decB : List Bits8 -> Either String (b, List Bits8)) ->
  ((x : a) -> (r : List Bits8) -> decA (encA x ++ r) = Right (x, r)) ->
  ((y : b) -> (r : List Bits8) -> decB (encB y ++ r) = Right (y, r)) ->
  (p : (a, b)) -> (rest : List Bits8) ->
  decodePair decA decB (encodePair encA encB p ++ rest) = Right (p, rest)
wirePairRoundtrip encA decA encB decB lawA lawB (x, y) rest =
  rewrite sym (appendAssociative (encA x) (encB y) rest) in
  rewrite lawA x (encB y ++ rest) in
  rewrite lawB y rest in Refl

public export
wireMaybeRoundtrip :
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either String (a, List Bits8)) ->
  ((x : a) -> (r : List Bits8) -> dec (enc x ++ r) = Right (x, r)) ->
  (m : Maybe a) -> (rest : List Bits8) ->
  decodeMaybe dec (encodeMaybe enc m ++ rest) = Right (m, rest)
wireMaybeRoundtrip _ _ _ Nothing _ = Refl
wireMaybeRoundtrip _ _ law (Just x) rest = rewrite law x rest in Refl

public export
wireListElemsRoundtrip :
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either String (a, List Bits8)) ->
  ((x : a) -> (r : List Bits8) -> dec (enc x ++ r) = Right (x, r)) ->
  (xs : List a) -> (rest : List Bits8) ->
  decodeListElems dec (length xs) (encodeListElems enc xs ++ rest) = Right (xs, rest)
wireListElemsRoundtrip _ _ _ [] _ = Refl
wireListElemsRoundtrip enc dec law (x :: xs) rest =
  rewrite sym (appendAssociative (enc x) (encodeListElems enc xs) rest) in
  rewrite law x (encodeListElems enc xs ++ rest) in
  rewrite wireListElemsRoundtrip enc dec law xs rest in Refl

public export
wireListRoundtrip :
  (laws : WirePrimLaws) ->
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either String (a, List Bits8)) ->
  ((x : a) -> (r : List Bits8) -> dec (enc x ++ r) = Right (x, r)) ->
  (xs : List a) -> (rest : List Bits8) ->
  decodeList dec (encodeList enc xs ++ rest) = Right (xs, rest)
wireListRoundtrip laws enc dec law xs rest =
  rewrite sym (appendAssociative (encodeNat (length xs)) (encodeListElems enc xs) rest) in
  rewrite laws.natLaw (length xs) (encodeListElems enc xs ++ rest) in
  wireListElemsRoundtrip enc dec law xs rest

-- Universal `Ty` depth bound & round-trip proof

public export
tyDepth : Ty -> Nat
public export
tyListDepth : List Ty -> Nat

tyDepth (TProd xs)    = S (tyListDepth xs)
tyDepth (TArray _ a)  = S (tyDepth a)
tyDepth (TLArray _ a) = S (tyDepth a)
tyDepth (TIORef a)    = S (tyDepth a)
tyDepth (TIOArray a)  = S (tyDepth a)
tyDepth (TMemo a)     = S (tyDepth a)
tyDepth (THolePtr a)  = S (tyDepth a)
tyDepth _             = 1

tyListDepth []        = 0
tyListDepth (x :: xs) = maximum (tyDepth x) (tyListDepth xs)

lteMaxL : (a, b : Nat) -> LTE a (maximum a b)
lteMaxL Z _ = LTEZero
lteMaxL (S a) Z = reflexive
lteMaxL (S a) (S b) = LTESucc (lteMaxL a b)

lteMaxR : (a, b : Nat) -> LTE b (maximum a b)
lteMaxR Z b = reflexive
lteMaxR (S a) Z = LTEZero
lteMaxR (S a) (S b) = LTESucc (lteMaxR a b)

lteAddR : (a, b : Nat) -> LTE a (a + b)
lteAddR Z _ = LTEZero
lteAddR (S a) b = LTESucc (lteAddR a b)

lteAddL : (a, b : Nat) -> LTE b (a + b)
lteAddL Z b = reflexive
lteAddL (S a) b = lteSuccRight (lteAddL a b)

lteMaxJoin : {a, b, c : Nat} -> LTE a c -> LTE b c -> LTE (maximum a b) c
lteMaxJoin {a = Z} _ hb = hb
lteMaxJoin {a = S _} {b = Z} ha _ = ha
lteMaxJoin {a = S _} {b = S _} {c = Z} ha _ = absurd ha
lteMaxJoin {a = S _} {b = S _} {c = S _} (LTESucc ha) (LTESucc hb) = LTESucc (lteMaxJoin ha hb)

lenAppend : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lenAppend [] _ = Refl
lenAppend (_ :: xs) ys = cong S (lenAppend xs ys)

tyDepthLeLen : (t : Ty) -> LTE (tyDepth t) (length (encodeTy t))
tyListDepthLeLen : (xs : List Ty) -> LTE (tyListDepth xs) (length (encodeTyElems xs))

tyDepthLeLen TUnit = LTESucc LTEZero
tyDepthLeLen TBool = LTESucc LTEZero
tyDepthLeLen (TInt _ _) = LTESucc LTEZero
tyDepthLeLen TF64 = LTESucc LTEZero
tyDepthLeLen TChar = LTESucc LTEZero
tyDepthLeLen TBig = LTESucc LTEZero
tyDepthLeLen TStr = LTESucc LTEZero
tyDepthLeLen TBuilder = LTESucc LTEZero
tyDepthLeLen THandle = LTESucc LTEZero
tyDepthLeLen (TSum _) = LTESucc LTEZero
tyDepthLeLen (TProd xs) =
  LTESucc (rewrite lenAppend (encodeNat (length xs)) (encodeTyElems xs) in
           transitive (tyListDepthLeLen xs) (lteAddL (length (encodeNat (length xs))) (length (encodeTyElems xs))))
tyDepthLeLen (TArray r a) =
  LTESucc (rewrite lenAppend (encodeNat r) (encodeTy a) in
           transitive (tyDepthLeLen a) (lteAddL (length (encodeNat r)) (length (encodeTy a))))
tyDepthLeLen (TLArray r a) =
  LTESucc (rewrite lenAppend (encodeNat r) (encodeTy a) in
           transitive (tyDepthLeLen a) (lteAddL (length (encodeNat r)) (length (encodeTy a))))
tyDepthLeLen TBuffer = LTESucc LTEZero
tyDepthLeLen (TIORef a) = LTESucc (tyDepthLeLen a)
tyDepthLeLen (TIOArray a) = LTESucc (tyDepthLeLen a)
tyDepthLeLen (TClosure _) = LTESucc LTEZero
tyDepthLeLen (TMemo a) = LTESucc (tyDepthLeLen a)
tyDepthLeLen (THolePtr a) = LTESucc (tyDepthLeLen a)
tyDepthLeLen TReuseTok = LTESucc LTEZero
tyDepthLeLen (TForeign _) = LTESucc LTEZero
tyDepthLeLen TF32 = LTESucc LTEZero
tyDepthLeLen TF16 = LTESucc LTEZero
tyDepthLeLen TBF16 = LTESucc LTEZero

tyListDepthLeLen [] = LTEZero
tyListDepthLeLen (x :: xs) =
  rewrite lenAppend (encodeTy x) (encodeTyElems xs) in
  lteMaxJoin (transitive (tyDepthLeLen x) (lteAddR (length (encodeTy x)) (length (encodeTyElems xs))))
             (transitive (tyListDepthLeLen xs) (lteAddL (length (encodeTy x)) (length (encodeTyElems xs))))

wireTyBoundedRoundtrip : (laws : WirePrimLaws) -> (k : Nat) -> (t : Ty) ->
                         LTE (tyDepth t) k -> (rest : List Bits8) ->
                         decodeTyBounded k (encodeTy t ++ rest) = Right (t, rest)
wireTyListBoundedRoundtrip : (laws : WirePrimLaws) -> (k : Nat) -> (xs : List Ty) ->
                             LTE (tyListDepth xs) k -> (rest : List Bits8) ->
                             decodeTyListBounded k (length xs) (encodeTyElems xs ++ rest) = Right (xs, rest)

wireTyBoundedRoundtrip _ Z TUnit p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TUnit _ _ = Refl
wireTyBoundedRoundtrip _ Z TBool p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TBool _ _ = Refl
wireTyBoundedRoundtrip _ Z (TInt _ _) p _ = absurd p
wireTyBoundedRoundtrip _ (S _) (TInt w s) _ rest =
  rewrite wireWidthRoundtrip w in rewrite wireSignedRoundtrip s in Refl
wireTyBoundedRoundtrip _ Z TF64 p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TF64 _ _ = Refl
wireTyBoundedRoundtrip _ Z TChar p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TChar _ _ = Refl
wireTyBoundedRoundtrip _ Z TBig p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TBig _ _ = Refl
wireTyBoundedRoundtrip _ Z TStr p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TStr _ _ = Refl
wireTyBoundedRoundtrip _ Z TBuilder p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TBuilder _ _ = Refl
wireTyBoundedRoundtrip _ Z THandle p _ = absurd p
wireTyBoundedRoundtrip _ (S _) THandle _ _ = Refl
wireTyBoundedRoundtrip _ Z (TSum _) p _ = absurd p
wireTyBoundedRoundtrip laws (S _) (TSum sid) _ rest = rewrite laws.natLaw sid rest in Refl
wireTyBoundedRoundtrip _ Z (TProd _) p _ = absurd p
wireTyBoundedRoundtrip laws (S k) (TProd xs) (LTESucc p) rest =
  rewrite sym (appendAssociative (encodeNat (length xs)) (encodeTyElems xs) rest) in
  rewrite laws.natLaw (length xs) (encodeTyElems xs ++ rest) in
  rewrite wireTyListBoundedRoundtrip laws k xs p rest in Refl
wireTyBoundedRoundtrip _ Z (TArray _ _) p _ = absurd p
wireTyBoundedRoundtrip laws (S k) (TArray rk a) (LTESucc p) rest =
  rewrite sym (appendAssociative (encodeNat rk) (encodeTy a) rest) in
  rewrite laws.natLaw rk (encodeTy a ++ rest) in
  rewrite wireTyBoundedRoundtrip laws k a p rest in Refl
wireTyBoundedRoundtrip _ Z (TLArray _ _) p _ = absurd p
wireTyBoundedRoundtrip laws (S k) (TLArray rk a) (LTESucc p) rest =
  rewrite sym (appendAssociative (encodeNat rk) (encodeTy a) rest) in
  rewrite laws.natLaw rk (encodeTy a ++ rest) in
  rewrite wireTyBoundedRoundtrip laws k a p rest in Refl
wireTyBoundedRoundtrip _ Z TBuffer p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TBuffer _ _ = Refl
wireTyBoundedRoundtrip _ Z (TIORef _) p _ = absurd p
wireTyBoundedRoundtrip laws (S k) (TIORef a) (LTESucc p) rest =
  rewrite wireTyBoundedRoundtrip laws k a p rest in Refl
wireTyBoundedRoundtrip _ Z (TIOArray _) p _ = absurd p
wireTyBoundedRoundtrip laws (S k) (TIOArray a) (LTESucc p) rest =
  rewrite wireTyBoundedRoundtrip laws k a p rest in Refl
wireTyBoundedRoundtrip _ Z (TClosure _) p _ = absurd p
wireTyBoundedRoundtrip laws (S _) (TClosure cid) _ rest = rewrite laws.natLaw cid rest in Refl
wireTyBoundedRoundtrip _ Z (TMemo _) p _ = absurd p
wireTyBoundedRoundtrip laws (S k) (TMemo a) (LTESucc p) rest =
  rewrite wireTyBoundedRoundtrip laws k a p rest in Refl
wireTyBoundedRoundtrip _ Z (THolePtr _) p _ = absurd p
wireTyBoundedRoundtrip laws (S k) (THolePtr a) (LTESucc p) rest =
  rewrite wireTyBoundedRoundtrip laws k a p rest in Refl
wireTyBoundedRoundtrip _ Z TReuseTok p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TReuseTok _ _ = Refl
wireTyBoundedRoundtrip _ Z (TForeign _) p _ = absurd p
wireTyBoundedRoundtrip laws (S _) (TForeign fid) _ rest = rewrite laws.natLaw fid rest in Refl
wireTyBoundedRoundtrip _ Z TF32 p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TF32 _ _ = Refl
wireTyBoundedRoundtrip _ Z TF16 p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TF16 _ _ = Refl
wireTyBoundedRoundtrip _ Z TBF16 p _ = absurd p
wireTyBoundedRoundtrip _ (S _) TBF16 _ _ = Refl

wireTyListBoundedRoundtrip _ _ [] _ _ = Refl
wireTyListBoundedRoundtrip laws k (x :: xs) p rest =
  let px  = transitive (lteMaxL (tyDepth x) (tyListDepth xs)) p
      pxs = transitive (lteMaxR (tyDepth x) (tyListDepth xs)) p
  in rewrite sym (appendAssociative (encodeTy x) (encodeTyElems xs) rest) in
     rewrite wireTyBoundedRoundtrip laws k x px (encodeTyElems xs ++ rest) in
     rewrite wireTyListBoundedRoundtrip laws k xs pxs rest in Refl

||| Universal `Ty` wire round-trip: `decodeTy (encodeTy t ++ rest) = Right (t, rest)`.
public export
wireTyRoundtrip : (laws : WirePrimLaws) -> (t : Ty) -> (rest : List Bits8) ->
                  decodeTy (encodeTy t ++ rest) = Right (t, rest)
wireTyRoundtrip laws t rest =
  let bound : LTE (tyDepth t) (S (length (encodeTy t ++ rest)))
      bound = lteSuccRight (rewrite lenAppend (encodeTy t) rest in
                            transitive (tyDepthLeLen t) (lteAddR (length (encodeTy t)) (length rest)))
  in wireTyBoundedRoundtrip laws (S (length (encodeTy t ++ rest))) t bound rest

-- Universal Loc, ConstVal, HoleKind, ArgPayload, UOpNode, RegionNode, FnGraph proofs

public export
wireLocRoundtrip : (laws : WirePrimLaws) -> (l : Loc) -> (rest : List Bits8) ->
                   decodeLoc (encodeLoc l ++ rest) = Right (l, rest)
wireLocRoundtrip laws (MkLoc f ln cl) rest =
  rewrite sym (appendAssociative (encodeString f) (encodeNat ln ++ encodeNat cl) rest) in
  rewrite laws.strLaw f ((encodeNat ln ++ encodeNat cl) ++ rest) in
  rewrite sym (appendAssociative (encodeNat ln) (encodeNat cl) rest) in
  rewrite laws.natLaw ln (encodeNat cl ++ rest) in
  rewrite laws.natLaw cl rest in Refl

public export
wireConstRoundtrip : (laws : WirePrimLaws) -> (c : ConstVal) -> (rest : List Bits8) ->
                     decodeConst (encodeConst c ++ rest) = Right (c, rest)
wireConstRoundtrip _ CUnit _ = Refl
wireConstRoundtrip _ (CBool False) _ = Refl
wireConstRoundtrip _ (CBool True) _ = Refl
wireConstRoundtrip laws (CBits w s n) rest =
  rewrite wireWidthRoundtrip w in
  rewrite wireSignedRoundtrip s in
  rewrite laws.intLaw n rest in Refl
wireConstRoundtrip laws (CF64 b) rest = rewrite laws.b64Law b rest in Refl
wireConstRoundtrip laws (CChar c) rest = rewrite laws.charLaw c rest in Refl
wireConstRoundtrip laws (CBig n) rest = rewrite laws.intLaw n rest in Refl
wireConstRoundtrip laws (CStr s) rest = rewrite laws.strLaw s rest in Refl
wireConstRoundtrip laws (CAtom s c) rest =
  rewrite sym (appendAssociative (encodeNat s) (encodeNat c) rest) in
  rewrite laws.natLaw s (encodeNat c ++ rest) in
  rewrite laws.natLaw c rest in Refl
wireConstRoundtrip _ CEmptyBuilder _ = Refl
wireConstRoundtrip _ CNullToken _ = Refl

public export
wireHoleKindRoundtrip : (laws : WirePrimLaws) -> (hk : HoleKind) -> (rest : List Bits8) ->
                        decodeHoleKind (encodeHoleKind hk ++ rest) = Right (hk, rest)
wireHoleKindRoundtrip _ HoleRoot _ = Refl
wireHoleKindRoundtrip laws (HoleField i) rest = rewrite laws.natLaw i rest in Refl
wireHoleKindRoundtrip _ HoleFill _ = Refl
wireHoleKindRoundtrip _ HoleTake _ = Refl

public export
wireArgRoundtrip : (laws : WirePrimLaws) -> (a : ArgPayload) -> (rest : List Bits8) ->
                   decodeArg (encodeArg a ++ rest) = Right (a, rest)
wireArgRoundtrip _ ArgNone _ = Refl
wireArgRoundtrip laws (ArgConst c) rest = rewrite wireConstRoundtrip laws c rest in Refl
wireArgRoundtrip laws (ArgParamSlot i m) rest =
  rewrite sym (appendAssociative (encodeNat i) [ownershipCode m] rest) in
  rewrite laws.natLaw i (ownershipCode m :: rest) in
  rewrite wireOwnershipRoundtrip m in Refl
wireArgRoundtrip _ (ArgAlu a) _ = rewrite wireAluRoundtrip a in Refl
wireArgRoundtrip _ (ArgCast c) _ = rewrite wireCastRoundtrip c in Refl
wireArgRoundtrip laws (ArgGuard g c l) rest =
  rewrite wireGuardRoundtrip g in
  rewrite wireCrashRoundtrip c in
  rewrite wireLocRoundtrip laws l rest in Refl
wireArgRoundtrip laws (ArgCrash c l) rest =
  rewrite wireCrashRoundtrip c in
  rewrite wireLocRoundtrip laws l rest in Refl
wireArgRoundtrip _ (ArgUnreachable False) _ = Refl
wireArgRoundtrip _ (ArgUnreachable True) _ = Refl
wireArgRoundtrip laws (ArgCall i nm) rest =
  rewrite sym (appendAssociative (encodeNat i) (encodeString nm) rest) in
  rewrite laws.natLaw i (encodeString nm ++ rest) in
  rewrite laws.strLaw nm rest in Refl
wireArgRoundtrip laws (ArgExtSym i nm) rest =
  rewrite sym (appendAssociative (encodeNat i) (encodeString nm) rest) in
  rewrite laws.natLaw i (encodeString nm ++ rest) in
  rewrite laws.strLaw nm rest in Refl
wireArgRoundtrip laws (ArgRegion r) rest = rewrite laws.natLaw r rest in Refl
wireArgRoundtrip laws (ArgJump r) rest = rewrite laws.natLaw r rest in Refl
wireArgRoundtrip laws (ArgSwitch arms d) rest =
  rewrite sym (appendAssociative (encodeNat (length arms) ++ encodeListElems (encodePair encodeInteger encodeNat) arms) (encodeNat d) rest) in
  rewrite sym (appendAssociative (encodeNat (length arms)) (encodeListElems (encodePair encodeInteger encodeNat) arms) (encodeNat d ++ rest)) in
  rewrite laws.natLaw (length arms) (encodeListElems (encodePair encodeInteger encodeNat) arms ++ (encodeNat d ++ rest)) in
  rewrite wireListElemsRoundtrip (encodePair encodeInteger encodeNat) (decodePair decodeInteger decodeNat) (wirePairRoundtrip encodeInteger decodeInteger encodeNat decodeNat laws.intLaw laws.natLaw) arms (encodeNat d ++ rest) in
  rewrite laws.natLaw d rest in Refl
wireArgRoundtrip laws (ArgWait r c) rest =
  rewrite sym (appendAssociative (encodeNat r) (encodeNat c) rest) in
  rewrite laws.natLaw r (encodeNat c ++ rest) in
  rewrite laws.natLaw c rest in Refl
wireArgRoundtrip laws (ArgCon s c m) rest =
  rewrite sym (appendAssociative (encodeNat s) (encodeNat c ++ encodeBits64LE m) rest) in
  rewrite laws.natLaw s ((encodeNat c ++ encodeBits64LE m) ++ rest) in
  rewrite sym (appendAssociative (encodeNat c) (encodeBits64LE m) rest) in
  rewrite laws.natLaw c (encodeBits64LE m ++ rest) in
  rewrite laws.b64Law m rest in Refl
wireArgRoundtrip laws (ArgField s c f) rest =
  rewrite sym (appendAssociative (encodeNat s) (encodeNat c ++ encodeNat f) rest) in
  rewrite laws.natLaw s ((encodeNat c ++ encodeNat f) ++ rest) in
  rewrite sym (appendAssociative (encodeNat c) (encodeNat f) rest) in
  rewrite laws.natLaw c (encodeNat f ++ rest) in
  rewrite laws.natLaw f rest in Refl
wireArgRoundtrip laws (ArgLambda c r) rest =
  rewrite sym (appendAssociative (encodeNat c) (encodeNat r) rest) in
  rewrite laws.natLaw c (encodeNat r ++ rest) in
  rewrite laws.natLaw r rest in Refl
wireArgRoundtrip laws (ArgMemoDelay False r) rest = rewrite laws.natLaw r rest in Refl
wireArgRoundtrip laws (ArgMemoDelay True r) rest = rewrite laws.natLaw r rest in Refl
wireArgRoundtrip laws (ArgMemoForce m l) rest =
  rewrite wireMemoRoundtrip m in
  rewrite wireLocRoundtrip laws l rest in Refl
wireArgRoundtrip laws (ArgArrayBuild rk r) rest =
  rewrite sym (appendAssociative (encodeNat rk) (encodeNat r) rest) in
  rewrite laws.natLaw rk (encodeNat r ++ rest) in
  rewrite laws.natLaw r rest in Refl
wireArgRoundtrip laws (ArgArrayView rk) rest = rewrite laws.natLaw rk rest in Refl
wireArgRoundtrip laws (ArgRange ax r) rest =
  rewrite wireAxisRoundtrip ax in rewrite laws.natLaw r rest in Refl
wireArgRoundtrip laws (ArgReduce ac r) rest =
  rewrite wireAcOpRoundtrip ac in rewrite laws.natLaw r rest in Refl
wireArgRoundtrip _ (ArgAlloc ak) _ = rewrite wireAllocRoundtrip ak in Refl
wireArgRoundtrip _ (ArgLoad lm) _ = rewrite wireLoadRoundtrip lm in Refl
wireArgRoundtrip _ (ArgStore sm) _ = rewrite wireStoreRoundtrip sm in Refl
wireArgRoundtrip laws (ArgArrayUpdate r) rest = rewrite laws.natLaw r rest in Refl
wireArgRoundtrip _ (ArgDrop dk) _ = rewrite wireDropRoundtrip dk in Refl
wireArgRoundtrip laws (ArgReuse s c m) rest =
  rewrite sym (appendAssociative (encodeNat s) (encodeNat c ++ encodeBits64LE m) rest) in
  rewrite laws.natLaw s ((encodeNat c ++ encodeBits64LE m) ++ rest) in
  rewrite sym (appendAssociative (encodeNat c) (encodeBits64LE m) rest) in
  rewrite laws.natLaw c (encodeBits64LE m ++ rest) in
  rewrite laws.b64Law m rest in Refl
wireArgRoundtrip laws (ArgHole hk) rest = rewrite wireHoleKindRoundtrip laws hk rest in Refl
wireArgRoundtrip laws (ArgFrame fk n) rest =
  rewrite wireFrameRoundtrip fk in rewrite laws.natLaw n rest in Refl

public export
wireNodeRoundtrip : (laws : WirePrimLaws) -> (nd : UOpNode) -> (rest : List Bits8) ->
                    decodeNode (encodeNode nd ++ rest) = Right (nd, rest)
wireNodeRoundtrip laws (MkUOpNode nid op fl t hm srcs a) rest =
  rewrite sym (appendAssociative (encodeNat nid) ([opCode op] ++ encodeBits16LE fl ++ encodeTy t ++ encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg a) rest) in
  rewrite laws.natLaw nid (([opCode op] ++ encodeBits16LE fl ++ encodeTy t ++ encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg a) ++ rest) in
  rewrite opCodeRoundtrip op in
  rewrite sym (appendAssociative (encodeBits16LE fl) (encodeTy t ++ encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg a) rest) in
  rewrite laws.b16Law fl ((encodeTy t ++ encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg a) ++ rest) in
  rewrite sym (appendAssociative (encodeTy t) (encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg a) rest) in
  rewrite wireTyRoundtrip laws t ((encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg a) ++ rest) in
  rewrite sym (appendAssociative (encodeNat hm) (encodeList encodeNat srcs ++ encodeArg a) rest) in
  rewrite laws.natLaw hm ((encodeList encodeNat srcs ++ encodeArg a) ++ rest) in
  rewrite sym (appendAssociative (encodeList encodeNat srcs) (encodeArg a) rest) in
  rewrite sym (appendAssociative (encodeNat (length srcs)) (encodeListElems encodeNat srcs) (encodeArg a ++ rest)) in
  rewrite laws.natLaw (length srcs) (encodeListElems encodeNat srcs ++ (encodeArg a ++ rest)) in
  rewrite wireListElemsRoundtrip encodeNat decodeNat laws.natLaw srcs (encodeArg a ++ rest) in
  rewrite wireArgRoundtrip laws a rest in Refl

public export
wireRegionRoundtrip : (laws : WirePrimLaws) -> (rn : RegionNode) -> (rest : List Bits8) ->
                      decodeRegion (encodeRegion rn ++ rest) = Right (rn, rest)
wireRegionRoundtrip laws (MkRegionNode rid par knd ps ss tm) rest =
  rewrite sym (appendAssociative (encodeNat rid) (encodeMaybe encodeNat par ++ [rgnKindCode knd] ++ encodeList encodeNat ps ++ encodeList encodeNat ss ++ encodeNat tm) rest) in
  rewrite laws.natLaw rid ((encodeMaybe encodeNat par ++ [rgnKindCode knd] ++ encodeList encodeNat ps ++ encodeList encodeNat ss ++ encodeNat tm) ++ rest) in
  rewrite sym (appendAssociative (encodeMaybe encodeNat par) ([rgnKindCode knd] ++ encodeList encodeNat ps ++ encodeList encodeNat ss ++ encodeNat tm) rest) in
  rewrite wireMaybeRoundtrip encodeNat decodeNat laws.natLaw par (([rgnKindCode knd] ++ encodeList encodeNat ps ++ encodeList encodeNat ss ++ encodeNat tm) ++ rest) in
  rewrite wireRgnKindRoundtrip knd in
  rewrite sym (appendAssociative (encodeList encodeNat ps) (encodeList encodeNat ss ++ encodeNat tm) rest) in
  rewrite sym (appendAssociative (encodeNat (length ps)) (encodeListElems encodeNat ps) ((encodeList encodeNat ss ++ encodeNat tm) ++ rest)) in
  rewrite laws.natLaw (length ps) (encodeListElems encodeNat ps ++ ((encodeList encodeNat ss ++ encodeNat tm) ++ rest)) in
  rewrite wireListElemsRoundtrip encodeNat decodeNat laws.natLaw ps ((encodeList encodeNat ss ++ encodeNat tm) ++ rest) in
  rewrite sym (appendAssociative (encodeList encodeNat ss) (encodeNat tm) rest) in
  rewrite sym (appendAssociative (encodeNat (length ss)) (encodeListElems encodeNat ss) (encodeNat tm ++ rest)) in
  rewrite laws.natLaw (length ss) (encodeListElems encodeNat ss ++ (encodeNat tm ++ rest)) in
  rewrite wireListElemsRoundtrip encodeNat decodeNat laws.natLaw ss (encodeNat tm ++ rest) in
  rewrite laws.natLaw tm rest in Refl

public export
wireFnBodyRoundtrip : (laws : WirePrimLaws) -> (fg : FnGraph) -> (rest : List Bits8) ->
                      decodeFnBody (encodeFnBody fg ++ rest) = Right (fg, rest)
wireFnBodyRoundtrip laws (MkFnGraph nm ps rt root nds rgs) rest =
  let ownLaw : (m : OwnershipMode) -> (r : List Bits8) ->
               decodeTag "ownership" UOp.ExtSym.ownershipFromCode ([ownershipCode m] ++ r) = Right (m, r)
      ownLaw m r = wireTagRoundtrip "ownership" ownershipCode UOp.ExtSym.ownershipFromCode wireOwnershipRoundtrip m r
      encP : (Ty, OwnershipMode) -> List Bits8
      encP = encodePair encodeTy (\m => [ownershipCode m])
      decP : List Bits8 -> Either String ((Ty, OwnershipMode), List Bits8)
      decP = decodePair decodeTy (decodeTag "ownership" UOp.ExtSym.ownershipFromCode)
  in rewrite sym (appendAssociative (encodeString nm) (encodeList encP ps ++ encodeTy rt ++ encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest) in
     rewrite laws.strLaw nm ((encodeList encP ps ++ encodeTy rt ++ encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) ++ rest) in
     rewrite sym (appendAssociative (encodeList encP ps) (encodeTy rt ++ encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest) in
     rewrite wireListRoundtrip laws encP decP (wirePairRoundtrip encodeTy decodeTy (\m => [ownershipCode m]) (decodeTag "ownership" UOp.ExtSym.ownershipFromCode) (wireTyRoundtrip laws) ownLaw) ps ((encodeTy rt ++ encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) ++ rest) in
     rewrite sym (appendAssociative (encodeTy rt) (encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest) in
     rewrite wireTyRoundtrip laws rt ((encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) ++ rest) in
     rewrite sym (appendAssociative (encodeNat root) (encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest) in
     rewrite laws.natLaw root ((encodeList encodeNode nds ++ encodeList encodeRegion rgs) ++ rest) in
     rewrite sym (appendAssociative (encodeList encodeNode nds) (encodeList encodeRegion rgs) rest) in
     rewrite wireListRoundtrip laws encodeNode decodeNode (wireNodeRoundtrip laws) nds (encodeList encodeRegion rgs ++ rest) in
     rewrite wireListRoundtrip laws encodeRegion decodeRegion (wireRegionRoundtrip laws) rgs rest in Refl

||| Universal binary `.uir` wire round-trip theorem for EVERY `FnGraph`.
public export
wireFnRoundtrip : (laws : WirePrimLaws) -> (fg : FnGraph) ->
                  decodeFn (encodeFn fg) = Right fg
wireFnRoundtrip laws fg =
  rewrite sym (appendNilRightNeutral (encodeFnBody fg)) in
  rewrite wireFnBodyRoundtrip laws fg [] in Refl

||| Universal binary `.uir` module container (`UIRM\x01`) round-trip theorem for EVERY `UIRModule`.
public export
wireModuleRoundtrip : (laws : WirePrimLaws) -> (m : UIRModule) ->
                      decodeModule (encodeModule m) = Right m
wireModuleRoundtrip laws (MkUIRModule entry sums fns) =
  let sumLaw : (s : (Nat, List (List Ty))) -> (r : List Bits8) ->
               decodeSumDecl (encodeSumDecl s ++ r) = Right (s, r)
      sumLaw = wirePairRoundtrip encodeNat decodeNat
                 (encodeList (encodeList encodeTy)) (decodeList (decodeList decodeTy))
                 laws.natLaw
                 (wireListRoundtrip laws (encodeList encodeTy) (decodeList decodeTy)
                   (wireListRoundtrip laws encodeTy decodeTy (wireTyRoundtrip laws)))
  in rewrite laws.strLaw entry (encodeList encodeSumDecl sums ++ encodeList encodeFnBody fns) in
     rewrite wireListRoundtrip laws encodeSumDecl decodeSumDecl sumLaw sums (encodeList encodeFnBody fns) in
     rewrite sym (appendNilRightNeutral (encodeList encodeFnBody fns)) in
     rewrite wireListRoundtrip laws encodeFnBody decodeFnBody (wireFnBodyRoundtrip laws) fns [] in Refl
