-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Universal structural round-trip proofs for the canonical binary `.uir`
||| wire format (`UOp.Wire`), culminating in `wireFnRoundtrip`:
||| `decodeFn (encodeFn g) = Right g` when each reduction agrees with its node type.
module UOp.WireProofs

import Control.WellFounded
import Data.DPair
import Data.List
import Data.List.Quantifiers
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

-- Universal fuel-free `Ty` round-trip proof over `SizeAccessible`

decodeNatBoundAuxRight :
  (bs : List Bits8) -> (res : Either String (Nat, List Bits8)) ->
  (eq : decodeNat bs = res) -> (n : Nat) -> (r : List Bits8) ->
  res = Right (n, r) ->
  (q : LTE (length r) (length bs) ** decodeNatBoundAux bs res eq = Right (n, Element r q))
decodeNatBoundAuxRight bs (Right (n, r)) eq n r Refl = (decodeNatLe bs n r eq ** Refl)
decodeNatBoundAuxRight _  (Left _)       _  _ _ prf  = absurd prf

wireNatBoundLaw :
  (laws : WirePrimLaws) -> (n : Nat) -> (rest : List Bits8) ->
  (q : LTE (length rest) (length (encodeNat n ++ rest)) **
    decodeNatBound (encodeNat n ++ rest) = Right (n, Element rest q))
wireNatBoundLaw laws n rest =
  decodeNatBoundAuxRight (encodeNat n ++ rest) (decodeNat (encodeNat n ++ rest)) Refl n rest (laws.natLaw n rest)

mutual
  wireTyAccRoundtrip :
    (laws : WirePrimLaws) -> (t : Ty) -> (rest : List Bits8) ->
    (acc : SizeAccessible (encodeTy t ++ rest)) ->
    (p : LT (length rest) (length (encodeTy t ++ rest)) **
      decodeTyAcc (encodeTy t ++ rest) acc = Right (t, Element rest p))
  wireTyAccRoundtrip _ TUnit rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TBool rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ (TInt w s) rest (Access _) =
    (LTESucc (lteSuccRight (lteSuccRight reflexive)) **
      rewrite wireWidthRoundtrip w in rewrite wireSignedRoundtrip s in Refl)
  wireTyAccRoundtrip _ TF64 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TChar rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TBig rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TStr rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TBuilder rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ THandle rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip laws (TSum sid) rest (Access _) =
    let (q ** eqN) = wireNatBoundLaw laws sid rest
    in (LTESucc q ** rewrite eqN in Refl)
  wireTyAccRoundtrip laws (TProd xs) rest acc =
    stepProd laws xs rest ((encodeNat (length xs) ++ encodeTyElems xs) ++ rest)
      (sym (appendAssociative (encodeNat (length xs)) (encodeTyElems xs) rest)) acc
  wireTyAccRoundtrip laws (TArray rk a) rest acc =
    stepArray laws rk a rest ((encodeNat rk ++ encodeTy a) ++ rest)
      (sym (appendAssociative (encodeNat rk) (encodeTy a) rest)) acc
  wireTyAccRoundtrip laws (TLArray rk a) rest acc =
    stepLArray laws rk a rest ((encodeNat rk ++ encodeTy a) ++ rest)
      (sym (appendAssociative (encodeNat rk) (encodeTy a) rest)) acc
  wireTyAccRoundtrip _ TBuffer rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip laws (TIORef a) rest (Access rec) =
    let (p1 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTy a ++ rest) (LTESucc reflexive))
    in (lteSuccRight p1 ** rewrite eqA in Refl)
  wireTyAccRoundtrip laws (TIOArray a) rest (Access rec) =
    let (p1 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTy a ++ rest) (LTESucc reflexive))
    in (lteSuccRight p1 ** rewrite eqA in Refl)
  wireTyAccRoundtrip laws (TClosure cid) rest (Access _) =
    let (q ** eqN) = wireNatBoundLaw laws cid rest
    in (LTESucc q ** rewrite eqN in Refl)
  wireTyAccRoundtrip laws (TMemo a) rest (Access rec) =
    let (p1 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTy a ++ rest) (LTESucc reflexive))
    in (lteSuccRight p1 ** rewrite eqA in Refl)
  wireTyAccRoundtrip laws (THolePtr a) rest (Access rec) =
    let (p1 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTy a ++ rest) (LTESucc reflexive))
    in (lteSuccRight p1 ** rewrite eqA in Refl)
  wireTyAccRoundtrip _ TReuseTok rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip laws (TForeign fid) rest (Access _) =
    let (q ** eqN) = wireNatBoundLaw laws fid rest
    in (LTESucc q ** rewrite eqN in Refl)
  wireTyAccRoundtrip _ TF32 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TF16 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TBF16 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TF8E4M3 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TF8E5M2 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ (TPacked4 k) rest (Access _) =
    (LTESucc (lteSuccRight reflexive) ** rewrite wirePacked4Roundtrip k in Refl)
  wireTyAccRoundtrip laws (TVec n a) rest acc =
    stepVec laws n a rest ((encodeNat n ++ encodeTy a) ++ rest)
      (sym (appendAssociative (encodeNat n) (encodeTy a) rest)) acc

  stepProd :
    (laws : WirePrimLaws) -> (xs : List Ty) -> (rest : List Bits8) ->
    (bs : List Bits8) -> bs = encodeNat (length xs) ++ (encodeTyElems xs ++ rest) ->
    (acc : SizeAccessible (10 :: bs)) ->
    (p : LT (length rest) (length (10 :: bs)) **
      decodeTyAcc (10 :: bs) acc = Right (TProd xs, Element rest p))
  stepProd laws xs rest _ Refl (Access rec) =
    let (q ** eqN) = wireNatBoundLaw laws (length xs) (encodeTyElems xs ++ rest)
        (q2 ** eqL) = wireTyListAccRoundtrip laws xs rest (rec (encodeTyElems xs ++ rest) (LTESucc q))
    in (LTESucc (transitive q2 q) ** rewrite eqN in rewrite eqL in Refl)

  stepArray :
    (laws : WirePrimLaws) -> (rk : Nat) -> (a : Ty) -> (rest : List Bits8) ->
    (bs : List Bits8) -> bs = encodeNat rk ++ (encodeTy a ++ rest) ->
    (acc : SizeAccessible (11 :: bs)) ->
    (p : LT (length rest) (length (11 :: bs)) **
      decodeTyAcc (11 :: bs) acc = Right (TArray rk a, Element rest p))
  stepArray laws rk a rest _ Refl (Access rec) =
    let (q ** eqN) = wireNatBoundLaw laws rk (encodeTy a ++ rest)
        (p2 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTy a ++ rest) (LTESucc q))
    in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)

  stepLArray :
    (laws : WirePrimLaws) -> (rk : Nat) -> (a : Ty) -> (rest : List Bits8) ->
    (bs : List Bits8) -> bs = encodeNat rk ++ (encodeTy a ++ rest) ->
    (acc : SizeAccessible (12 :: bs)) ->
    (p : LT (length rest) (length (12 :: bs)) **
      decodeTyAcc (12 :: bs) acc = Right (TLArray rk a, Element rest p))
  stepLArray laws rk a rest _ Refl (Access rec) =
    let (q ** eqN) = wireNatBoundLaw laws rk (encodeTy a ++ rest)
        (p2 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTy a ++ rest) (LTESucc q))
    in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)

  stepVec :
    (laws : WirePrimLaws) -> (n : Nat) -> (a : Ty) -> (rest : List Bits8) ->
    (bs : List Bits8) -> bs = encodeNat n ++ (encodeTy a ++ rest) ->
    (acc : SizeAccessible (27 :: bs)) ->
    (p : LT (length rest) (length (27 :: bs)) **
      decodeTyAcc (27 :: bs) acc = Right (TVec n a, Element rest p))
  stepVec laws n a rest _ Refl (Access rec) =
    let (q ** eqN) = wireNatBoundLaw laws n (encodeTy a ++ rest)
        (p2 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTy a ++ rest) (LTESucc q))
    in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)

  wireTyListAccRoundtrip :
    (laws : WirePrimLaws) -> (xs : List Ty) -> (rest : List Bits8) ->
    (acc : SizeAccessible (encodeTyElems xs ++ rest)) ->
    (q : LTE (length rest) (length (encodeTyElems xs ++ rest)) **
      decodeTyListAcc (length xs) (encodeTyElems xs ++ rest) acc = Right (xs, Element rest q))
  wireTyListAccRoundtrip _ [] rest _ = (reflexive ** Refl)
  wireTyListAccRoundtrip laws (x :: xs) rest acc =
    stepList laws x xs rest ((encodeTy x ++ encodeTyElems xs) ++ rest)
      (sym (appendAssociative (encodeTy x) (encodeTyElems xs) rest)) acc

  stepList :
    (laws : WirePrimLaws) -> (x : Ty) -> (xs : List Ty) -> (rest : List Bits8) ->
    (bs : List Bits8) -> bs = encodeTy x ++ (encodeTyElems xs ++ rest) ->
    (acc : SizeAccessible bs) ->
    (q : LTE (length rest) (length bs) **
      decodeTyListAcc (S (length xs)) bs acc = Right (x :: xs, Element rest q))
  stepList laws x xs rest _ Refl (Access rec) =
    let (p1 ** eqX) = wireTyAccRoundtrip laws x (encodeTyElems xs ++ rest) (Access rec)
        (q2 ** eqXs) = wireTyListAccRoundtrip laws xs rest (rec (encodeTyElems xs ++ rest) p1)
    in (transitive q2 (lteSuccLeft p1) ** rewrite eqX in rewrite eqXs in Refl)

||| Universal `Ty` wire round-trip: `decodeTy (encodeTy t ++ rest) = Right (t, rest)`.
public export
wireTyRoundtrip : (laws : WirePrimLaws) -> (t : Ty) -> (rest : List Bits8) ->
                  decodeTy (encodeTy t ++ rest) = Right (t, rest)
wireTyRoundtrip laws t rest =
  let (_ ** eq) = wireTyAccRoundtrip laws t rest (sizeAccessible (encodeTy t ++ rest))
  in rewrite eq in Refl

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
wireArgRoundtrip _ (ArgAlu a) rest = rewrite wireAluRoundtrip a rest in Refl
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
wireArgRoundtrip _ (ArgBarrier sc) _ = rewrite wireMemScopeRoundtrip sc in Refl
wireArgRoundtrip _ (ArgAtomic sc ch) _ =
  rewrite wireMemScopeRoundtrip sc in rewrite wireCacheHintRoundtrip ch in Refl
wireArgRoundtrip _ (ArgShuffle sm) _ = rewrite wireShuffleRoundtrip sm in Refl
wireArgRoundtrip _ (ArgAsyncCopy ak) _ = rewrite wireAsyncCopyRoundtrip ak in Refl

-- A reduction's accumulator type occurs only once on the wire. A raw
-- arena can still pair a checked step with a different node type.
public export
WireResult : Instruction -> Ty -> Type
WireResult (InstReduce step _) t = t = step.stateTy
WireResult _ _ = ()

public export
WireNode : UOpNode -> Type
WireNode nd = WireResult nd.instr nd.ty

public export
WireGraph : FnGraph -> Type
WireGraph fg = All WireNode fg.nodes

0 stepRoundtrip : (s : ScalarStep) -> scalarStep s.operation s.stateTy = Just s
stepRoundtrip (MkScalarStep _ _ ReduceInt) = Refl
stepRoundtrip (MkScalarStep _ _ ReduceAnd) = Refl
stepRoundtrip (MkScalarStep _ _ ReduceOr) = Refl
stepRoundtrip (MkScalarStep _ _ ReduceXor) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFAdd {flt = AFF16})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFAdd {flt = AFBF16})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFAdd {flt = AFF32})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFAdd {flt = AFF64})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMul {flt = AFF16})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMul {flt = AFBF16})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMul {flt = AFF32})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMul {flt = AFF64})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMin {flt = AFF16})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMin {flt = AFBF16})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMin {flt = AFF32})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMin {flt = AFF64})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMax {flt = AFF16})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMax {flt = AFBF16})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMax {flt = AFF32})) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMax {flt = AFF64})) = Refl

public export
0 instructionRoundtrip : {t : Ty} -> (ins : Instruction) -> {auto 0 valid : WireResult ins t} ->
                         decodeInstruction t (instructionOp ins) (instructionArg ins) = Right ins
instructionRoundtrip (InstConst _)       = Refl
instructionRoundtrip (InstParam _ _)     = Refl
instructionRoundtrip (InstAlu _)         = Refl
instructionRoundtrip (InstCast _)        = Refl
instructionRoundtrip InstWhere           = Refl
instructionRoundtrip (InstGuard _ _ _)   = Refl
instructionRoundtrip (InstJoin _)        = Refl
instructionRoundtrip (InstLoop _)        = Refl
instructionRoundtrip (InstSwitch _ _)    = Refl
instructionRoundtrip (InstWait _ _)      = Refl
instructionRoundtrip (InstCon _ _ _)     = Refl
instructionRoundtrip (InstField _ _ _)   = Refl
instructionRoundtrip InstTag             = Refl
instructionRoundtrip (InstLambda _ _)    = Refl
instructionRoundtrip InstApply           = Refl
instructionRoundtrip (InstMemoDelay _ _) = Refl
instructionRoundtrip (InstMemoForce _ _) = Refl
instructionRoundtrip (InstArrayBuild _ _) = Refl
instructionRoundtrip InstArrayIndex      = Refl
instructionRoundtrip (InstArrayView _)   = Refl
instructionRoundtrip (InstRange _ _)     = Refl
instructionRoundtrip (InstReduce step _) {valid = Refl} = rewrite stepRoundtrip step in Refl
instructionRoundtrip (InstBarrier _)     = Refl
instructionRoundtrip (InstAlloc _)       = Refl
instructionRoundtrip (InstLoad _)        = Refl
instructionRoundtrip (InstStore _)       = Refl
instructionRoundtrip (InstExchange _ _)  = Refl
instructionRoundtrip (InstArrayUpdate _) = Refl
instructionRoundtrip (InstShuffle _)     = Refl
instructionRoundtrip (InstAsyncCopy _)   = Refl
instructionRoundtrip InstDup             = Refl
instructionRoundtrip (InstDrop _)        = Refl
instructionRoundtrip InstIsUnique        = Refl
instructionRoundtrip InstReset           = Refl
instructionRoundtrip (InstReuse _ _ _)   = Refl
instructionRoundtrip (InstHole _)        = Refl
instructionRoundtrip (InstFrameOp _ _)   = Refl
instructionRoundtrip (InstCall _ _)      = Refl
instructionRoundtrip (InstTailCall _ _)  = Refl
instructionRoundtrip (InstExtCall _ _)   = Refl
instructionRoundtrip InstReturn          = Refl
instructionRoundtrip (InstJump _)        = Refl
instructionRoundtrip (InstCrash _ _)     = Refl
instructionRoundtrip (InstUnreachable _) = Refl

public export
0 wireNodeRoundtrip : (laws : WirePrimLaws) -> (nd : UOpNode) -> (0 valid : WireNode nd) -> (rest : List Bits8) ->
                    decodeNode (encodeNode nd ++ rest) = Right (nd, rest)
wireNodeRoundtrip laws (MkUOpNode nid fl t hm srcs ins) valid rest =
  rewrite sym (appendAssociative (encodeNat nid) ([opCode (instructionOp ins)] ++ encodeBits16LE fl ++ encodeTy t ++ encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg (instructionArg ins)) rest) in
  rewrite laws.natLaw nid (([opCode (instructionOp ins)] ++ encodeBits16LE fl ++ encodeTy t ++ encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg (instructionArg ins)) ++ rest) in
  rewrite opCodeRoundtrip (instructionOp ins) in
  rewrite sym (appendAssociative (encodeBits16LE fl) (encodeTy t ++ encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg (instructionArg ins)) rest) in
  rewrite laws.b16Law fl ((encodeTy t ++ encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg (instructionArg ins)) ++ rest) in
  rewrite sym (appendAssociative (encodeTy t) (encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg (instructionArg ins)) rest) in
  rewrite wireTyRoundtrip laws t ((encodeNat hm ++ encodeList encodeNat srcs ++ encodeArg (instructionArg ins)) ++ rest) in
  rewrite sym (appendAssociative (encodeNat hm) (encodeList encodeNat srcs ++ encodeArg (instructionArg ins)) rest) in
  rewrite laws.natLaw hm ((encodeList encodeNat srcs ++ encodeArg (instructionArg ins)) ++ rest) in
  rewrite sym (appendAssociative (encodeList encodeNat srcs) (encodeArg (instructionArg ins)) rest) in
  rewrite sym (appendAssociative (encodeNat (length srcs)) (encodeListElems encodeNat srcs) (encodeArg (instructionArg ins) ++ rest)) in
  rewrite laws.natLaw (length srcs) (encodeListElems encodeNat srcs ++ (encodeArg (instructionArg ins) ++ rest)) in
  rewrite wireListElemsRoundtrip encodeNat decodeNat laws.natLaw srcs (encodeArg (instructionArg ins) ++ rest) in
  rewrite wireArgRoundtrip laws (instructionArg ins) rest in
  rewrite instructionRoundtrip {t} ins {valid} in Refl

||| Taking the result type from the checked step discharges the wire premise.
public export
0 wireReductionRoundtrip : (laws : WirePrimLaws) -> (step : ScalarStep) ->
                           (u : UOpId) -> (flags : Bits16) -> (home : RegionId) ->
                           (extent, seed : UOpId) -> (body : RegionId) -> (rest : List Bits8) ->
                           let nd = MkUOpNode u flags step.stateTy home [extent, seed] (InstReduce step body)
                           in decodeNode (encodeNode nd ++ rest) = Right (nd, rest)
wireReductionRoundtrip laws step u flags home extent seed body rest = wireNodeRoundtrip laws _ Refl rest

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

0 wireListWhere :
  (laws : WirePrimLaws) -> (p : a -> Type) ->
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either String (a, List Bits8)) ->
  ((x : a) -> (0 ok : p x) -> (r : List Bits8) -> dec (enc x ++ r) = Right (x, r)) ->
  (xs : List a) -> (0 valid : All p xs) -> (rest : List Bits8) ->
  decodeList dec (encodeList enc xs ++ rest) = Right (xs, rest)
wireListWhere laws p enc dec law xs valid rest =
  rewrite sym (appendAssociative (encodeNat (length xs)) (encodeListElems enc xs) rest) in
  rewrite laws.natLaw (length xs) (encodeListElems enc xs ++ rest) in
  elems xs valid
  where
    0 elems : (ys : List a) -> All p ys ->
      decodeListElems dec (length ys) (encodeListElems enc ys ++ rest) = Right (ys, rest)
    elems [] [] = Refl
    elems (y :: ys) (ok :: more) =
      rewrite sym (appendAssociative (enc y) (encodeListElems enc ys) rest) in
      rewrite law y ok (encodeListElems enc ys ++ rest) in
      rewrite elems ys more in Refl

public export
0 wireFnBodyRoundtrip : (laws : WirePrimLaws) -> (fg : FnGraph) -> (0 valid : WireGraph fg) -> (rest : List Bits8) ->
                      decodeFnBody (encodeFnBody fg ++ rest) = Right (fg, rest)
wireFnBodyRoundtrip laws (MkFnGraph nm ps rt root nds rgs) valid rest =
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
     rewrite wireListWhere laws WireNode encodeNode decodeNode (wireNodeRoundtrip laws) nds valid (encodeList encodeRegion rgs ++ rest) in
     rewrite wireListRoundtrip laws encodeRegion decodeRegion (wireRegionRoundtrip laws) rgs rest in Refl

||| The node type supplies each reduction's accumulator when decoding.
public export
0 wireFnRoundtrip : (laws : WirePrimLaws) -> (fg : FnGraph) -> (0 valid : WireGraph fg) ->
                  decodeFn (encodeFn fg) = Right fg
wireFnRoundtrip laws fg valid =
  rewrite sym (appendNilRightNeutral (encodeFnBody fg)) in
  rewrite wireFnBodyRoundtrip laws fg valid [] in Refl

||| A module needs only the same accumulator agreement as its functions.
public export
0 wireModuleRoundtrip : (laws : WirePrimLaws) -> (m : UIRModule) -> (0 valid : All WireGraph m.fns) ->
                      decodeModule (encodeModule m) = Right m
wireModuleRoundtrip laws (MkUIRModule entry sums fns) valid =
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
     rewrite wireListWhere laws WireGraph encodeFnBody decodeFnBody (wireFnBodyRoundtrip laws) fns valid [] in Refl
