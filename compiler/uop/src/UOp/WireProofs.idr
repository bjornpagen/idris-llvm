-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Universal structural round-trip and converse-canonicality proofs for the
||| canonical binary `.uir` wire format (`UOp.Wire`), culminating in
||| `wireFnRoundtrip`, `wireModuleRoundtrip`, and `decodeFieldsCanon`.
module UOp.WireProofs

import Control.WellFounded
import Data.Bits
import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Proofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

||| Primitive numeric and string-packing round-trip laws (the leaf codecs over
||| `Bits64`/`Integer`/`Char` arithmetic plus primitive `pack . unpack = id`;
||| string list framing and all structural codecs are proved universally below).
public export
record WirePrimLaws where
  constructor MkWirePrimLaws
  0 natLaw     : (n : Nat) -> (rest : List Bits8) -> decodeNat (encodeNat n ++ rest) = Right (n, rest)
  0 intLaw     : (i : Integer) -> (rest : List Bits8) -> decodeInteger (encodeInteger i ++ rest) = Right (i, rest)
  0 b64Law     : (b : Bits64) -> (rest : List Bits8) -> decodeBits64LE (encodeBits64LE b ++ rest) = Right (b, rest)
  0 charLaw    : (c : Char) -> (rest : List Bits8) -> decodeChar (encodeChar c ++ rest) = Right (c, rest)
  0 packUnpack : (s : String) -> pack (unpack s) = s

||| Primitive converse-canonicality laws for the leaf numeric codecs and
||| `unpack . pack = id`; all structural framing, tags, types, instructions,
||| and regions are proved canonical universally below.
public export
record WirePrimCanon where
  constructor MkWirePrimCanon
  0 natCanon   : (bs : List Bits8) -> (n : Nat) -> (rest : List Bits8) ->
                 decodeNat bs = Right (n, rest) -> encodeNat n ++ rest = bs
  0 intCanon   : (bs : List Bits8) -> (i : Integer) -> (rest : List Bits8) ->
                 decodeInteger bs = Right (i, rest) -> encodeInteger i ++ rest = bs
  0 b64Canon   : (bs : List Bits8) -> (b : Bits64) -> (rest : List Bits8) ->
                 decodeBits64LE bs = Right (b, rest) -> encodeBits64LE b ++ rest = bs
  0 charCanon  : (bs : List Bits8) -> (c : Char) -> (rest : List Bits8) ->
                 decodeChar bs = Right (c, rest) -> encodeChar c ++ rest = bs
  0 unpackPack : (cs : List Char) -> unpack (pack cs) = cs

-- Canonicality predicate for fixed-width constant payloads

public export
CanonConst : ConstVal -> Type
CanonConst (CBits w _ n) = maskBits w n = n
CanonConst _             = ()

public export
CanonInstr : Instruction -> Type
CanonInstr (InstConst c) = CanonConst c
CanonInstr _             = ()

public export
data AllElems : (a -> Type) -> List a -> Type where
  AllNil  : AllElems p []
  AllCons : p x -> AllElems p xs -> AllElems p (x :: xs)

public export
CanonNodes : List UOpNode -> Type
CanonNodes = AllElems (\nd => CanonInstr nd.instr)

public export
CanonFns : List FnGraph -> Type
CanonFns = AllElems (\fg => CanonNodes fg.nodes)

0 decEqRefl : {0 a : Type} -> (dec : (x, y : a) -> Dec (x = y)) -> (x : a) -> dec x x = Yes Refl
decEqRefl dec x with (dec x x)
  _ | Yes Refl = Refl
  _ | No neq   = void (neq Refl)

0 rejectNonCanonDec : (w : Width) -> (s : Signedness) -> (n : Integer) -> (rest : List Bits8) ->
                      (0 bad : Not (n = maskBits w n)) -> (0 d : Dec (n = maskBits w n)) ->
                      checkCanonBitsDec w s n rest d = Left (ErrNonCanonicalBits w n)
rejectNonCanonDec _ _ _ _ bad (Yes eq) = void (bad eq)
rejectNonCanonDec _ _ _ _ _   (No  _)  = Refl

-- Combinator round-trip proofs

public export
0 wireTagRoundtrip : (k : TagKind) -> (enc : a -> Bits8) -> (dec : Bits8 -> Maybe a) ->
                     (0 law : (x : a) -> dec (enc x) = Just x) ->
                     (x : a) -> (rest : List Bits8) ->
                     decodeTag k dec (enc x :: rest) = Right (x, rest)
wireTagRoundtrip _ enc dec law x rest = rewrite law x in Refl

public export
0 wirePairRoundtrip :
  {0 e : Type} ->
  (encA : a -> List Bits8) -> (decA : List Bits8 -> Either e (a, List Bits8)) ->
  (encB : b -> List Bits8) -> (decB : List Bits8 -> Either e (b, List Bits8)) ->
  (0 lawA : (x : a) -> (r : List Bits8) -> decA (encA x ++ r) = Right (x, r)) ->
  (0 lawB : (y : b) -> (r : List Bits8) -> decB (encB y ++ r) = Right (y, r)) ->
  (p : (a, b)) -> (rest : List Bits8) ->
  decodePair decA decB (encodePair encA encB p ++ rest) = Right (p, rest)
wirePairRoundtrip encA decA encB decB lawA lawB (x, y) rest =
  rewrite sym (appendAssociative (encA x) (encB y) rest) in
  rewrite lawA x (encB y ++ rest) in
  rewrite lawB y rest in Refl

public export
0 wireMaybeRoundtrip :
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either WireError (a, List Bits8)) ->
  (0 law : (x : a) -> (r : List Bits8) -> dec (enc x ++ r) = Right (x, r)) ->
  (m : Maybe a) -> (rest : List Bits8) ->
  decodeMaybe dec (encodeMaybe enc m ++ rest) = Right (m, rest)
wireMaybeRoundtrip _ _ _ Nothing _ = Refl
wireMaybeRoundtrip _ _ law (Just x) rest = rewrite law x rest in Refl

public export
0 wireListElemsRoundtrip :
  {0 e : Type} ->
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either e (a, List Bits8)) ->
  (0 law : (x : a) -> (r : List Bits8) -> dec (enc x ++ r) = Right (x, r)) ->
  (xs : List a) -> (rest : List Bits8) ->
  decodeListElems dec (length xs) (encodeListElems enc xs ++ rest) = Right (xs, rest)
wireListElemsRoundtrip _ _ _ [] _ = Refl
wireListElemsRoundtrip enc dec law (x :: xs) rest =
  rewrite sym (appendAssociative (enc x) (encodeListElems enc xs) rest) in
  rewrite law x (encodeListElems enc xs ++ rest) in
  rewrite wireListElemsRoundtrip enc dec law xs rest in Refl

public export
0 wireListElemsPredRoundtrip :
  {0 e : Type} -> {0 p : a -> Type} ->
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either e (a, List Bits8)) ->
  (0 law : (x : a) -> (0 _ : p x) -> (r : List Bits8) -> dec (enc x ++ r) = Right (x, r)) ->
  (xs : List a) -> (0 ok : AllElems p xs) -> (rest : List Bits8) ->
  decodeListElems dec (length xs) (encodeListElems enc xs ++ rest) = Right (xs, rest)
wireListElemsPredRoundtrip _ _ _ [] AllNil _ = Refl
wireListElemsPredRoundtrip enc dec law (x :: xs) (AllCons px pxs) rest =
  rewrite sym (appendAssociative (enc x) (encodeListElems enc xs) rest) in
  rewrite law x px (encodeListElems enc xs ++ rest) in
  rewrite wireListElemsPredRoundtrip enc dec law xs pxs rest in Refl

public export
0 wireListPredRoundtrip :
  {0 p : a -> Type} ->
  (0 laws : WirePrimLaws) ->
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either WireError (a, List Bits8)) ->
  (0 law : (x : a) -> (0 _ : p x) -> (r : List Bits8) -> dec (enc x ++ r) = Right (x, r)) ->
  (xs : List a) -> (0 ok : AllElems p xs) -> (rest : List Bits8) ->
  decodeList dec (encodeList enc xs ++ rest) = Right (xs, rest)
wireListPredRoundtrip laws enc dec law xs ok rest =
  rewrite sym (appendAssociative (encodeNat (length xs)) (encodeListElems enc xs) rest) in
  rewrite laws.natLaw (length xs) (encodeListElems enc xs ++ rest) in
  wireListElemsPredRoundtrip enc dec law xs ok rest

public export
0 wireListRoundtrip :
  (0 laws : WirePrimLaws) ->
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either WireError (a, List Bits8)) ->
  (0 law : (x : a) -> (r : List Bits8) -> dec (enc x ++ r) = Right (x, r)) ->
  (xs : List a) -> (rest : List Bits8) ->
  decodeList dec (encodeList enc xs ++ rest) = Right (xs, rest)
wireListRoundtrip laws enc dec law xs rest =
  rewrite sym (appendAssociative (encodeNat (length xs)) (encodeListElems enc xs) rest) in
  rewrite laws.natLaw (length xs) (encodeListElems enc xs ++ rest) in
  wireListElemsRoundtrip enc dec law xs rest

||| Derived string round-trip: follows directly from `natLaw`, `charLaw`, and `packUnpack`.
public export
0 wireStringRoundtrip : (0 laws : WirePrimLaws) -> (s : String) -> (rest : List Bits8) ->
                        decodeString (encodeString s ++ rest) = Right (s, rest)
wireStringRoundtrip laws s rest =
  rewrite wireListRoundtrip laws encodeChar decodeChar laws.charLaw (unpack s) rest in
  rewrite laws.packUnpack s in Refl

-- Universal fuel-free `Ty` round-trip proof over `SizeAccessible`

0 decodeNatBoundAuxRight :
  (bs : List Bits8) -> (res : Either WireError (Nat, List Bits8)) ->
  (0 eq : decodeNat bs = res) -> (n : _) -> (r : List Bits8) ->
  res = Right (n, r) ->
  (q : LTE (length r) (length bs) ** decodeNatBoundAux bs res eq = Right (n, Element r q))
decodeNatBoundAuxRight bs (Right (n, r)) eq n r Refl = (decodeNatLe bs n r eq ** Refl)
decodeNatBoundAuxRight _  (Left _)       _  _ _ prf  = absurd prf

0 wireNatBoundLaw :
  (0 laws : WirePrimLaws) -> (n : _) -> (rest : List Bits8) ->
  (q : LTE (length rest) (length (encodeNat n ++ rest)) **
    decodeNatBound (encodeNat n ++ rest) = Right (n, Element rest q))
wireNatBoundLaw laws n rest =
  decodeNatBoundAuxRight (encodeNat n ++ rest) (decodeNat (encodeNat n ++ rest)) Refl n rest (laws.natLaw n rest)

0 decodeB64BoundAuxRight :
  (bs : List Bits8) -> (res : Either WireError (Bits64, List Bits8)) ->
  (0 eq : decodeBits64LE bs = res) -> (v : Bits64) -> (r : List Bits8) ->
  res = Right (v, r) ->
  (q : LTE (length r) (length bs) ** decodeBits64LEBoundAux bs res eq = Right (v, Element r q))
decodeB64BoundAuxRight bs (Right (v, r)) eq v r Refl = (decodeBits64LELe bs v r eq ** Refl)
decodeB64BoundAuxRight _  (Left _)       _  _ _ prf  = absurd prf

0 wireB64BoundLaw :
  (0 laws : WirePrimLaws) -> (v : Bits64) -> (rest : List Bits8) ->
  (q : LTE (length rest) (length (encodeBits64LE v ++ rest)) **
    decodeBits64LEBound (encodeBits64LE v ++ rest) = Right (v, Element rest q))
wireB64BoundLaw laws v rest =
  decodeB64BoundAuxRight (encodeBits64LE v ++ rest) (decodeBits64LE (encodeBits64LE v ++ rest)) Refl v rest (laws.b64Law v rest)

0 encodeTyOntoApp : (t : Ty) -> (acc : List Bits8) -> encodeTy t ++ acc = encodeTyOnto t acc
0 encodeTyElemsOntoApp : (ts : List Ty) -> (acc : List Bits8) -> encodeTyElems ts ++ acc = encodeTyElemsOnto ts acc

encodeTyOntoApp TUnit         _   = Refl
encodeTyOntoApp TBool         _   = Refl
encodeTyOntoApp (TInt _ _)    _   = Refl
encodeTyOntoApp TF64          _   = Refl
encodeTyOntoApp TChar         _   = Refl
encodeTyOntoApp TBig          _   = Refl
encodeTyOntoApp TStr          _   = Refl
encodeTyOntoApp TBuilder      _   = Refl
encodeTyOntoApp (TSum k)      acc =
  cong (tyTagCode TyTSum ::) (rewrite appendNilRightNeutral (encodeNat k) in Refl)
encodeTyOntoApp (TProd xs)    acc =
  cong (tyTagCode TyTProd ::) $
    trans (sym (appendAssociative (encodeNat (length xs)) (encodeTyElems xs) acc))
          (cong (encodeNat (length xs) ++) (encodeTyElemsOntoApp xs acc))
encodeTyOntoApp (TArray r a)  acc =
  cong (tyTagCode TyTArray ::) $
    trans (sym (appendAssociative (encodeNat r) (encodeTy a) acc))
          (cong (encodeNat r ++) (encodeTyOntoApp a acc))
encodeTyOntoApp (TLArray r a) acc =
  cong (tyTagCode TyTLArray ::) $
    trans (sym (appendAssociative (encodeNat r) (encodeTy a) acc))
          (cong (encodeNat r ++) (encodeTyOntoApp a acc))
encodeTyOntoApp TBuffer       _   = Refl
encodeTyOntoApp (TIORef a)    acc = cong (tyTagCode TyTIORef ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (TIOArray a)  acc = cong (tyTagCode TyTIOArray ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (TClosure k)  acc =
  cong (tyTagCode TyTClosure ::) (rewrite appendNilRightNeutral (encodeNat k) in Refl)
encodeTyOntoApp (TMemo a)     acc = cong (tyTagCode TyTMemo ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (THolePtr a)  acc = cong (tyTagCode TyTHolePtr ::) (encodeTyOntoApp a acc)
encodeTyOntoApp TReuseTok     _   = Refl
encodeTyOntoApp TF32          _   = Refl
encodeTyOntoApp TF16          _   = Refl
encodeTyOntoApp TBF16         _   = Refl
encodeTyOntoApp TF8E4M3       _   = Refl
encodeTyOntoApp TF8E5M2       _   = Refl
encodeTyOntoApp (TPacked4 _)  _   = Refl
encodeTyOntoApp (TVec n a)    acc =
  cong (tyTagCode TyTVec ::) $
    trans (sym (appendAssociative (encodeNat n) (encodeTy a) acc))
          (cong (encodeNat n ++) (encodeTyOntoApp a acc))
encodeTyOntoApp (TFin b)      acc =
  cong (tyTagCode TyTFin ::) (rewrite appendNilRightNeutral (encodeBits64LE b) in Refl)

encodeTyElemsOntoApp []        _   = Refl
encodeTyElemsOntoApp (t :: ts) acc =
  rewrite sym (encodeTyOntoApp t (encodeTyElems ts)) in
  rewrite sym (appendAssociative (encodeTy t) (encodeTyElems ts) acc) in
  rewrite encodeTyElemsOntoApp ts acc in
  encodeTyOntoApp t (encodeTyElemsOnto ts acc)

0 wirePacked4DecodeRoundtrip : (k : Packed4Kind) -> packed4Decode (packed4Code k) = Just k
wirePacked4DecodeRoundtrip P4E2M1 = Refl
wirePacked4DecodeRoundtrip P4S4   = Refl
wirePacked4DecodeRoundtrip P4U4   = Refl

0 wireOwnershipDecodeRoundtrip : (m : OwnershipMode) -> ownershipDecode (ownershipCode m) = Just m
wireOwnershipDecodeRoundtrip Borrow = Refl
wireOwnershipDecodeRoundtrip Owned  = Refl
wireOwnershipDecodeRoundtrip Unique = Refl

mutual
  0 wireTyAccRoundtrip :
    (0 laws : WirePrimLaws) -> (t : Ty) -> (rest : List Bits8) ->
    (acc : SizeAccessible (encodeTyOnto t rest)) ->
    (p : LT (length rest) (length (encodeTyOnto t rest)) **
      decodeTyAcc (encodeTyOnto t rest) acc = Right (t, Element rest p))
  wireTyAccRoundtrip _ TUnit rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TBool rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ (TInt w s) rest (Access _) =
    (LTESucc (lteSuccRight (lteSuccRight reflexive)) **
      rewrite widthCodeRoundtrip w in rewrite signedCodeRoundtrip s in Refl)
  wireTyAccRoundtrip _ TF64 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TChar rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TBig rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TStr rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TBuilder rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip laws (TSum sid) rest (Access _) =
    let (q ** eqN) = wireNatBoundLaw laws sid rest
    in (LTESucc q ** rewrite eqN in Refl)
  wireTyAccRoundtrip laws (TProd xs) rest (Access rec) =
    let (q ** eqN) = wireNatBoundLaw laws (length xs) (encodeTyElemsOnto xs rest)
        (q2 ** eqL) = wireTyListAccRoundtrip laws xs rest (rec (encodeTyElemsOnto xs rest) (LTESucc q))
    in (LTESucc (transitive q2 q) ** rewrite eqN in rewrite eqL in Refl)
  wireTyAccRoundtrip laws (TArray rk a) rest (Access rec) =
    let (q ** eqN) = wireNatBoundLaw laws rk (encodeTyOnto a rest)
        (p2 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTyOnto a rest) (LTESucc q))
    in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)
  wireTyAccRoundtrip laws (TLArray rk a) rest (Access rec) =
    let (q ** eqN) = wireNatBoundLaw laws rk (encodeTyOnto a rest)
        (p2 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTyOnto a rest) (LTESucc q))
    in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)
  wireTyAccRoundtrip _ TBuffer rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip laws (TIORef a) rest (Access rec) =
    let (p1 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
    in (lteSuccRight p1 ** rewrite eqA in Refl)
  wireTyAccRoundtrip laws (TIOArray a) rest (Access rec) =
    let (p1 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
    in (lteSuccRight p1 ** rewrite eqA in Refl)
  wireTyAccRoundtrip laws (TClosure cid) rest (Access _) =
    let (q ** eqN) = wireNatBoundLaw laws cid rest
    in (LTESucc q ** rewrite eqN in Refl)
  wireTyAccRoundtrip laws (TMemo a) rest (Access rec) =
    let (p1 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
    in (lteSuccRight p1 ** rewrite eqA in Refl)
  wireTyAccRoundtrip laws (THolePtr a) rest (Access rec) =
    let (p1 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
    in (lteSuccRight p1 ** rewrite eqA in Refl)
  wireTyAccRoundtrip _ TReuseTok rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TF32 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TF16 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TBF16 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TF8E4M3 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ TF8E5M2 rest (Access _) = (LTESucc reflexive ** Refl)
  wireTyAccRoundtrip _ (TPacked4 k) rest (Access _) =
    (LTESucc (lteSuccRight reflexive) ** rewrite wirePacked4DecodeRoundtrip k in Refl)
  wireTyAccRoundtrip laws (TVec n a) rest (Access rec) =
    let (q ** eqN) = wireNatBoundLaw laws n (encodeTyOnto a rest)
        (p2 ** eqA) = wireTyAccRoundtrip laws a rest (rec (encodeTyOnto a rest) (LTESucc q))
    in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)
  wireTyAccRoundtrip laws (TFin b) rest (Access _) =
    let (q ** eqB) = wireB64BoundLaw laws b rest
    in (LTESucc q ** rewrite eqB in Refl)

  0 wireTyListAccRoundtrip :
    (0 laws : WirePrimLaws) -> (xs : List Ty) -> (rest : List Bits8) ->
    (acc : SizeAccessible (encodeTyElemsOnto xs rest)) ->
    (q : LTE (length rest) (length (encodeTyElemsOnto xs rest)) **
      decodeTyListAcc (length xs) (encodeTyElemsOnto xs rest) acc = Right (xs, Element rest q))
  wireTyListAccRoundtrip _ [] rest _ = (reflexive ** Refl)
  wireTyListAccRoundtrip laws (x :: xs) rest (Access rec) =
    let (p1 ** eqX) = wireTyAccRoundtrip laws x (encodeTyElemsOnto xs rest) (Access rec)
        (q2 ** eqXs) = wireTyListAccRoundtrip laws xs rest (rec (encodeTyElemsOnto xs rest) p1)
    in (transitive q2 (lteSuccLeft p1) ** rewrite eqX in rewrite eqXs in Refl)

||| Universal `Ty` wire round-trip: `decodeTy (encodeTy t ++ rest) = Right (t, rest)`.
public export
0 wireTyRoundtrip : (0 laws : WirePrimLaws) -> (t : Ty) -> (rest : List Bits8) ->
                    decodeTy (encodeTy t ++ rest) = Right (t, rest)
wireTyRoundtrip laws t rest =
  rewrite encodeTyOntoApp t rest in
  let (_ ** eq) = wireTyAccRoundtrip laws t rest (sizeAccessible (encodeTyOnto t rest))
  in rewrite eq in Refl

-- Universal Loc, ConstVal, HoleKind, Instruction, UOpNode, RegionNode, FnGraph proofs

public export
0 wireLocRoundtrip : (0 laws : WirePrimLaws) -> (l : Loc) -> (rest : List Bits8) ->
                     decodeLoc (encodeLoc l ++ rest) = Right (l, rest)
wireLocRoundtrip laws (MkLoc f ln cl) rest =
  rewrite sym (appendAssociative (encodeString f) (encodeNat ln ++ encodeNat cl) rest) in
  rewrite wireStringRoundtrip laws f ((encodeNat ln ++ encodeNat cl) ++ rest) in
  rewrite sym (appendAssociative (encodeNat ln) (encodeNat cl) rest) in
  rewrite laws.natLaw ln (encodeNat cl ++ rest) in
  rewrite laws.natLaw cl rest in Refl

public export
0 wireConstRoundtrip : (0 laws : WirePrimLaws) -> (c : ConstVal) -> (0 ok : CanonConst c) ->
                       (rest : List Bits8) ->
                       decodeConst (encodeConst c ++ rest) = Right (c, rest)
wireConstRoundtrip _ CUnit _ _ = Refl
wireConstRoundtrip _ (CBool False) _ _ = Refl
wireConstRoundtrip _ (CBool True) _ _ = Refl
wireConstRoundtrip laws (CBits w s n) ok rest =
  rewrite ok in
  rewrite widthCodeRoundtrip w in
  rewrite signedCodeRoundtrip s in
  rewrite laws.intLaw n rest in
  rewrite ok in
  rewrite decEqRefl decEq n in Refl
wireConstRoundtrip laws (CF64 b) _ rest = rewrite laws.b64Law b rest in Refl
wireConstRoundtrip laws (CChar c) _ rest = rewrite laws.charLaw c rest in Refl
wireConstRoundtrip laws (CBig n) _ rest = rewrite laws.intLaw n rest in Refl
wireConstRoundtrip laws (CStr s) _ rest = rewrite wireStringRoundtrip laws s rest in Refl
wireConstRoundtrip laws (CAtom s c) _ rest =
  rewrite sym (appendAssociative (encodeNat s) (encodeNat c) rest) in
  rewrite laws.natLaw s (encodeNat c ++ rest) in
  rewrite laws.natLaw c rest in Refl
wireConstRoundtrip laws (CFin b v) _ rest =
  rewrite sym (appendAssociative (encodeBits64LE b) (encodeBits64LE v) rest) in
  rewrite laws.b64Law b (encodeBits64LE v ++ rest) in
  rewrite laws.b64Law v rest in Refl

||| Non-canonical `CBits` wire payloads (`n /= maskBits w n`) are always rejected.
public export
0 wireConstRejectsNonCanon :
  (0 laws : WirePrimLaws) -> (w : Width) -> (s : Signedness) -> (n : Integer) ->
  (0 bad : Not (n = maskBits w n)) -> (rest : List Bits8) ->
  decodeConst (constTagCode CTBits :: widthCode w :: signedCode s :: encodeInteger n ++ rest) =
  Left (ErrNonCanonicalBits w n)
wireConstRejectsNonCanon laws w s n bad rest =
  rewrite widthCodeRoundtrip w in
  rewrite signedCodeRoundtrip s in
  rewrite laws.intLaw n rest in
  rejectNonCanonDec w s n rest bad (decEq n (maskBits w n))

public export
0 wireHoleKindRoundtrip : (0 laws : WirePrimLaws) -> (hk : HoleKind) -> (rest : List Bits8) ->
                          decodeHoleKind (encodeHoleKind hk ++ rest) = Right (hk, rest)
wireHoleKindRoundtrip _ HoleRoot _ = Refl
wireHoleKindRoundtrip laws (HoleField i) rest = rewrite laws.natLaw i rest in Refl
wireHoleKindRoundtrip _ HoleFill _ = Refl
wireHoleKindRoundtrip _ HoleTake _ = Refl

0 openRoundtrip : (m : Bits64) -> (0 nz : (m == 0) = False) -> (rest : List Bits8) ->
                  openFormation m rest = Right (OpenFields m nz, rest)
openRoundtrip m nz rest with (m == 0)
  openRoundtrip m Refl rest | False = Refl

0 wireFormationRoundtrip : (0 laws : WirePrimLaws) -> (fm : Formation) -> (rest : List Bits8) ->
                           decodeFormation (encodeFormation fm ++ rest) = Right (fm, rest)
wireFormationRoundtrip _ FreshCell _ = Refl
wireFormationRoundtrip _ StaticCell _ = Refl
wireFormationRoundtrip laws (OpenFields m nz) rest =
  rewrite laws.b64Law m rest in openRoundtrip m nz rest

0 wireReusePlanRoundtrip : (0 laws : WirePrimLaws) -> (plan : ReusePlan) -> (rest : List Bits8) ->
                           decodeReusePlan (encodeReusePlan plan ++ rest) = Right (plan, rest)
wireReusePlanRoundtrip laws (TryReuse m) rest = rewrite laws.b64Law m rest in Refl
wireReusePlanRoundtrip _ RetagCell _ = Refl
wireReusePlanRoundtrip laws (SameCtor m) rest = rewrite laws.b64Law m rest in Refl
wireReusePlanRoundtrip laws (OpenReuse True k h) rest =
  rewrite sym (appendAssociative (encodeBits64LE k) (encodeBits64LE h) rest) in
  rewrite laws.b64Law k (encodeBits64LE h ++ rest) in
  rewrite laws.b64Law h rest in Refl
wireReusePlanRoundtrip laws (OpenReuse False k h) rest =
  rewrite sym (appendAssociative (encodeBits64LE k) (encodeBits64LE h) rest) in
  rewrite laws.b64Law k (encodeBits64LE h ++ rest) in
  rewrite laws.b64Law h rest in Refl

public export
0 wireFpRoundtrip : (fp : FpContract) -> fpFromCode (fpCode fp) = Just fp
wireFpRoundtrip (MkFpContract False False False False False) = Refl
wireFpRoundtrip (MkFpContract False False False False True) = Refl
wireFpRoundtrip (MkFpContract False False False True False) = Refl
wireFpRoundtrip (MkFpContract False False False True True) = Refl
wireFpRoundtrip (MkFpContract False False True False False) = Refl
wireFpRoundtrip (MkFpContract False False True False True) = Refl
wireFpRoundtrip (MkFpContract False False True True False) = Refl
wireFpRoundtrip (MkFpContract False False True True True) = Refl
wireFpRoundtrip (MkFpContract False True False False False) = Refl
wireFpRoundtrip (MkFpContract False True False False True) = Refl
wireFpRoundtrip (MkFpContract False True False True False) = Refl
wireFpRoundtrip (MkFpContract False True False True True) = Refl
wireFpRoundtrip (MkFpContract False True True False False) = Refl
wireFpRoundtrip (MkFpContract False True True False True) = Refl
wireFpRoundtrip (MkFpContract False True True True False) = Refl
wireFpRoundtrip (MkFpContract False True True True True) = Refl
wireFpRoundtrip (MkFpContract True False False False False) = Refl
wireFpRoundtrip (MkFpContract True False False False True) = Refl
wireFpRoundtrip (MkFpContract True False False True False) = Refl
wireFpRoundtrip (MkFpContract True False False True True) = Refl
wireFpRoundtrip (MkFpContract True False True False False) = Refl
wireFpRoundtrip (MkFpContract True False True False True) = Refl
wireFpRoundtrip (MkFpContract True False True True False) = Refl
wireFpRoundtrip (MkFpContract True False True True True) = Refl
wireFpRoundtrip (MkFpContract True True False False False) = Refl
wireFpRoundtrip (MkFpContract True True False False True) = Refl
wireFpRoundtrip (MkFpContract True True False True False) = Refl
wireFpRoundtrip (MkFpContract True True False True True) = Refl
wireFpRoundtrip (MkFpContract True True True False False) = Refl
wireFpRoundtrip (MkFpContract True True True False True) = Refl
wireFpRoundtrip (MkFpContract True True True True False) = Refl
wireFpRoundtrip (MkFpContract True True True True True) = Refl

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
0 instructionRoundtrip : (0 laws : WirePrimLaws) -> (ins : Instruction) -> (0 ok : CanonInstr ins) ->
                         (rest : List Bits8) ->
                         decodeFields (instructionOp ins) (encodeFields ins ++ rest) = Right (ins, rest)
instructionRoundtrip _ InstWhere _ _ = Refl
instructionRoundtrip _ InstTag _ _ = Refl
instructionRoundtrip _ InstApply _ _ = Refl
instructionRoundtrip _ InstArrayIndex _ _ = Refl
instructionRoundtrip _ InstDup _ _ = Refl
instructionRoundtrip _ InstIsUnique _ _ = Refl
instructionRoundtrip _ (InstReset ReleaseFields) _ _ = Refl
instructionRoundtrip laws (InstReset (TakeFields s c)) _ rest =
  rewrite sym (appendAssociative (encodeNat s) (encodeNat c) rest) in
  rewrite laws.natLaw s (encodeNat c ++ rest) in
  rewrite laws.natLaw c rest in Refl
instructionRoundtrip _ InstReturn _ _ = Refl
instructionRoundtrip laws (InstConst c) ok rest = rewrite wireConstRoundtrip laws c ok rest in Refl
instructionRoundtrip _ (InstAlu a) _ rest = rewrite wireAluRoundtrip a rest in Refl
instructionRoundtrip _ (InstCast c) _ _ = rewrite wireCastRoundtrip c in Refl
instructionRoundtrip laws (InstGuard g c l) _ rest =
  rewrite wireGuardRoundtrip g in
  rewrite wireCrashRoundtrip c in
  rewrite wireLocRoundtrip laws l rest in Refl
instructionRoundtrip laws (InstCrash c l) _ rest =
  rewrite wireCrashRoundtrip c in
  rewrite wireLocRoundtrip laws l rest in Refl
instructionRoundtrip laws (InstCall nm) _ rest = rewrite wireStringRoundtrip laws nm rest in Refl
instructionRoundtrip laws (InstTailCall nm) _ rest = rewrite wireStringRoundtrip laws nm rest in Refl
instructionRoundtrip _ (InstExtCall (BuiltinCall s)) _ _ = rewrite symCodeRoundtrip s in Refl
instructionRoundtrip laws (InstExtCall (RustCall key)) _ rest =
  rewrite wireStringRoundtrip laws key rest in Refl
instructionRoundtrip laws (InstJump r) _ rest = rewrite laws.natLaw r rest in Refl
instructionRoundtrip laws (InstSwitch arms d) _ rest =
  rewrite sym (appendAssociative (encodeNat (length arms) ++ encodeListElems (encodePair encodeInteger encodeNat) arms) (encodeNat d) rest) in
  rewrite sym (appendAssociative (encodeNat (length arms)) (encodeListElems (encodePair encodeInteger encodeNat) arms) (encodeNat d ++ rest)) in
  rewrite laws.natLaw (length arms) (encodeListElems (encodePair encodeInteger encodeNat) arms ++ (encodeNat d ++ rest)) in
  rewrite wireListElemsRoundtrip (encodePair encodeInteger encodeNat) (decodePair decodeInteger decodeNat) (wirePairRoundtrip encodeInteger decodeInteger encodeNat decodeNat laws.intLaw laws.natLaw) arms (encodeNat d ++ rest) in
  rewrite laws.natLaw d rest in Refl
instructionRoundtrip laws (InstCon s c m) _ rest =
  rewrite sym (appendAssociative (encodeNat s) (encodeNat c ++ encodeFormation m) rest) in
  rewrite laws.natLaw s ((encodeNat c ++ encodeFormation m) ++ rest) in
  rewrite sym (appendAssociative (encodeNat c) (encodeFormation m) rest) in
  rewrite laws.natLaw c (encodeFormation m ++ rest) in
  rewrite wireFormationRoundtrip laws m rest in Refl
instructionRoundtrip laws (InstField s c f) _ rest =
  rewrite sym (appendAssociative (encodeNat s) (encodeNat c ++ encodeNat f) rest) in
  rewrite laws.natLaw s ((encodeNat c ++ encodeNat f) ++ rest) in
  rewrite sym (appendAssociative (encodeNat c) (encodeNat f) rest) in
  rewrite laws.natLaw c (encodeNat f ++ rest) in
  rewrite laws.natLaw f rest in Refl
instructionRoundtrip laws (InstLambda c r) _ rest =
  rewrite sym (appendAssociative (encodeNat c) (encodeNat r) rest) in
  rewrite laws.natLaw c (encodeNat r ++ rest) in
  rewrite laws.natLaw r rest in Refl
instructionRoundtrip laws (InstMemoDelay False r) _ rest = rewrite laws.natLaw r rest in Refl
instructionRoundtrip laws (InstMemoDelay True r) _ rest = rewrite laws.natLaw r rest in Refl
instructionRoundtrip laws (InstMemoForce l) _ rest =
  rewrite wireLocRoundtrip laws l rest in Refl
instructionRoundtrip laws (InstArrayBuild rk r) _ rest =
  rewrite sym (appendAssociative (encodeNat rk) (encodeNat r) rest) in
  rewrite laws.natLaw rk (encodeNat r ++ rest) in
  rewrite laws.natLaw r rest in Refl
instructionRoundtrip laws (InstArrayView rk) _ rest = rewrite laws.natLaw rk rest in Refl
instructionRoundtrip laws (InstRange ax r) _ rest =
  rewrite wireAxisRoundtrip ax in rewrite laws.natLaw r rest in Refl
instructionRoundtrip laws (InstReduce step fp r) _ rest =
  rewrite wireAcOpRoundtrip step.operation in rewrite wireFpRoundtrip fp in
  rewrite sym (appendAssociative (encodeTy step.stateTy) (encodeNat r) rest) in
  rewrite wireTyRoundtrip laws step.stateTy (encodeNat r ++ rest) in
  rewrite laws.natLaw r rest in
  rewrite stepRoundtrip step in Refl
instructionRoundtrip _ (InstAlloc ak) _ _ = rewrite wireAllocRoundtrip ak in Refl
instructionRoundtrip _ InstLoad _ _ = Refl
instructionRoundtrip _ InstStore _ _ = Refl
instructionRoundtrip laws (InstArrayUpdate r) _ rest = rewrite laws.natLaw r rest in Refl
instructionRoundtrip _ (InstDrop dk) _ _ = rewrite wireDropRoundtrip dk in Refl
instructionRoundtrip laws (InstReuse s c m) _ rest =
  rewrite sym (appendAssociative (encodeNat s) (encodeNat c ++ encodeReusePlan m) rest) in
  rewrite laws.natLaw s ((encodeNat c ++ encodeReusePlan m) ++ rest) in
  rewrite sym (appendAssociative (encodeNat c) (encodeReusePlan m) rest) in
  rewrite laws.natLaw c (encodeReusePlan m ++ rest) in
  rewrite wireReusePlanRoundtrip laws m rest in Refl
instructionRoundtrip laws (InstHole hk) _ rest = rewrite wireHoleKindRoundtrip laws hk rest in Refl
instructionRoundtrip laws (InstFrameOp fk n) _ rest =
  rewrite wireFrameRoundtrip fk in rewrite laws.natLaw n rest in Refl
instructionRoundtrip _ (InstBarrier sc) _ _ = rewrite wireMemScopeRoundtrip sc in Refl
instructionRoundtrip _ (InstExchange sc ch) _ _ =
  rewrite wireMemScopeRoundtrip sc in rewrite wireCacheHintRoundtrip ch in Refl
instructionRoundtrip _ (InstShuffle sm) _ _ = rewrite wireShuffleRoundtrip sm in Refl

0 resultRoundtrip : (0 laws : WirePrimLaws) -> (nd : UOpNode) -> (rest : List Bits8) ->
                    decodeResult nd.instr (encodeResult nd ++ rest) = Right (nd.ty, rest)
resultRoundtrip laws nd rest with (intrinsicResult nd.instr) proof known
  _ | Nothing = wireTyRoundtrip laws nd.ty rest
  _ | Just t = cong (\x => Right (x, rest)) (trans (sym (cong (pick nd.ty) known)) (fixedTy nd))

public export
0 wireNodeRoundtrip : (0 laws : WirePrimLaws) -> (nd : UOpNode) -> (0 ok : CanonInstr nd.instr) ->
                      (rest : List Bits8) ->
                      decodeNode (encodeNode nd ++ rest) = Right (nd, rest)
wireNodeRoundtrip laws nd ok rest =
  rewrite sym (appendAssociative (encodeNat nd.nodeId) (opCode nd.op :: (encodeNat nd.home ++ encodeList encodeNat nd.src ++ encodeFields nd.instr ++ encodeResult nd)) rest) in
  rewrite laws.natLaw nd.nodeId (opCode nd.op :: ((encodeNat nd.home ++ encodeList encodeNat nd.src ++ encodeFields nd.instr ++ encodeResult nd) ++ rest)) in
  rewrite opCodeRoundtrip nd.op in
  rewrite sym (appendAssociative (encodeNat nd.home) (encodeList encodeNat nd.src ++ encodeFields nd.instr ++ encodeResult nd) rest) in
  rewrite laws.natLaw nd.home ((encodeList encodeNat nd.src ++ encodeFields nd.instr ++ encodeResult nd) ++ rest) in
  rewrite sym (appendAssociative (encodeList encodeNat nd.src) (encodeFields nd.instr ++ encodeResult nd) rest) in
  rewrite wireListRoundtrip laws encodeNat decodeNat laws.natLaw nd.src ((encodeFields nd.instr ++ encodeResult nd) ++ rest) in
  rewrite sym (appendAssociative (encodeFields nd.instr) (encodeResult nd) rest) in
  rewrite instructionRoundtrip laws nd.instr ok (encodeResult nd ++ rest) in
  rewrite resultRoundtrip laws nd rest in
  rewrite allocatedReadback nd in Refl

public export
0 wireReductionRoundtrip : (0 laws : WirePrimLaws) -> (step : ScalarStep) ->
                           (u : UOpId) -> (fp : FpContract) -> (home : RegionId) ->
                           (extent, seed : UOpId) -> (body : RegionId) -> (rest : List Bits8) ->
                           let nd = allocatedNode u step.stateTy home [extent, seed] (InstReduce step fp body)
                           in decodeNode (encodeNode nd ++ rest) = Right (nd, rest)
wireReductionRoundtrip laws step u fp home extent seed body rest =
  wireNodeRoundtrip laws _ () rest

public export
0 wireParameterRoundtrip : (0 laws : WirePrimLaws) -> (p : (Ty, OwnershipMode)) -> (rest : List Bits8) ->
                           decodeParameter (encodeParameter p ++ rest) = Right (p, rest)
wireParameterRoundtrip laws (ty, m) rest =
  rewrite sym (appendAssociative (encodeTy ty) [ownershipCode m] rest) in
  rewrite wireTyRoundtrip laws ty (ownershipCode m :: rest) in
  rewrite wireOwnershipDecodeRoundtrip m in Refl

public export
0 wireClosSigRoundtrip : (0 laws : WirePrimLaws) -> (sig : ClosSig) -> (rest : List Bits8) ->
                         decodeClosSig (encodeClosSig sig ++ rest) = Right (sig, rest)
wireClosSigRoundtrip laws (MkClosSig ps t) rest =
  rewrite sym (appendAssociative (encodeList encodeParameter ps) (encodeTy t) rest) in
  rewrite wireListRoundtrip laws encodeParameter decodeParameter (wireParameterRoundtrip laws) ps (encodeTy t ++ rest) in
  rewrite wireTyRoundtrip laws t rest in Refl

public export
0 wireBlockArgRoundtrip : (0 laws : WirePrimLaws) -> (arg : BlockArg) -> (rest : List Bits8) ->
                          decodeBlockArg (encodeBlockArg arg ++ rest) = Right (arg, rest)
wireBlockArgRoundtrip laws (MkBlockArg i ty m) rest =
  rewrite sym (appendAssociative (encodeNat i) (encodeParameter (ty, m)) rest) in
  rewrite laws.natLaw i ((encodeParameter (ty, m)) ++ rest) in
  rewrite wireParameterRoundtrip laws (ty, m) rest in Refl

public export
0 wireRegionRoundtrip : (0 laws : WirePrimLaws) -> (rn : RegionNode) -> (rest : List Bits8) ->
                        decodeRegion (encodeRegion rn ++ rest) = Right (rn, rest)
wireRegionRoundtrip laws (MkRegionNode rid par knd args decls ss tm) rest =
  rewrite sym (appendAssociative (encodeNat rid) (encodeMaybe encodeNat par ++ [rgnKindCode knd] ++ encodeList encodeBlockArg args ++ encodeList (encodePair encodeNat encodeNat) decls ++ encodeList encodeNat ss ++ encodeNat tm) rest) in
  rewrite laws.natLaw rid ((encodeMaybe encodeNat par ++ [rgnKindCode knd] ++ encodeList encodeBlockArg args ++ encodeList (encodePair encodeNat encodeNat) decls ++ encodeList encodeNat ss ++ encodeNat tm) ++ rest) in
  rewrite sym (appendAssociative (encodeMaybe encodeNat par) ([rgnKindCode knd] ++ encodeList encodeBlockArg args ++ encodeList (encodePair encodeNat encodeNat) decls ++ encodeList encodeNat ss ++ encodeNat tm) rest) in
  rewrite wireMaybeRoundtrip encodeNat decodeNat laws.natLaw par (([rgnKindCode knd] ++ encodeList encodeBlockArg args ++ encodeList (encodePair encodeNat encodeNat) decls ++ encodeList encodeNat ss ++ encodeNat tm) ++ rest) in
  rewrite wireRgnKindRoundtrip knd in
  rewrite sym (appendAssociative (encodeList encodeBlockArg args) (encodeList (encodePair encodeNat encodeNat) decls ++ encodeList encodeNat ss ++ encodeNat tm) rest) in
  rewrite wireListRoundtrip laws encodeBlockArg decodeBlockArg (wireBlockArgRoundtrip laws) args ((encodeList (encodePair encodeNat encodeNat) decls ++ encodeList encodeNat ss ++ encodeNat tm) ++ rest) in
  rewrite sym (appendAssociative (encodeList (encodePair encodeNat encodeNat) decls) (encodeList encodeNat ss ++ encodeNat tm) rest) in
  rewrite wireListRoundtrip laws (encodePair encodeNat encodeNat) (decodePair decodeNat decodeNat)
            (wirePairRoundtrip encodeNat decodeNat encodeNat decodeNat laws.natLaw laws.natLaw) decls ((encodeList encodeNat ss ++ encodeNat tm) ++ rest) in
  rewrite sym (appendAssociative (encodeList encodeNat ss) (encodeNat tm) rest) in
  rewrite wireListRoundtrip laws encodeNat decodeNat laws.natLaw ss (encodeNat tm ++ rest) in
  rewrite laws.natLaw tm rest in Refl

public export
0 wireFnBodyRoundtrip : (0 laws : WirePrimLaws) -> (fg : FnGraph) -> (0 ok : CanonNodes fg.nodes) ->
                        (rest : List Bits8) ->
                        decodeFnBody (encodeFnBody fg ++ rest) = Right (fg, rest)
wireFnBodyRoundtrip laws (MkFnGraph nm rt root nds rgs) ok rest =
  rewrite sym (appendAssociative (encodeString nm) (encodeTy rt ++ encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest) in
  rewrite wireStringRoundtrip laws nm ((encodeTy rt ++ encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) ++ rest) in
  rewrite sym (appendAssociative (encodeTy rt) (encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest) in
  rewrite wireTyRoundtrip laws rt ((encodeNat root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) ++ rest) in
  rewrite sym (appendAssociative (encodeNat root) (encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest) in
  rewrite laws.natLaw root ((encodeList encodeNode nds ++ encodeList encodeRegion rgs) ++ rest) in
  rewrite sym (appendAssociative (encodeList encodeNode nds) (encodeList encodeRegion rgs) rest) in
  rewrite wireListPredRoundtrip laws encodeNode decodeNode (wireNodeRoundtrip laws) nds ok (encodeList encodeRegion rgs ++ rest) in
  rewrite wireListRoundtrip laws encodeRegion decodeRegion (wireRegionRoundtrip laws) rgs rest in Refl

||| The node type supplies each reduction's accumulator when decoding.
public export
0 wireFnRoundtrip : (0 laws : WirePrimLaws) -> (fg : FnGraph) -> (0 ok : CanonNodes fg.nodes) ->
                    decodeFn (encodeFn fg) = Right fg
wireFnRoundtrip laws fg ok =
  rewrite sym (appendNilRightNeutral (encodeFnBody fg)) in
  rewrite wireFnBodyRoundtrip laws fg ok [] in Refl

public export
0 wireModuleRoundtrip : (0 laws : WirePrimLaws) -> (m : UIRModule) -> (0 ok : CanonFns m.fns) ->
                        decodeModule (encodeModule m) = Right m
wireModuleRoundtrip laws (MkUIRModule entry sums closures fns) ok =
  let 0 sumLaw : (s : (Nat, List (List Ty))) -> (r : List Bits8) ->
                 decodeSumDecl (encodeSumDecl s ++ r) = Right (s, r)
      sumLaw = wirePairRoundtrip encodeNat decodeNat
                 (encodeList (encodeList encodeTy)) (decodeList (decodeList decodeTy))
                 laws.natLaw
                 (wireListRoundtrip laws (encodeList encodeTy) (decodeList decodeTy)
                   (wireListRoundtrip laws encodeTy decodeTy (wireTyRoundtrip laws)))
  in rewrite wireStringRoundtrip laws entry (encodeList encodeSumDecl sums ++ encodeList encodeClosSig closures ++ encodeNat (length fns) ++ encodeListElems encodeFnBody fns) in
     rewrite wireListRoundtrip laws encodeSumDecl decodeSumDecl sumLaw sums (encodeList encodeClosSig closures ++ encodeNat (length fns) ++ encodeListElems encodeFnBody fns) in
     rewrite wireListRoundtrip laws encodeClosSig decodeClosSig (wireClosSigRoundtrip laws) closures (encodeNat (length fns) ++ encodeListElems encodeFnBody fns) in
     rewrite laws.natLaw (length fns) (encodeListElems encodeFnBody fns) in
     rewrite sym (appendNilRightNeutral (encodeListElems encodeFnBody fns)) in
     rewrite wireListElemsPredRoundtrip encodeFnBody decodeFnBody (wireFnBodyRoundtrip laws) fns ok [] in Refl

-- Converse canonicality proofs (`decode bs = Right (x, rest) -> encode x ++ rest = bs`)

public export
0 readWirePrefixCanon : (k : ContainerKind) -> (pref, bs, rest : List Bits8) ->
                        readWirePrefix k pref bs = Right rest -> pref ++ rest = bs
readWirePrefixCanon _ [] _ _ Refl = Refl
readWirePrefixCanon _ (_ :: _) [] _ prf = absurd prf
readWirePrefixCanon k (x :: xs) (b :: bs) rest prf with (decEq x b)
  _ | No _   = absurd prf
  _ | Yes eq = rewrite eq in cong (b ::) (readWirePrefixCanon k xs bs rest prf)

public export
0 decodeByteCanon : (bs : List Bits8) -> (b : Bits8) -> (rest : List Bits8) ->
                    decodeByte bs = Right (b, rest) -> encodeByte b ++ rest = bs
decodeByteCanon [] _ _ prf = absurd prf
decodeByteCanon (_ :: _) _ _ Refl = Refl

public export
0 decodeBoolCanon : (bs : List Bits8) -> (x : Bool) -> (rest : List Bits8) ->
                    decodeBool bs = Right (x, rest) -> encodeBool x ++ rest = bs
decodeBoolCanon [] _ _ prf = absurd prf
decodeBoolCanon (b :: bs) x rest prf with (decEq b 0)
  _ | Yes eq = case prf of Refl => rewrite eq in Refl
  _ | No _ with (decEq b 1)
    _ | Yes eq = case prf of Refl => rewrite eq in Refl
    _ | No _   = absurd prf

public export
0 decodeTagCanon :
  (k : TagKind) -> (code : a -> Bits8) -> (fromCode : Bits8 -> Maybe a) ->
  (0 canon : (b : Bits8) -> (x : a) -> fromCode b = Just x -> code x = b) ->
  (bs : List Bits8) -> (x : a) -> (rest : List Bits8) ->
  decodeTag k fromCode bs = Right (x, rest) -> code x :: rest = bs
decodeTagCanon _ _ _ _ [] _ _ prf = absurd prf
decodeTagCanon _ code fromCode canon (b :: bs) x rest prf with (fromCode b) proof hit
  _ | Nothing = absurd prf
  _ | Just y  = case prf of Refl => rewrite canon b y hit in Refl

public export
0 decodeOpCanon : (bs : List Bits8) -> (o : Op) -> (rest : List Bits8) ->
                  decodeTag TagOp UOp.Op.opFromCode bs = Right (o, rest) -> opCode o :: rest = bs
decodeOpCanon = decodeTagCanon TagOp opCode UOp.Op.opFromCode opFromCodeCanon

public export
0 decodePairCanon :
  {0 e : Type} ->
  (encA : a -> List Bits8) -> (decA : List Bits8 -> Either e (a, List Bits8)) ->
  (encB : b -> List Bits8) -> (decB : List Bits8 -> Either e (b, List Bits8)) ->
  (0 canonA : (bs : List Bits8) -> (x : a) -> (r : List Bits8) -> decA bs = Right (x, r) -> encA x ++ r = bs) ->
  (0 canonB : (bs : List Bits8) -> (y : b) -> (r : List Bits8) -> decB bs = Right (y, r) -> encB y ++ r = bs) ->
  (bs : List Bits8) -> (p : (a, b)) -> (rest : List Bits8) ->
  decodePair decA decB bs = Right (p, rest) -> encodePair encA encB p ++ rest = bs
decodePairCanon encA decA encB decB canonA canonB bs p rest prf with (decA bs) proof hA
  _ | Left _ = absurd prf
  _ | Right (x, r1) with (decB r1) proof hB
    _ | Left _ = absurd prf
    _ | Right (y, r2) =
      case prf of
        Refl =>
          rewrite sym (appendAssociative (encA x) (encB y) r2) in
          rewrite canonB r1 y r2 hB in
          canonA bs x r1 hA

public export
0 decodeMaybeCanon :
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either WireError (a, List Bits8)) ->
  (0 canon : (bs : List Bits8) -> (x : a) -> (r : List Bits8) -> dec bs = Right (x, r) -> enc x ++ r = bs) ->
  (bs : List Bits8) -> (m : Maybe a) -> (rest : List Bits8) ->
  decodeMaybe dec bs = Right (m, rest) -> encodeMaybe enc m ++ rest = bs
decodeMaybeCanon _ _ _ [] _ _ prf = absurd prf
decodeMaybeCanon enc dec canon (b :: bs) m rest prf with (decEq b 0)
  _ | Yes eq = case prf of Refl => rewrite eq in Refl
  _ | No _ with (decEq b 1)
    _ | No _ = absurd prf
    _ | Yes eq with (dec bs) proof hX
      _ | Left _ = absurd prf
      _ | Right (x, r1) = case prf of Refl => rewrite eq in cong (1 ::) (canon bs x r1 hX)

public export
0 decodeListElemsCanon :
  {0 e : Type} ->
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either e (a, List Bits8)) ->
  (0 canon : (bs : List Bits8) -> (x : a) -> (r : List Bits8) -> dec bs = Right (x, r) -> enc x ++ r = bs) ->
  (n : _) -> (bs : List Bits8) -> (xs : List a) -> (rest : List Bits8) ->
  decodeListElems dec n bs = Right (xs, rest) -> (length xs = n, encodeListElems enc xs ++ rest = bs)
decodeListElemsCanon _ _ _ Z _ _ _ Refl = (Refl, Refl)
decodeListElemsCanon enc dec canon (S k) bs xs rest prf with (dec bs) proof hX
  _ | Left _ = absurd prf
  _ | Right (x, r1) with (decodeListElems dec k r1) proof hXs
    _ | Left _ = absurd prf
    _ | Right (ys, r2) =
      case prf of
        Refl =>
          let (lenEq, bytesEq) = decodeListElemsCanon enc dec canon k r1 ys rest hXs
          in (cong S lenEq,
              rewrite sym (appendAssociative (enc x) (encodeListElems enc ys) rest) in
              rewrite bytesEq in canon bs x r1 hX)

public export
0 decodeListCanon :
  (0 canon : WirePrimCanon) ->
  (enc : a -> List Bits8) -> (dec : List Bits8 -> Either WireError (a, List Bits8)) ->
  (0 elemCanon : (bs : List Bits8) -> (x : a) -> (r : List Bits8) -> dec bs = Right (x, r) -> enc x ++ r = bs) ->
  (bs : List Bits8) -> (xs : List a) -> (rest : List Bits8) ->
  decodeList dec bs = Right (xs, rest) -> encodeList enc xs ++ rest = bs
decodeListCanon canon enc dec elemCanon bs xs rest prf with (decodeNat bs) proof hN
  _ | Left _ = absurd prf
  _ | Right (n, r1) =
    let (lenEq, elemsEq) = decodeListElemsCanon enc dec elemCanon n r1 xs rest prf
    in rewrite lenEq in
       rewrite sym (appendAssociative (encodeNat n) (encodeListElems enc xs) rest) in
       rewrite elemsEq in
       canon.natCanon bs n r1 hN

public export
0 decodeStringCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (s : String) -> (rest : List Bits8) ->
                      decodeString bs = Right (s, rest) -> encodeString s ++ rest = bs
decodeStringCanon canon bs s rest prf with (decodeList decodeChar bs) proof hL
  _ | Left _ = absurd prf
  _ | Right (cs, r1) =
    case prf of
      Refl =>
        rewrite canon.unpackPack cs in
        decodeListCanon canon encodeChar decodeChar canon.charCanon bs cs r1 hL

0 decodeNatBoundAuxCanon :
  (bs : List Bits8) -> (res : Either WireError (Nat, List Bits8)) ->
  (0 eq : decodeNat bs = res) -> (n : _) -> (r : List Bits8) ->
  (0 q : LTE (length r) (length bs)) ->
  decodeNatBoundAux bs res eq = Right (n, Element r q) ->
  decodeNat bs = Right (n, r)
decodeNatBoundAuxCanon _ (Left _)        _  _ _ _ prf = absurd prf
decodeNatBoundAuxCanon _ (Right (_, _))  eq _ _ _ prf = case prf of Refl => eq

0 decodeNatBoundCanon :
  (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (n : _) -> (r : List Bits8) ->
  (0 q : LTE (length r) (length bs)) ->
  decodeNatBound bs = Right (n, Element r q) ->
  encodeNat n ++ r = bs
decodeNatBoundCanon canon bs n r q prf =
  canon.natCanon bs n r (decodeNatBoundAuxCanon bs (decodeNat bs) Refl n r q prf)

0 decodeB64BoundAuxCanon :
  (bs : List Bits8) -> (res : Either WireError (Bits64, List Bits8)) ->
  (0 eq : decodeBits64LE bs = res) -> (v : Bits64) -> (r : List Bits8) ->
  (0 q : LTE (length r) (length bs)) ->
  decodeBits64LEBoundAux bs res eq = Right (v, Element r q) ->
  decodeBits64LE bs = Right (v, r)
decodeB64BoundAuxCanon _ (Left _)        _  _ _ _ prf = absurd prf
decodeB64BoundAuxCanon _ (Right (_, _))  eq _ _ _ prf = case prf of Refl => eq

0 decodeB64BoundCanon :
  (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (v : Bits64) -> (r : List Bits8) ->
  (0 q : LTE (length r) (length bs)) ->
  decodeBits64LEBound bs = Right (v, Element r q) ->
  encodeBits64LE v ++ r = bs
decodeB64BoundCanon canon bs v r q prf =
  canon.b64Canon bs v r (decodeB64BoundAuxCanon bs (decodeBits64LE bs) Refl v r q prf)

0 stepDecodeTyListCanon :
  (n : _) -> (bs : List Bits8) ->
  (rec : (y : List Bits8) -> LT (length y) (length bs) -> SizeAccessible y) ->
  (ts : List Ty) -> (r : List Bits8) -> (0 q : LTE (length r) (length bs)) ->
  decodeTyListAcc (S n) bs (Access rec) = Right (ts, Element r q) ->
  (0 ihHead : (t : Ty) -> (r1 : List Bits8) -> (0 p1 : LT (length r1) (length bs)) ->
              decodeTyAcc bs (Access rec) = Right (t, Element r1 p1) -> encodeTyOnto t r1 = bs) ->
  (0 ihTail : (r1 : List Bits8) -> (0 p1 : LT (length r1) (length bs)) ->
              (xs : List Ty) -> (r2 : List Bits8) -> (0 q2 : LTE (length r2) (length r1)) ->
              decodeTyListAcc n r1 (rec r1 p1) = Right (xs, Element r2 q2) ->
              (length xs = n, encodeTyElemsOnto xs r2 = r1)) ->
  (length ts = S n, encodeTyElemsOnto ts r = bs)
stepDecodeTyListCanon n bs rec ts r q prf ihHead ihTail with (decodeTyAcc bs (Access rec)) proof hT
  _ | Left _ = absurd prf
  _ | Right (t, Element r1 p1) with (decodeTyListAcc n r1 (rec r1 p1)) proof hTs
    _ | Left _ = absurd prf
    _ | Right (xs, Element r2 q2) = case prf of
      Refl =>
        let (lenEq, tailEq) = ihTail r1 p1 xs r q2 hTs
        in (cong S lenEq, rewrite tailEq in ihHead t r1 p1 Refl)

mutual
  0 decodeTyAccCanon :
    (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (acc : SizeAccessible bs) ->
    (t : Ty) -> (r : List Bits8) -> (0 p : LT (length r) (length bs)) ->
    decodeTyAcc bs acc = Right (t, Element r p) -> encodeTyOnto t r = bs
  decodeTyAccCanon _ [] _ _ _ _ prf = absurd prf
  decodeTyAccCanon canon (tag :: rest) (Access rec) t r p prf with (tyTagFromCode tag) proof hit
    _ | Nothing = absurd prf
    _ | Just TyTUnit     = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTUnit hit in Refl
    _ | Just TyTBool     = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTBool hit in Refl
    _ | Just TyTF64      = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTF64 hit in Refl
    _ | Just TyTChar     = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTChar hit in Refl
    _ | Just TyTBig      = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTBig hit in Refl
    _ | Just TyTStr      = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTStr hit in Refl
    _ | Just TyTBuilder  = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTBuilder hit in Refl
    _ | Just TyTBuffer   = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTBuffer hit in Refl
    _ | Just TyTReuseTok = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTReuseTok hit in Refl
    _ | Just TyTF32      = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTF32 hit in Refl
    _ | Just TyTF16      = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTF16 hit in Refl
    _ | Just TyTBF16     = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTBF16 hit in Refl
    _ | Just TyTF8E4M3   = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTF8E4M3 hit in Refl
    _ | Just TyTF8E5M2   = case prf of Refl => rewrite tyTagFromCodeCanon tag TyTF8E5M2 hit in Refl
    _ | Just TyTInt with (rest)
      _ | [] = absurd prf
      _ | b1 :: r1 with (widthFromCode b1) proof hw
        _ | Nothing = absurd prf
        _ | Just w with (r1)
          _ | [] = absurd prf
          _ | b2 :: r2 with (signedFromCode b2) proof hs
            _ | Nothing = absurd prf
            _ | Just s = case prf of
              Refl =>
                rewrite tyTagFromCodeCanon tag TyTInt hit in
                rewrite widthFromCodeCanon b1 w hw in
                rewrite signedFromCodeCanon b2 s hs in Refl
    _ | Just TyTSum with (decodeNatBound rest) proof hN
      _ | Left _ = absurd prf
      _ | Right (sid, Element r1 q) = case prf of
        Refl =>
          rewrite tyTagFromCodeCanon tag TyTSum hit in
          cong (tag ::) (decodeNatBoundCanon canon rest sid r1 q hN)
    _ | Just TyTProd with (decodeNatBound rest) proof hN
      _ | Left _ = absurd prf
      _ | Right (n, Element r1 q) with (decodeTyListAcc n r1 (rec r1 (LTESucc q))) proof hL
        _ | Left _ = absurd prf
        _ | Right (ts, Element r2 q2) = case prf of
          Refl =>
            let (lenEq, bytesEq) = decodeTyListAccCanon canon n r1 (rec r1 (LTESucc q)) ts r2 q2 hL
            in rewrite tyTagFromCodeCanon tag TyTProd hit in
               rewrite lenEq in
               rewrite bytesEq in
               cong (tag ::) (decodeNatBoundCanon canon rest n r1 q hN)
    _ | Just TyTArray with (decodeNatBound rest) proof hN
      _ | Left _ = absurd prf
      _ | Right (rk, Element r1 q) with (decodeTyAcc r1 (rec r1 (LTESucc q))) proof hA
        _ | Left _ = absurd prf
        _ | Right (el, Element r2 p2) = case prf of
          Refl =>
            rewrite tyTagFromCodeCanon tag TyTArray hit in
            rewrite decodeTyAccCanon canon r1 (rec r1 (LTESucc q)) el r2 p2 hA in
            cong (tag ::) (decodeNatBoundCanon canon rest rk r1 q hN)
    _ | Just TyTLArray with (decodeNatBound rest) proof hN
      _ | Left _ = absurd prf
      _ | Right (rk, Element r1 q) with (decodeTyAcc r1 (rec r1 (LTESucc q))) proof hA
        _ | Left _ = absurd prf
        _ | Right (el, Element r2 p2) = case prf of
          Refl =>
            rewrite tyTagFromCodeCanon tag TyTLArray hit in
            rewrite decodeTyAccCanon canon r1 (rec r1 (LTESucc q)) el r2 p2 hA in
            cong (tag ::) (decodeNatBoundCanon canon rest rk r1 q hN)
    _ | Just TyTIORef with (decodeTyAcc rest (rec rest (LTESucc reflexive))) proof hA
      _ | Left _ = absurd prf
      _ | Right (el, Element r1 p1) = case prf of
        Refl =>
          rewrite tyTagFromCodeCanon tag TyTIORef hit in
          cong (tag ::) (decodeTyAccCanon canon rest (rec rest (LTESucc reflexive)) el r1 p1 hA)
    _ | Just TyTIOArray with (decodeTyAcc rest (rec rest (LTESucc reflexive))) proof hA
      _ | Left _ = absurd prf
      _ | Right (el, Element r1 p1) = case prf of
        Refl =>
          rewrite tyTagFromCodeCanon tag TyTIOArray hit in
          cong (tag ::) (decodeTyAccCanon canon rest (rec rest (LTESucc reflexive)) el r1 p1 hA)
    _ | Just TyTClosure with (decodeNatBound rest) proof hN
      _ | Left _ = absurd prf
      _ | Right (cid, Element r1 q) = case prf of
        Refl =>
          rewrite tyTagFromCodeCanon tag TyTClosure hit in
          cong (tag ::) (decodeNatBoundCanon canon rest cid r1 q hN)
    _ | Just TyTMemo with (decodeTyAcc rest (rec rest (LTESucc reflexive))) proof hA
      _ | Left _ = absurd prf
      _ | Right (el, Element r1 p1) = case prf of
        Refl =>
          rewrite tyTagFromCodeCanon tag TyTMemo hit in
          cong (tag ::) (decodeTyAccCanon canon rest (rec rest (LTESucc reflexive)) el r1 p1 hA)
    _ | Just TyTHolePtr with (decodeTyAcc rest (rec rest (LTESucc reflexive))) proof hA
      _ | Left _ = absurd prf
      _ | Right (el, Element r1 p1) = case prf of
        Refl =>
          rewrite tyTagFromCodeCanon tag TyTHolePtr hit in
          cong (tag ::) (decodeTyAccCanon canon rest (rec rest (LTESucc reflexive)) el r1 p1 hA)
    _ | Just TyTPacked4 with (rest)
      _ | [] = absurd prf
      _ | b1 :: r1 with (packed4Decode b1) proof hk
        _ | Nothing = absurd prf
        _ | Just k = case prf of
          Refl =>
            rewrite tyTagFromCodeCanon tag TyTPacked4 hit in
            rewrite packed4DecodeCanon b1 k hk in Refl
    _ | Just TyTVec with (decodeNatBound rest) proof hN
      _ | Left _ = absurd prf
      _ | Right (n, Element r1 q) with (decodeTyAcc r1 (rec r1 (LTESucc q))) proof hA
        _ | Left _ = absurd prf
        _ | Right (el, Element r2 p2) = case prf of
          Refl =>
            rewrite tyTagFromCodeCanon tag TyTVec hit in
            rewrite decodeTyAccCanon canon r1 (rec r1 (LTESucc q)) el r2 p2 hA in
            cong (tag ::) (decodeNatBoundCanon canon rest n r1 q hN)
    _ | Just TyTFin with (decodeBits64LEBound rest) proof hB
      _ | Left _ = absurd prf
      _ | Right (b, Element r1 q) = case prf of
        Refl =>
          rewrite tyTagFromCodeCanon tag TyTFin hit in
          cong (tag ::) (decodeB64BoundCanon canon rest b r1 q hB)

  0 decodeTyListAccCanon :
    (0 canon : WirePrimCanon) -> (n : _) -> (bs : List Bits8) -> (acc : SizeAccessible bs) ->
    (ts : List Ty) -> (r : List Bits8) -> (0 q : LTE (length r) (length bs)) ->
    decodeTyListAcc n bs acc = Right (ts, Element r q) ->
    (length ts = n, encodeTyElemsOnto ts r = bs)
  decodeTyListAccCanon _ Z _ _ _ _ _ Refl = (Refl, Refl)
  decodeTyListAccCanon canon (S n) bs acc@(Access rec) ts r q prf =
    stepDecodeTyListCanon n bs rec ts r q prf
      (\t, r1, p1, hT => decodeTyAccCanon canon bs acc t r1 p1 hT)
      (\r1, p1, xs, r2, q2, hTs => decodeTyListAccCanon canon n r1 (rec r1 p1) xs r2 q2 hTs)

public export
0 decodeTyCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (t : Ty) -> (rest : List Bits8) ->
                  decodeTy bs = Right (t, rest) -> encodeTy t ++ rest = bs
decodeTyCanon canon bs t rest prf with (decodeTyAcc bs (sizeAccessible bs)) proof hA
  _ | Left _ = absurd prf
  _ | Right (t', Element r p) = case prf of
    Refl =>
      rewrite encodeTyOntoApp t' r in
      decodeTyAccCanon canon bs (sizeAccessible bs) t' r p hA

public export
0 decodeLocCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (l : Loc) -> (rest : List Bits8) ->
                   decodeLoc bs = Right (l, rest) -> encodeLoc l ++ rest = bs
decodeLocCanon canon bs l rest prf with (decodeString bs) proof hF
  _ | Left _ = absurd prf
  _ | Right (f, r1) with (decodeNat r1) proof hLn
    _ | Left _ = absurd prf
    _ | Right (ln, r2) with (decodeNat r2) proof hCl
      _ | Left _ = absurd prf
      _ | Right (cl, r3) = case prf of
        Refl =>
          rewrite sym (appendAssociative (encodeString f) (encodeNat ln ++ encodeNat cl) r3) in
          rewrite sym (appendAssociative (encodeNat ln) (encodeNat cl) r3) in
          rewrite canon.natCanon r2 cl r3 hCl in
          rewrite canon.natCanon r1 ln r2 hLn in
          decodeStringCanon canon bs f r1 hF

public export
0 decodeConstCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (c : ConstVal) -> (rest : List Bits8) ->
                     decodeConst bs = Right (c, rest) -> (CanonConst c, encodeConst c ++ rest = bs)
decodeConstCanon canon bs c rest prf with (decodeTag TagConst constTagFromCode bs) proof hTag
  _ | Left _ = absurd prf
  _ | Right (CTUnit, r0) = case prf of
    Refl => ((), decodeTagCanon TagConst constTagCode constTagFromCode constTagFromCodeCanon bs CTUnit r0 hTag)
  _ | Right (CTBool, r0) with (decodeBool r0) proof hB
    _ | Left _ = absurd prf
    _ | Right (b, r1) = case prf of
      Refl => ((), rewrite decodeBoolCanon r0 b r1 hB in
                   decodeTagCanon TagConst constTagCode constTagFromCode constTagFromCodeCanon bs CTBool r0 hTag)
  _ | Right (CTBits, r0) with (decodeTag TagWidth widthFromCode r0) proof hW
    _ | Left _ = absurd prf
    _ | Right (w, r1) with (decodeTag TagSigned signedFromCode r1) proof hS
      _ | Left _ = absurd prf
      _ | Right (s, r2) with (decodeInteger r2) proof hI
        _ | Left _ = absurd prf
        _ | Right (n, r3) with (decEq n (maskBits w n))
          _ | No _ = absurd prf
          _ | Yes eq = case prf of
            Refl =>
              (sym eq,
               rewrite sym eq in
               rewrite canon.intCanon r2 n r3 hI in
               rewrite decodeTagCanon TagSigned signedCode signedFromCode signedFromCodeCanon r1 s r2 hS in
               rewrite decodeTagCanon TagWidth widthCode widthFromCode widthFromCodeCanon r0 w r1 hW in
               decodeTagCanon TagConst constTagCode constTagFromCode constTagFromCodeCanon bs CTBits r0 hTag)
  _ | Right (CTF64, r0) with (decodeBits64LE r0) proof hF
    _ | Left _ = absurd prf
    _ | Right (bits, r1) = case prf of
      Refl => ((), rewrite canon.b64Canon r0 bits r1 hF in
                   decodeTagCanon TagConst constTagCode constTagFromCode constTagFromCodeCanon bs CTF64 r0 hTag)
  _ | Right (CTChar, r0) with (decodeChar r0) proof hC
    _ | Left _ = absurd prf
    _ | Right (ch, r1) = case prf of
      Refl => ((), rewrite canon.charCanon r0 ch r1 hC in
                   decodeTagCanon TagConst constTagCode constTagFromCode constTagFromCodeCanon bs CTChar r0 hTag)
  _ | Right (CTBig, r0) with (decodeInteger r0) proof hI
    _ | Left _ = absurd prf
    _ | Right (n, r1) = case prf of
      Refl => ((), rewrite canon.intCanon r0 n r1 hI in
                   decodeTagCanon TagConst constTagCode constTagFromCode constTagFromCodeCanon bs CTBig r0 hTag)
  _ | Right (CTStr, r0) with (decodeString r0) proof hS
    _ | Left _ = absurd prf
    _ | Right (s, r1) = case prf of
      Refl => ((), rewrite decodeStringCanon canon r0 s r1 hS in
                   decodeTagCanon TagConst constTagCode constTagFromCode constTagFromCodeCanon bs CTStr r0 hTag)
  _ | Right (CTAtom, r0) with (decodeNat r0) proof hS
    _ | Left _ = absurd prf
    _ | Right (s, r1) with (decodeNat r1) proof hC
      _ | Left _ = absurd prf
      _ | Right (ct, r2) = case prf of
        Refl =>
          ((),
           rewrite sym (appendAssociative (encodeNat s) (encodeNat ct) r2) in
           rewrite canon.natCanon r1 ct r2 hC in
           rewrite canon.natCanon r0 s r1 hS in
           decodeTagCanon TagConst constTagCode constTagFromCode constTagFromCodeCanon bs CTAtom r0 hTag)
  _ | Right (CTFin, r0) with (decodeBits64LE r0) proof hB
    _ | Left _ = absurd prf
    _ | Right (b, r1) with (decodeBits64LE r1) proof hV
      _ | Left _ = absurd prf
      _ | Right (v, r2) = case prf of
        Refl =>
          ((),
           rewrite sym (appendAssociative (encodeBits64LE b) (encodeBits64LE v) r2) in
           rewrite canon.b64Canon r1 v r2 hV in
           rewrite canon.b64Canon r0 b r1 hB in
           decodeTagCanon TagConst constTagCode constTagFromCode constTagFromCodeCanon bs CTFin r0 hTag)

public export
0 decodeHoleKindCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (hk : HoleKind) -> (rest : List Bits8) ->
                        decodeHoleKind bs = Right (hk, rest) -> encodeHoleKind hk ++ rest = bs
decodeHoleKindCanon _ [] _ _ prf = absurd prf
decodeHoleKindCanon canon (b :: bs) hk rest prf with (decEq b 0)
  _ | Yes eq = case prf of Refl => rewrite eq in Refl
  _ | No _ with (decEq b 1)
    _ | Yes eq with (decodeNat bs) proof hI
      _ | Left _ = absurd prf
      _ | Right (i, r1) = case prf of Refl => rewrite eq in cong (1 ::) (canon.natCanon bs i r1 hI)
    _ | No _ with (decEq b 2)
      _ | Yes eq = case prf of Refl => rewrite eq in Refl
      _ | No _ with (decEq b 3)
        _ | Yes eq = case prf of Refl => rewrite eq in Refl
        _ | No _   = absurd prf

0 openFormationCanon : (m : Bits64) -> (r : List Bits8) -> (fm : Formation) -> (rest : List Bits8) ->
                       openFormation m r = Right (fm, rest) -> (r = rest, encodeFormation fm = 2 :: encodeBits64LE m)
openFormationCanon m r fm rest prf with (m == 0)
  _ | True  = absurd prf
  _ | False = case prf of Refl => (Refl, Refl)

public export
0 decodeFormationCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (fm : Formation) -> (rest : List Bits8) ->
                         decodeFormation bs = Right (fm, rest) -> encodeFormation fm ++ rest = bs
decodeFormationCanon _ [] _ _ prf = absurd prf
decodeFormationCanon canon (b :: bs) fm rest prf with (decEq b 0)
  _ | Yes eq = case prf of Refl => rewrite eq in Refl
  _ | No _ with (decEq b 1)
    _ | Yes eq = case prf of Refl => rewrite eq in Refl
    _ | No _ with (decEq b 2)
      _ | No _ = absurd prf
      _ | Yes eq with (decodeBits64LE bs) proof hM
        _ | Left _ = absurd prf
        _ | Right (m, r1) =
          let (rEq, fEq) = openFormationCanon m r1 fm rest prf
          in rewrite fEq in rewrite eq in rewrite sym rEq in cong (2 ::) (canon.b64Canon bs m r1 hM)

public export
0 decodeReusePlanCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) -> (pl : ReusePlan) -> (rest : List Bits8) ->
                         decodeReusePlan bs = Right (pl, rest) -> encodeReusePlan pl ++ rest = bs
decodeReusePlanCanon _ [] _ _ prf = absurd prf
decodeReusePlanCanon canon (b :: bs) pl rest prf with (decEq b 0)
  _ | Yes eq with (decodeBits64LE bs) proof hM
    _ | Left _ = absurd prf
    _ | Right (m, r1) = case prf of Refl => rewrite eq in cong (0 ::) (canon.b64Canon bs m r1 hM)
  _ | No _ with (decEq b 1)
    _ | Yes eq = case prf of Refl => rewrite eq in Refl
    _ | No _ with (decEq b 2)
      _ | Yes eq with (decodeBits64LE bs) proof hM
        _ | Left _ = absurd prf
        _ | Right (m, r1) = case prf of Refl => rewrite eq in cong (2 ::) (canon.b64Canon bs m r1 hM)
      _ | No _ with (decEq b 3)
        _ | Yes eq with (decodeBits64LE bs) proof hK
          _ | Left _ = absurd prf
          _ | Right (k, r1) with (decodeBits64LE r1) proof hH
            _ | Left _ = absurd prf
            _ | Right (h, r2) = case prf of
              Refl => rewrite eq in
                rewrite sym (appendAssociative (encodeBits64LE k) (encodeBits64LE h) r2) in
                rewrite canon.b64Canon r1 h r2 hH in
                cong (3 ::) (canon.b64Canon bs k r1 hK)
        _ | No _ with (decEq b 4)
          _ | No _ = absurd prf
          _ | Yes eq with (decodeBits64LE bs) proof hK
            _ | Left _ = absurd prf
            _ | Right (k, r1) with (decodeBits64LE r1) proof hH
              _ | Left _ = absurd prf
              _ | Right (h, r2) = case prf of
                Refl => rewrite eq in
                  rewrite sym (appendAssociative (encodeBits64LE k) (encodeBits64LE h) r2) in
                  rewrite canon.b64Canon r1 h r2 hH in
                  cong (4 ::) (canon.b64Canon bs k r1 hK)

0 scalarStepFields : (ac : AcOp) -> (t : Ty) -> (step : ScalarStep) ->
                     scalarStep ac t = Just step -> (step.operation = ac, step.stateTy = t)
scalarStepFields ac t step prf with (decideReduceTyping ac t)
  _ | Nothing = absurd prf
  _ | Just ok = case prf of Refl => (Refl, Refl)

||| Full instruction-field converse canonicality across all 38 opcodes, connecting
||| every sub-enum `*FromCodeCanon` theorem, `symFromCodeCanon`, and `decodeAluOpCanon`.
public export
0 decodeFieldsCanon :
  (0 canon : WirePrimCanon) -> (op : Op) -> (bs : List Bits8) ->
  (ins : Instruction) -> (rest : List Bits8) ->
  decodeFields op bs = Right (ins, rest) ->
  (instructionOp ins = op, CanonInstr ins, encodeFields ins ++ rest = bs)
decodeFieldsCanon _ OpWhere      _ _ _ Refl = (Refl, (), Refl)
decodeFieldsCanon _ OpTag        _ _ _ Refl = (Refl, (), Refl)
decodeFieldsCanon _ OpApply      _ _ _ Refl = (Refl, (), Refl)
decodeFieldsCanon _ OpArrayIndex _ _ _ Refl = (Refl, (), Refl)
decodeFieldsCanon _ OpDup        _ _ _ Refl = (Refl, (), Refl)
decodeFieldsCanon _ OpIsUnique   _ _ _ Refl = (Refl, (), Refl)
decodeFieldsCanon _ OpReturn     _ _ _ Refl = (Refl, (), Refl)
decodeFieldsCanon _ OpLoad       _ _ _ Refl = (Refl, (), Refl)
decodeFieldsCanon _ OpStore      _ _ _ Refl = (Refl, (), Refl)
decodeFieldsCanon canon OpReset bs ins rest prf with (decodeByte bs) proof hB
  _ | Left _ = absurd prf
  _ | Right (tag, r0) with (decEq tag 0)
    _ | Yes eq = case prf of
      Refl => (Refl, (), decodeByteCanon bs 0 r0 (rewrite sym eq in hB))
    _ | No _ with (decEq tag 1)
      _ | No _ = absurd prf
      _ | Yes eq with (decodeNat r0) proof hS
        _ | Left _ = absurd prf
        _ | Right (s, r1) with (decodeNat r1) proof hC
          _ | Left _ = absurd prf
          _ | Right (c, r2) = case prf of
            Refl =>
              (Refl, (),
               rewrite sym (appendAssociative (encodeNat s) (encodeNat c) r2) in
               rewrite canon.natCanon r1 c r2 hC in
               rewrite canon.natCanon r0 s r1 hS in
               decodeByteCanon bs 1 r0 (rewrite sym eq in hB))
decodeFieldsCanon canon OpConst bs ins rest prf with (decodeConst bs) proof hC
  _ | Left _ = absurd prf
  _ | Right (c, r1) = case prf of
    Refl =>
      let (okC, eqC) = decodeConstCanon canon bs c r1 hC
      in (Refl, okC, eqC)
decodeFieldsCanon _ OpAlu bs ins rest prf with (decodeAluOp bs) proof hA
  _ | Left _ = absurd prf
  _ | Right (a, r1) = case prf of Refl => (Refl, (), decodeAluOpCanon bs a r1 hA)
decodeFieldsCanon _ OpCast bs ins rest prf with (decodeTag TagCast castOpFromCode bs) proof hC
  _ | Left _ = absurd prf
  _ | Right (c, r1) = case prf of
    Refl => (Refl, (), decodeTagCanon TagCast castOpCode castOpFromCode castOpFromCodeCanon bs c r1 hC)
decodeFieldsCanon canon OpGuard bs ins rest prf with (decodeTag TagGuard guardKindFromCode bs) proof hG
  _ | Left _ = absurd prf
  _ | Right (g, r1) with (decodeTag TagCrash crashCauseFromCode r1) proof hC
    _ | Left _ = absurd prf
    _ | Right (c, r2) with (decodeLoc r2) proof hL
      _ | Left _ = absurd prf
      _ | Right (l, r3) = case prf of
        Refl =>
          (Refl, (),
           rewrite decodeLocCanon canon r2 l r3 hL in
           rewrite decodeTagCanon TagCrash crashCauseCode crashCauseFromCode crashCauseFromCodeCanon r1 c r2 hC in
           decodeTagCanon TagGuard guardKindCode guardKindFromCode guardKindFromCodeCanon bs g r1 hG)
decodeFieldsCanon canon OpCrash bs ins rest prf with (decodeTag TagCrash crashCauseFromCode bs) proof hC
  _ | Left _ = absurd prf
  _ | Right (c, r1) with (decodeLoc r1) proof hL
    _ | Left _ = absurd prf
    _ | Right (l, r2) = case prf of
      Refl =>
        (Refl, (),
         rewrite decodeLocCanon canon r1 l r2 hL in
         decodeTagCanon TagCrash crashCauseCode crashCauseFromCode crashCauseFromCodeCanon bs c r1 hC)
decodeFieldsCanon canon OpCall bs ins rest prf with (decodeString bs) proof hS
  _ | Left _ = absurd prf
  _ | Right (nm, r1) = case prf of Refl => (Refl, (), decodeStringCanon canon bs nm r1 hS)
decodeFieldsCanon canon OpTailCall bs ins rest prf with (decodeString bs) proof hS
  _ | Left _ = absurd prf
  _ | Right (nm, r1) = case prf of Refl => (Refl, (), decodeStringCanon canon bs nm r1 hS)
decodeFieldsCanon canon OpExtCall bs ins rest prf with (decodeByte bs) proof hB
  _ | Left _ = absurd prf
  _ | Right (tag, r1) with (decEq tag 0)
    _ | Yes eq with (decodeString r1) proof hK
      _ | Left _ = absurd prf
      _ | Right (key, r2) = case prf of
        Refl =>
          (Refl, (),
           rewrite decodeStringCanon canon r1 key r2 hK in
           decodeByteCanon bs 0 r1 (rewrite sym eq in hB))
    _ | No _ with (decEq tag 1)
      _ | No _ = absurd prf
      _ | Yes eq with (decodeTag TagBuiltinSym symFromCode r1) proof hS
        _ | Left _ = absurd prf
        _ | Right (s, r2) = case prf of
          Refl =>
            (Refl, (),
             rewrite decodeTagCanon TagBuiltinSym symCode symFromCode symFromCodeCanon r1 s r2 hS in
             decodeByteCanon bs 1 r1 (rewrite sym eq in hB))
decodeFieldsCanon canon OpJump bs ins rest prf with (decodeNat bs) proof hR
  _ | Left _ = absurd prf
  _ | Right (r, r1) = case prf of Refl => (Refl, (), canon.natCanon bs r r1 hR)
decodeFieldsCanon canon OpSwitch bs ins rest prf with (decodeList (decodePair decodeInteger decodeNat) bs) proof hA
  _ | Left _ = absurd prf
  _ | Right (arms, r1) with (decodeNat r1) proof hD
    _ | Left _ = absurd prf
    _ | Right (d, r2) = case prf of
      Refl =>
        (Refl, (),
         rewrite sym (appendAssociative (encodeList (encodePair encodeInteger encodeNat) arms) (encodeNat d) r2) in
         rewrite canon.natCanon r1 d r2 hD in
         decodeListCanon canon (encodePair encodeInteger encodeNat) (decodePair decodeInteger decodeNat)
           (decodePairCanon encodeInteger decodeInteger encodeNat decodeNat canon.intCanon canon.natCanon)
           bs arms r1 hA)
decodeFieldsCanon canon OpCon bs ins rest prf with (decodeNat bs) proof hS
  _ | Left _ = absurd prf
  _ | Right (s, r1) with (decodeNat r1) proof hC
    _ | Left _ = absurd prf
    _ | Right (c, r2) with (decodeFormation r2) proof hM
      _ | Left _ = absurd prf
      _ | Right (m, r3) = case prf of
        Refl =>
          (Refl, (),
           rewrite sym (appendAssociative (encodeNat s) (encodeNat c ++ encodeFormation m) r3) in
           rewrite sym (appendAssociative (encodeNat c) (encodeFormation m) r3) in
           rewrite decodeFormationCanon canon r2 m r3 hM in
           rewrite canon.natCanon r1 c r2 hC in
           canon.natCanon bs s r1 hS)
decodeFieldsCanon canon OpField bs ins rest prf with (decodeNat bs) proof hS
  _ | Left _ = absurd prf
  _ | Right (s, r1) with (decodeNat r1) proof hC
    _ | Left _ = absurd prf
    _ | Right (c, r2) with (decodeNat r2) proof hF
      _ | Left _ = absurd prf
      _ | Right (f, r3) = case prf of
        Refl =>
          (Refl, (),
           rewrite sym (appendAssociative (encodeNat s) (encodeNat c ++ encodeNat f) r3) in
           rewrite sym (appendAssociative (encodeNat c) (encodeNat f) r3) in
           rewrite canon.natCanon r2 f r3 hF in
           rewrite canon.natCanon r1 c r2 hC in
           canon.natCanon bs s r1 hS)
decodeFieldsCanon canon OpLambda bs ins rest prf with (decodeNat bs) proof hC
  _ | Left _ = absurd prf
  _ | Right (c, r1) with (decodeNat r1) proof hR
    _ | Left _ = absurd prf
    _ | Right (r, r2) = case prf of
      Refl =>
        (Refl, (),
         rewrite sym (appendAssociative (encodeNat c) (encodeNat r) r2) in
         rewrite canon.natCanon r1 r r2 hR in
         canon.natCanon bs c r1 hC)
decodeFieldsCanon canon OpMemoDelay bs ins rest prf with (decodeBool bs) proof hB
  _ | Left _ = absurd prf
  _ | Right (b, r1) with (decodeNat r1) proof hR
    _ | Left _ = absurd prf
    _ | Right (r, r2) = case prf of
      Refl =>
        (Refl, (),
         rewrite sym (appendAssociative (encodeBool b) (encodeNat r) r2) in
         rewrite canon.natCanon r1 r r2 hR in
         decodeBoolCanon bs b r1 hB)
decodeFieldsCanon canon OpMemoForce bs ins rest prf with (decodeLoc bs) proof hL
  _ | Left _ = absurd prf
  _ | Right (l, r1) = case prf of Refl => (Refl, (), decodeLocCanon canon bs l r1 hL)
decodeFieldsCanon canon OpArrayBuild bs ins rest prf with (decodeNat bs) proof hK
  _ | Left _ = absurd prf
  _ | Right (rk, r1) with (decodeNat r1) proof hR
    _ | Left _ = absurd prf
    _ | Right (r, r2) = case prf of
      Refl =>
        (Refl, (),
         rewrite sym (appendAssociative (encodeNat rk) (encodeNat r) r2) in
         rewrite canon.natCanon r1 r r2 hR in
         canon.natCanon bs rk r1 hK)
decodeFieldsCanon canon OpArrayView bs ins rest prf with (decodeNat bs) proof hK
  _ | Left _ = absurd prf
  _ | Right (rk, r1) = case prf of Refl => (Refl, (), canon.natCanon bs rk r1 hK)
decodeFieldsCanon canon OpRange bs ins rest prf with (decodeTag TagAxis axisKindFromCode bs) proof hA
  _ | Left _ = absurd prf
  _ | Right (ax, r1) with (decodeNat r1) proof hR
    _ | Left _ = absurd prf
    _ | Right (r, r2) = case prf of
      Refl =>
        (Refl, (),
         rewrite canon.natCanon r1 r r2 hR in
         decodeTagCanon TagAxis axisKindCode axisKindFromCode axisKindFromCodeCanon bs ax r1 hA)
decodeFieldsCanon canon OpReduce bs ins rest prf with (decodeTag TagAcOp acOpFromCode bs) proof hAc
  _ | Left _ = absurd prf
  _ | Right (ac, r1) with (decodeTag TagFpContract fpFromCode r1) proof hFp
    _ | Left _ = absurd prf
    _ | Right (fp, more) with (decodeTy more) proof hTy
      _ | Left _ = absurd prf
      _ | Right (t, tail) with (decodeNat tail) proof hR
        _ | Left _ = absurd prf
        _ | Right (r, r2) with (scalarStep ac t) proof hSt
          _ | Nothing = absurd prf
          _ | Just step = case prf of
            Refl =>
              let (opEq, tyEq) = scalarStepFields ac t step hSt
              in (Refl, (),
                  rewrite opEq in
                  rewrite tyEq in
                  rewrite sym (appendAssociative (encodeTyOnto t []) (encodeNat r) rest) in
                  rewrite canon.natCanon tail r rest hR in
                  rewrite decodeTyCanon canon more t tail hTy in
                  rewrite decodeTagCanon TagFpContract fpCode fpFromCode fpFromCodeCanon r1 fp more hFp in
                  decodeTagCanon TagAcOp acOpCode acOpFromCode acOpFromCodeCanon bs ac r1 hAc)
decodeFieldsCanon _ OpAlloc bs ins rest prf with (decodeTag TagAlloc allocKindFromCode bs) proof hA
  _ | Left _ = absurd prf
  _ | Right (ak, r1) = case prf of
    Refl => (Refl, (), decodeTagCanon TagAlloc allocKindCode allocKindFromCode allocKindFromCodeCanon bs ak r1 hA)
decodeFieldsCanon canon OpArrayUpdate bs ins rest prf with (decodeNat bs) proof hR
  _ | Left _ = absurd prf
  _ | Right (r, r1) = case prf of Refl => (Refl, (), canon.natCanon bs r r1 hR)
decodeFieldsCanon _ OpDrop bs ins rest prf with (decodeTag TagDrop dropKindFromCode bs) proof hD
  _ | Left _ = absurd prf
  _ | Right (dk, r1) = case prf of
    Refl => (Refl, (), decodeTagCanon TagDrop dropKindCode dropKindFromCode dropKindFromCodeCanon bs dk r1 hD)
decodeFieldsCanon canon OpReuse bs ins rest prf with (decodeNat bs) proof hS
  _ | Left _ = absurd prf
  _ | Right (s, r1) with (decodeNat r1) proof hC
    _ | Left _ = absurd prf
    _ | Right (c, r2) with (decodeReusePlan r2) proof hM
      _ | Left _ = absurd prf
      _ | Right (m, r3) = case prf of
        Refl =>
          (Refl, (),
           rewrite sym (appendAssociative (encodeNat s) (encodeNat c ++ encodeReusePlan m) r3) in
           rewrite sym (appendAssociative (encodeNat c) (encodeReusePlan m) r3) in
           rewrite decodeReusePlanCanon canon r2 m r3 hM in
           rewrite canon.natCanon r1 c r2 hC in
           canon.natCanon bs s r1 hS)
decodeFieldsCanon canon OpHole bs ins rest prf with (decodeHoleKind bs) proof hH
  _ | Left _ = absurd prf
  _ | Right (hk, r1) = case prf of Refl => (Refl, (), decodeHoleKindCanon canon bs hk r1 hH)
decodeFieldsCanon canon OpFrameOp bs ins rest prf with (decodeTag TagFrame frameKindFromCode bs) proof hF
  _ | Left _ = absurd prf
  _ | Right (fk, r1) with (decodeNat r1) proof hN
    _ | Left _ = absurd prf
    _ | Right (n, r2) = case prf of
      Refl =>
        (Refl, (),
         rewrite canon.natCanon r1 n r2 hN in
         decodeTagCanon TagFrame frameKindCode frameKindFromCode frameKindFromCodeCanon bs fk r1 hF)
decodeFieldsCanon _ OpBarrier bs ins rest prf with (decodeTag TagMemScope memScopeFromCode bs) proof hS
  _ | Left _ = absurd prf
  _ | Right (sc, r1) = case prf of
    Refl => (Refl, (), decodeTagCanon TagMemScope memScopeCode memScopeFromCode memScopeFromCodeCanon bs sc r1 hS)
decodeFieldsCanon _ OpExchange bs ins rest prf with (decodeTag TagMemScope memScopeFromCode bs) proof hS
  _ | Left _ = absurd prf
  _ | Right (sc, r1) with (decodeTag TagCacheHint cacheHintFromCode r1) proof hC
    _ | Left _ = absurd prf
    _ | Right (ch, r2) = case prf of
      Refl =>
        (Refl, (),
         rewrite decodeTagCanon TagCacheHint cacheHintCode cacheHintFromCode cacheHintFromCodeCanon r1 ch r2 hC in
         decodeTagCanon TagMemScope memScopeCode memScopeFromCode memScopeFromCodeCanon bs sc r1 hS)
decodeFieldsCanon _ OpShuffle bs ins rest prf with (decodeTag TagShuffle shuffleModeFromCode bs) proof hS
  _ | Left _ = absurd prf
  _ | Right (sm, r1) = case prf of
    Refl => (Refl, (), decodeTagCanon TagShuffle shuffleModeCode shuffleModeFromCode shuffleModeFromCodeCanon bs sm r1 hS)

public export
0 decodeParameterCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) ->
                         (p : (Ty, OwnershipMode)) -> (rest : List Bits8) ->
                         decodeParameter bs = Right (p, rest) -> encodeParameter p ++ rest = bs
decodeParameterCanon canon bs p rest prf with (decodeTy bs) proof hT
  _ | Left _ = absurd prf
  _ | Right (ty, r1) with (decodeTag TagOwnership ownershipDecode r1) proof hM
    _ | Left _ = absurd prf
    _ | Right (mode, r2) = case prf of
      Refl =>
        rewrite sym (appendAssociative (encodeTy ty) [ownershipCode mode] r2) in
        rewrite decodeTagCanon TagOwnership ownershipCode ownershipDecode ownershipDecodeCanon r1 mode r2 hM in
        decodeTyCanon canon bs ty r1 hT

public export
0 decodeClosSigCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) ->
                       (sig : ClosSig) -> (rest : List Bits8) ->
                       decodeClosSig bs = Right (sig, rest) -> encodeClosSig sig ++ rest = bs
decodeClosSigCanon canon bs sig rest prf with (decodeList decodeParameter bs) proof hPs
  _ | Left _ = absurd prf
  _ | Right (ps, r1) with (decodeTy r1) proof hTy
    _ | Left _ = absurd prf
    _ | Right (ty, r2) = case prf of
      Refl =>
        rewrite sym (appendAssociative (encodeList encodeParameter ps) (encodeTy ty) r2) in
        rewrite decodeTyCanon canon r1 ty r2 hTy in
        decodeListCanon canon encodeParameter decodeParameter (decodeParameterCanon canon) bs ps r1 hPs

public export
0 decodeBlockArgCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) ->
                        (arg : BlockArg) -> (rest : List Bits8) ->
                        decodeBlockArg bs = Right (arg, rest) -> encodeBlockArg arg ++ rest = bs
decodeBlockArgCanon canon bs arg rest prf with (decodeNat bs) proof hId
  _ | Left _ = absurd prf
  _ | Right (aid, r1) with (decodeParameter r1) proof hP
    _ | Left _ = absurd prf
    _ | Right ((ty, mode), r2) = case prf of
      Refl =>
        rewrite sym (appendAssociative (encodeNat aid) (encodeParameter (ty, mode)) r2) in
        rewrite decodeParameterCanon canon r1 (ty, mode) r2 hP in
        canon.natCanon bs aid r1 hId

public export
0 decodeRegionCanon : (0 canon : WirePrimCanon) -> (bs : List Bits8) ->
                      (rn : RegionNode) -> (rest : List Bits8) ->
                      decodeRegion bs = Right (rn, rest) -> encodeRegion rn ++ rest = bs
decodeRegionCanon canon bs rn rest prf with (decodeNat bs) proof hId
  _ | Left _ = absurd prf
  _ | Right (rid, r1) with (decodeMaybe decodeNat r1) proof hPar
    _ | Left _ = absurd prf
    _ | Right (par, r2) with (decodeTag TagRgnKind rgnKindFromCode r2) proof hKnd
      _ | Left _ = absurd prf
      _ | Right (knd, r3) with (decodeList decodeBlockArg r3) proof hArgs
        _ | Left _ = absurd prf
        _ | Right (args, r4) with (decodeList (decodePair decodeNat decodeNat) r4) proof hDecls
          _ | Left _ = absurd prf
          _ | Right (decls, r5) with (decodeList decodeNat r5) proof hSs
            _ | Left _ = absurd prf
            _ | Right (ss, r6) with (decodeNat r6) proof hTm
              _ | Left _ = absurd prf
              _ | Right (tm, r7) = case prf of
                Refl =>
                  rewrite sym (appendAssociative (encodeNat rid) (encodeMaybe encodeNat par ++ [rgnKindCode knd] ++ encodeList encodeBlockArg args ++ encodeList (encodePair encodeNat encodeNat) decls ++ encodeList encodeNat ss ++ encodeNat tm) r7) in
                  rewrite sym (appendAssociative (encodeMaybe encodeNat par) ([rgnKindCode knd] ++ encodeList encodeBlockArg args ++ encodeList (encodePair encodeNat encodeNat) decls ++ encodeList encodeNat ss ++ encodeNat tm) r7) in
                  rewrite sym (appendAssociative (encodeList encodeBlockArg args) (encodeList (encodePair encodeNat encodeNat) decls ++ encodeList encodeNat ss ++ encodeNat tm) r7) in
                  rewrite sym (appendAssociative (encodeList (encodePair encodeNat encodeNat) decls) (encodeList encodeNat ss ++ encodeNat tm) r7) in
                  rewrite sym (appendAssociative (encodeList encodeNat ss) (encodeNat tm) r7) in
                  rewrite canon.natCanon r6 tm r7 hTm in
                  rewrite decodeListCanon canon encodeNat decodeNat canon.natCanon r5 ss r6 hSs in
                  rewrite decodeListCanon canon (encodePair encodeNat encodeNat) (decodePair decodeNat decodeNat)
                            (decodePairCanon encodeNat decodeNat encodeNat decodeNat canon.natCanon canon.natCanon)
                            r4 decls r5 hDecls in
                  rewrite decodeListCanon canon encodeBlockArg decodeBlockArg (decodeBlockArgCanon canon) r3 args r4 hArgs in
                  rewrite decodeTagCanon TagRgnKind rgnKindCode rgnKindFromCode rgnKindFromCodeCanon r2 knd r3 hKnd in
                  rewrite decodeMaybeCanon encodeNat decodeNat canon.natCanon r1 par r2 hPar in
                  canon.natCanon bs rid r1 hId
