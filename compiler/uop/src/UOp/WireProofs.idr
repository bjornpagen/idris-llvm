-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Universal structural round-trip and converse-canonicality proofs for the
||| canonical binary `.uir` wire format (`UOp.Wire`), culminating in
||| `wireModuleRoundtrip` and `decodeFieldsCanon`.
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
import UOp.HashName
import UOp.Id.Numbered
import UOp.Op
import UOp.Proofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- What decoding a literal guarantees of it

public export
CanonConst : ConstVal -> Type
CanonConst (CBits w _ n) = maskBits w n = n
CanonConst (CFin b v)    = canonFin b v = True
CanonConst _             = ()

public export
CanonInstr : Instruction -> Type
CanonInstr (InstConst c) = CanonConst c
CanonInstr _             = ()

0 decEqRefl : {0 a : Type} -> (dec : (x, y : a) -> Dec (x = y)) -> (x : a) -> dec x x = Yes Refl
decEqRefl dec x with (dec x x)
  _ | Yes Refl = Refl
  _ | No neq   = void (neq Refl)

-- Round trips. Each walks the value once, compares its strings, characters,
-- integers and 64-bit words with what their digits give back, and returns the
-- proof that the whole value is read back, or the constant that is not.

0 ahead : {0 enc : a -> List Bits8} -> Reads enc dec x -> (more, rest : List Bits8) ->
          dec ((enc x ++ more) ++ rest) = Right (x, more ++ rest)
ahead (Back law) more rest = trans (cong dec (sym (appendAssociative (enc x) more rest))) (law (more ++ rest))

public export
wirePairRoundtrip : {0 encA : a -> List Bits8} -> {0 encB : b -> List Bits8} ->
                    ((x : a) -> Either WireError (Reads encA decA x)) ->
                    ((y : b) -> Either WireError (Reads encB decB y)) ->
                    (p : (a, b)) -> Either WireError (Reads (encodePair encA encB) (decodePair decA decB) p)
wirePairRoundtrip lawA lawB (x, y) = do
  hx <- lawA x
  hy <- lawB y
  Right (Back (\rest => rewrite ahead hx (encB y) rest in rewrite back hy rest in Refl))

public export
wireMaybeRoundtrip : {0 enc : a -> List Bits8} -> ((x : a) -> Either WireError (Reads enc dec x)) ->
                     (m : Maybe a) -> Either WireError (Reads (encodeMaybe enc) (decodeMaybe dec) m)
wireMaybeRoundtrip _   Nothing  = Right (Back (\_ => Refl))
wireMaybeRoundtrip law (Just x) = do
  hx <- law x
  Right (Back (\rest => rewrite back hx rest in Refl))

wireListElemsRoundtrip : {0 enc : a -> List Bits8} -> ((x : a) -> Either WireError (Reads enc dec x)) ->
                         (xs : List a) ->
                         Either WireError (Proven ((rest : List Bits8) ->
                           decodeListElems dec (length xs) (encodeListElems enc xs ++ rest) = Right (xs, rest)))
wireListElemsRoundtrip law xs = go xs (Because (\_ => Refl)) (\p => p)
  where
    0 ListLaw : List a -> Type
    ListLaw ys = (rest : List Bits8) ->
                 decodeListElems dec (length ys) (encodeListElems enc ys ++ rest) = Right (ys, rest)

    go : (ys : List a) -> Proven (ListLaw []) -> (0 k : ListLaw ys -> ListLaw xs) ->
         Either WireError (Proven (ListLaw xs))
    go [] (Because _) k = Right (Because (k (\_ => Refl)))
    go (y :: ys) seed k = do
      hy <- law y
      go ys seed (\hRest => k (\rest => rewrite ahead hy (encodeListElems enc ys) rest in rewrite hRest rest in Refl))

public export
wireListRoundtrip : {0 enc : a -> List Bits8} -> ((x : a) -> Either WireError (Reads enc dec x)) ->
                    (xs : List a) -> Either WireError (Reads (encodeList enc) (decodeList dec) xs)
wireListRoundtrip law xs = do
  Because hxs <- wireListElemsRoundtrip law xs
  Right (Back (\rest => rewrite ahead (nat (length xs)) (encodeListElems enc xs) rest in hxs rest))

||| A string is written as its characters, so packing them must give it back.
public export
wireStringRoundtrip : (s : String) -> Either WireError (Reads Wire.encodeString Wire.decodeString s)
wireStringRoundtrip s = do
  chars <- wireListRoundtrip charReads (unpack s)
  Because same <- agree (ErrUnwritable (CStr s)) (pack (unpack s)) s
  Right (Back (\rest =>
    readAsLaw encodeString s rest $
    trans (cong (`bindE` \r => Right (pack (fst r), ErrNonCanonicalStr)) (back chars rest))
          (cong (\t => Right (t, ErrNonCanonicalStr)) same)))

-- Universal fuel-free `Ty` round-trip proof over `SizeAccessible`

0 boundedLaw : (res : Either WireError (a, List Bits8)) -> (0 canon : Yields (Wrote enc bs) res) ->
               res = Right (x, rest) ->
               (q : LTE (length rest) (length bs) ** bounded enc bs res canon = Right (x, Element rest q))
boundedLaw (Right _) _ Refl = (_ ** Refl)
boundedLaw (Left _)  _ prf  = absurd prf

0 wireNatBoundLaw : (n : _) -> (rest : List Bits8) ->
  (q : LTE (length rest) (length (encodeNat n ++ rest)) **
    decodeNatBound (encodeNat n ++ rest) = Right (n, Element rest q))
wireNatBoundLaw n rest = boundedLaw _ _ (decodeNatLaw n rest)

0 wireWordBoundLaw : (b : Bits64) -> (rest : List Bits8) -> decodeBits64LE (encodeBits64LE b ++ rest) = Right (b, rest) ->
  (q : LTE (length rest) (length (encodeBits64LE b ++ rest)) **
    decodeBits64LEBound (encodeBits64LE b ++ rest) = Right (b, Element rest q))
wireWordBoundLaw _ _ = boundedLaw _ _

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

0 TyReads : Ty -> Type
TyReads t = (rest : List Bits8) -> (acc : SizeAccessible (encodeTyOnto t rest)) ->
            (p : LT (length rest) (length (encodeTyOnto t rest)) **
              decodeTyAcc (encodeTyOnto t rest) acc = Right (t, Element rest p))

0 TysRead : List Ty -> Type
TysRead ts = (rest : List Bits8) -> (acc : SizeAccessible (encodeTyElemsOnto ts rest)) ->
             (q : LTE (length rest) (length (encodeTyElemsOnto ts rest)) **
               decodeTyListAcc (length ts) (encodeTyElemsOnto ts rest) acc = Right (ts, Element rest q))

mutual
  wireTyAccRoundtrip : (t : Ty) -> Either WireError (Proven (TyReads t))
  wireTyAccRoundtrip TUnit = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBool = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF64 = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TChar = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBig = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TStr = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBuilder = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBuffer = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TReuseTok = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF32 = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF16 = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBF16 = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF8E4M3 = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF8E5M2 = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip (TInt w s) = Right (Because (\_, (Access _) =>
    (LTESucc (lteSuccRight (lteSuccRight reflexive)) **
      rewrite widthCodeRoundtrip w in rewrite signedCodeRoundtrip s in Refl)))
  wireTyAccRoundtrip (TPacked4 k) = Right (Because (\_, (Access _) =>
    (LTESucc (lteSuccRight reflexive) ** rewrite packed4Law k in Refl)))
    where
      0 packed4Law : (x : Packed4Kind) -> packed4Decode (packed4Code x) = Just x
      packed4Law P4E2M1 = Refl
      packed4Law P4S4   = Refl
      packed4Law P4U4   = Refl
  wireTyAccRoundtrip (TSum n) = Right (Because (\rest, (Access _) =>
    let (q ** eqN) = wireNatBoundLaw n rest
    in (LTESucc q ** rewrite eqN in Refl)))
  wireTyAccRoundtrip (TClosure n) = Right (Because (\rest, (Access _) =>
    let (q ** eqN) = wireNatBoundLaw n rest
    in (LTESucc q ** rewrite eqN in Refl)))
  wireTyAccRoundtrip (TFin b) = do
    word <- bits64Reads b
    Right (Because (\rest, (Access _) =>
      let (q ** eqB) = wireWordBoundLaw b rest (back word rest)
      in (LTESucc q ** rewrite eqB in Refl)))
  wireTyAccRoundtrip (TProd ts) = do
    Because elems <- wireTyListAccRoundtrip ts
    Right (Because (\rest, (Access rec) =>
      let (q ** eqN) = wireNatBoundLaw (length ts) (encodeTyElemsOnto ts rest)
          (q2 ** eqL) = elems rest (rec (encodeTyElemsOnto ts rest) (LTESucc q))
      in (LTESucc (transitive q2 q) ** rewrite eqN in rewrite eqL in Refl)))
  wireTyAccRoundtrip (TArray n a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) =>
      let (q ** eqN) = wireNatBoundLaw n (encodeTyOnto a rest)
          (p2 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc q))
      in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)))
  wireTyAccRoundtrip (TLArray n a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) =>
      let (q ** eqN) = wireNatBoundLaw n (encodeTyOnto a rest)
          (p2 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc q))
      in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)))
  wireTyAccRoundtrip (TVec n a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) =>
      let (q ** eqN) = wireNatBoundLaw n (encodeTyOnto a rest)
          (p2 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc q))
      in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)))
  wireTyAccRoundtrip (TIORef a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) =>
      let (p1 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
      in (lteSuccRight p1 ** rewrite eqA in Refl)))
  wireTyAccRoundtrip (TIOArray a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) =>
      let (p1 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
      in (lteSuccRight p1 ** rewrite eqA in Refl)))
  wireTyAccRoundtrip (TMemo a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) =>
      let (p1 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
      in (lteSuccRight p1 ** rewrite eqA in Refl)))
  wireTyAccRoundtrip (THolePtr a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) =>
      let (p1 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
      in (lteSuccRight p1 ** rewrite eqA in Refl)))

  wireTyListAccRoundtrip : (ts : List Ty) -> Either WireError (Proven (TysRead ts))
  wireTyListAccRoundtrip []        = Right (Because (\_, _ => (reflexive ** Refl)))
  wireTyListAccRoundtrip (t :: ts) = do
    Because first <- wireTyAccRoundtrip t
    Because others <- wireTyListAccRoundtrip ts
    Right (Because (\rest, (Access rec) =>
      let (p1 ** eqT) = first (encodeTyElemsOnto ts rest) (Access rec)
          (q2 ** eqTs) = others rest (rec (encodeTyElemsOnto ts rest) p1)
      in (transitive q2 (lteSuccLeft p1) ** rewrite eqT in rewrite eqTs in Refl)))

||| Universal `Ty` wire round-trip: `decodeTy (encodeTy t ++ rest) = Right (t, rest)`.
public export
wireTyRoundtrip : (t : Ty) -> Either WireError (Reads Wire.encodeTy Wire.decodeTy t)
wireTyRoundtrip t = do
  Because onto <- wireTyAccRoundtrip t
  Right (Back (\rest =>
    rewrite encodeTyOntoApp t rest in
    let (_ ** eq) = onto rest (sizeAccessible (encodeTyOnto t rest))
    in rewrite eq in Refl))

-- Loc, ConstVal, HoleKind, Instruction, UOpNode, RegionNode and FnGraph

public export
wireLocRoundtrip : (l : Loc) -> Either WireError (Reads Wire.encodeLoc Wire.decodeLoc l)
wireLocRoundtrip (MkLoc f ln cl) = do
  file <- wireStringRoundtrip f
  Right (Back (\rest =>
    rewrite ahead file (encodeNat ln ++ encodeNat cl) rest in
    rewrite ahead (nat ln) (encodeNat cl) rest in
    rewrite decodeNatLaw cl rest in Refl))

0 bitsLaw : (w : Width) -> (s : Signedness) -> (n : Integer) -> maskBits w n = n ->
            Reads Wire.encodeInteger Wire.decodeInteger n -> Reads Wire.encodeConst Wire.decodeConst (CBits w s n)
bitsLaw w s n masked digits = Back (\rest =>
  rewrite masked in
  rewrite widthCodeRoundtrip w in
  rewrite signedCodeRoundtrip s in
  rewrite back digits rest in
  rewrite masked in
  rewrite decEqRefl decEq n in Refl)

literalReads : (w : Width) -> (s : Signedness) -> (n : Integer) -> (0 digits : Reads Wire.encodeInteger Wire.decodeInteger n) ->
               Dec (maskBits w n = n) -> Either WireError (Reads Wire.encodeConst Wire.decodeConst (CBits w s n))
literalReads w s n digits (Yes masked) = Right (Back (back (bitsLaw w s n masked digits)))
literalReads w s n _      (No _)       = Left (ErrNonCanonicalBits w n)

0 finLaw : (b, v : Bits64) -> canonFin b v = True ->
           Reads Wire.encodeBits64LE Wire.decodeBits64LE b ->
           Reads Wire.encodeBits64LE Wire.decodeBits64LE v ->
           Reads Wire.encodeConst Wire.decodeConst (CFin b v)
finLaw b v ok bound value = Back (\rest =>
  rewrite ahead bound (encodeBits64LE v) rest in
  rewrite back value rest in
  validFin (decideBool (canonFin b v)))
  where
    validFin : (d : BoolDec (canonFin b v)) -> checkCanonFin b v rest d = Right (CFin b v, rest)
    validFin (IsTrue _)   = Refl
    validFin (IsFalse no) = void (absurd (trans (sym no) ok))

finReads : (b, v : Bits64) -> (0 bound : Reads Wire.encodeBits64LE Wire.decodeBits64LE b) ->
           (0 value : Reads Wire.encodeBits64LE Wire.decodeBits64LE v) ->
           BoolDec (canonFin b v) -> Either WireError (Reads Wire.encodeConst Wire.decodeConst (CFin b v))
finReads b v bound value (IsTrue ok)  = Right (Back (back (finLaw b v ok bound value)))
finReads b v _     _     (IsFalse _)  = Left (ErrNonCanonicalFin b v)

public export
wireConstRoundtrip : (c : ConstVal) -> Either WireError (Reads Wire.encodeConst Wire.decodeConst c)
wireConstRoundtrip CUnit         = Right (Back (\_ => Refl))
wireConstRoundtrip (CBool False) = Right (Back (\_ => Refl))
wireConstRoundtrip (CBool True)  = Right (Back (\_ => Refl))
wireConstRoundtrip (CBits w s n) = do
  digits <- integerReads n
  literalReads w s n digits (decEq (maskBits w n) n)
wireConstRoundtrip (CF64 b) = do
  word <- bits64Reads b
  Right (Back (\rest => rewrite back word rest in Refl))
wireConstRoundtrip (CChar c) = do
  char <- charReads c
  Right (Back (\rest => rewrite back char rest in Refl))
wireConstRoundtrip (CBig n) = do
  digits <- integerReads n
  Right (Back (\rest => rewrite back digits rest in Refl))
wireConstRoundtrip (CStr s) = do
  chars <- wireStringRoundtrip s
  Right (Back (\rest => rewrite back chars rest in Refl))
wireConstRoundtrip (CAtom s c) = Right (Back (\rest =>
  rewrite ahead (nat s) (encodeNat c) rest in
  rewrite decodeNatLaw c rest in Refl))
wireConstRoundtrip (CFin b v) = do
  bound <- bits64Reads b
  value <- bits64Reads v
  finReads b v bound value (decideBool (canonFin b v))

0 refusal : (w : Width) -> (s : Signedness) -> (n : Integer) -> Not (n = maskBits w n) ->
            Reads Wire.encodeInteger Wire.decodeInteger n -> (rest : List Bits8) ->
            decodeConst (constTagCode CTBits :: widthCode w :: signedCode s :: encodeInteger n ++ rest) =
            Left (ErrNonCanonicalBits w n)
refusal w s n bad digits rest =
  rewrite widthCodeRoundtrip w in
  rewrite signedCodeRoundtrip s in
  rewrite back digits rest in noBits (decEq n (maskBits w n))
  where
    noBits : (d : Dec (n = maskBits w n)) -> checkCanonBitsDec w s n rest d = Left (ErrNonCanonicalBits w n)
    noBits (Yes eq) = void (bad eq)
    noBits (No _)   = Refl

||| Non-canonical `CBits` wire payloads (`n /= maskBits w n`) are always rejected.
public export
wireConstRejectsNonCanon : (w : Width) -> (s : Signedness) -> (n : Integer) -> (0 bad : Not (n = maskBits w n)) ->
  Either WireError (Proven ((rest : List Bits8) ->
    decodeConst (constTagCode CTBits :: widthCode w :: signedCode s :: encodeInteger n ++ rest) =
    Left (ErrNonCanonicalBits w n)))
wireConstRejectsNonCanon w s n bad = do
  digits <- integerReads n
  Right (Because (refusal w s n bad digits))

0 finRefusal : (b, v : Bits64) -> (0 bad : canonFin b v = False) ->
               (0 bound : Reads Wire.encodeBits64LE Wire.decodeBits64LE b) ->
               (0 value : Reads Wire.encodeBits64LE Wire.decodeBits64LE v) -> (rest : List Bits8) ->
               decodeConst (constTagCode CTFin :: encodeBits64LE b ++ encodeBits64LE v ++ rest) =
               Left (ErrNonCanonicalFin b v)
finRefusal b v bad bound value rest =
  rewrite appendAssociative (encodeBits64LE b) (encodeBits64LE v) rest in
  rewrite ahead bound (encodeBits64LE v) rest in
  rewrite back value rest in
  reject (decideBool (canonFin b v))
  where
    reject : (d : BoolDec (canonFin b v)) -> checkCanonFin b v rest d = Left (ErrNonCanonicalFin b v)
    reject (IsTrue ok) = void (absurd (trans (sym bad) ok))
    reject (IsFalse _) = Refl

||| Out-of-range or uninhabited `CFin` wire payloads (`not (b >= 2 && v < b)`) are always rejected.
public export
wireConstRejectsBadFin : (b, v : Bits64) -> (0 bad : canonFin b v = False) ->
  Either WireError (Proven ((rest : List Bits8) ->
    decodeConst (constTagCode CTFin :: encodeBits64LE b ++ encodeBits64LE v ++ rest) =
    Left (ErrNonCanonicalFin b v)))
wireConstRejectsBadFin b v bad = do
  bound <- bits64Reads b
  value <- bits64Reads v
  Right (Because (finRefusal b v bad bound value))

0 openRoundtrip : (m : Bits64) -> (0 nz : (m == 0) = False) -> (rest : List Bits8) ->
                  openFormation m rest = Right (OpenFields m nz, rest)
openRoundtrip m nz rest with (m == 0)
  openRoundtrip m Refl rest | False = Refl

wireFormationRoundtrip : (fm : Formation) -> Either WireError (Reads Wire.encodeFormation Wire.decodeFormation fm)
wireFormationRoundtrip FreshCell  = Right (Back (\_ => Refl))
wireFormationRoundtrip StaticCell = Right (Back (\_ => Refl))
wireFormationRoundtrip (OpenFields m nz) = do
  mask <- bits64Reads m
  Right (Back (\rest => rewrite back mask rest in openRoundtrip m nz rest))

wireReusePlanRoundtrip : (plan : ReusePlan) -> Either WireError (Reads Wire.encodeReusePlan Wire.decodeReusePlan plan)
wireReusePlanRoundtrip RetagCell = Right (Back (\_ => Refl))
wireReusePlanRoundtrip (TryReuse m) = do
  mask <- bits64Reads m
  Right (Back (\rest => rewrite back mask rest in Refl))
wireReusePlanRoundtrip (SameCtor m) = do
  mask <- bits64Reads m
  Right (Back (\rest => rewrite back mask rest in Refl))
wireReusePlanRoundtrip (OpenReuse True k h) = do
  kept <- bits64Reads k
  holes <- bits64Reads h
  Right (Back (\rest => rewrite ahead kept (encodeBits64LE h) rest in rewrite back holes rest in Refl))
wireReusePlanRoundtrip (OpenReuse False k h) = do
  kept <- bits64Reads k
  holes <- bits64Reads h
  Right (Back (\rest => rewrite ahead kept (encodeBits64LE h) rest in rewrite back holes rest in Refl))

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
instructionRoundtrip : (ins : Instruction) ->
                       Either WireError (Reads Wire.encodeFields (Wire.decodeFields (instructionOp ins)) ins)
instructionRoundtrip InstWhere      = Right (Back (\_ => Refl))
instructionRoundtrip InstTag        = Right (Back (\_ => Refl))
instructionRoundtrip InstApply      = Right (Back (\_ => Refl))
instructionRoundtrip InstArrayIndex = Right (Back (\_ => Refl))
instructionRoundtrip InstDup        = Right (Back (\_ => Refl))
instructionRoundtrip InstIsUnique   = Right (Back (\_ => Refl))
instructionRoundtrip InstReturn     = Right (Back (\_ => Refl))
instructionRoundtrip InstLoad       = Right (Back (\_ => Refl))
instructionRoundtrip InstStore      = Right (Back (\_ => Refl))
instructionRoundtrip (InstReset ReleaseFields) = Right (Back (\_ => Refl))
instructionRoundtrip (InstReset (TakeFields s c)) = Right (Back (\rest =>
  rewrite ahead (nat s) (encodeNat c) rest in
  rewrite decodeNatLaw c rest in Refl))
instructionRoundtrip (InstConst c) = do
  const <- wireConstRoundtrip c
  Right (Back (\rest => rewrite back const rest in Refl))
instructionRoundtrip (InstAlu a)  = Right (Back (\rest => rewrite wireAluRoundtrip a rest in Refl))
instructionRoundtrip (InstCast c) = Right (Back (\_ => rewrite wireCastRoundtrip c in Refl))
instructionRoundtrip (InstGuard g c l) = do
  loc <- wireLocRoundtrip l
  Right (Back (\rest =>
    rewrite wireGuardRoundtrip g in
    rewrite wireCrashRoundtrip c in
    rewrite back loc rest in Refl))
instructionRoundtrip (InstCrash c l) = do
  loc <- wireLocRoundtrip l
  Right (Back (\rest => rewrite wireCrashRoundtrip c in rewrite back loc rest in Refl))
instructionRoundtrip (InstCall fn) = Right (Back (\rest => rewrite decodeIdLaw fn rest in Refl))
instructionRoundtrip (InstTailCall fn) = Right (Back (\rest => rewrite decodeIdLaw fn rest in Refl))
instructionRoundtrip (InstExtCall (BuiltinCall s)) = Right (Back (\_ => rewrite symCodeRoundtrip s in Refl))
instructionRoundtrip (InstExtCall (RustCall key)) = do
  name <- wireStringRoundtrip key
  Right (Back (\rest => rewrite back name rest in Refl))
instructionRoundtrip (InstJump r) = Right (Back (\rest => rewrite decodeIdLaw r rest in Refl))
instructionRoundtrip (InstSwitch arms d) = do
  keys <- wireListRoundtrip (wirePairRoundtrip integerReads idReads) arms
  Right (Back (\rest =>
    rewrite ahead keys (encodeId d) rest in
    rewrite decodeIdLaw d rest in Refl))
instructionRoundtrip (InstCon s c m) = do
  formation <- wireFormationRoundtrip m
  Right (Back (\rest =>
    rewrite ahead (nat s) (encodeNat c ++ encodeFormation m) rest in
    rewrite ahead (nat c) (encodeFormation m) rest in
    rewrite back formation rest in Refl))
instructionRoundtrip (InstField s c f) = Right (Back (\rest =>
  rewrite ahead (nat s) (encodeNat c ++ encodeNat f) rest in
  rewrite ahead (nat c) (encodeNat f) rest in
  rewrite decodeNatLaw f rest in Refl))
instructionRoundtrip (InstLambda c r) = Right (Back (\rest =>
  rewrite ahead (nat c) (encodeId r) rest in
  rewrite decodeIdLaw r rest in Refl))
instructionRoundtrip (InstMemoDelay False r) = Right (Back (\rest => rewrite decodeIdLaw r rest in Refl))
instructionRoundtrip (InstMemoDelay True r)  = Right (Back (\rest => rewrite decodeIdLaw r rest in Refl))
instructionRoundtrip (InstMemoForce l) = do
  loc <- wireLocRoundtrip l
  Right (Back (\rest => rewrite back loc rest in Refl))
instructionRoundtrip (InstArrayBuild rk r) = Right (Back (\rest =>
  rewrite ahead (nat rk) (encodeId r) rest in
  rewrite decodeIdLaw r rest in Refl))
instructionRoundtrip (InstArrayView rk) = Right (Back (\rest => rewrite decodeNatLaw rk rest in Refl))
instructionRoundtrip (InstRange ax r) = Right (Back (\rest =>
  rewrite wireAxisRoundtrip ax in rewrite decodeIdLaw r rest in Refl))
instructionRoundtrip (InstReduce step fp r) = do
  state <- wireTyRoundtrip step.stateTy
  Right (Back (\rest =>
    rewrite wireAcOpRoundtrip step.operation in rewrite wireFpRoundtrip fp in
    rewrite ahead state (encodeId r) rest in
    rewrite decodeIdLaw r rest in
    rewrite stepRoundtrip step in Refl))
instructionRoundtrip (InstAlloc ak)      = Right (Back (\_ => rewrite wireAllocRoundtrip ak in Refl))
instructionRoundtrip (InstArrayUpdate r) = Right (Back (\rest => rewrite decodeIdLaw r rest in Refl))
instructionRoundtrip (InstDrop dk)       = Right (Back (\_ => rewrite wireDropRoundtrip dk in Refl))
instructionRoundtrip (InstReuse s c m) = do
  plan <- wireReusePlanRoundtrip m
  Right (Back (\rest =>
    rewrite ahead (nat s) (encodeNat c ++ encodeReusePlan m) rest in
    rewrite ahead (nat c) (encodeReusePlan m) rest in
    rewrite back plan rest in Refl))
instructionRoundtrip (InstHole HoleRoot)      = Right (Back (\_ => Refl))
instructionRoundtrip (InstHole (HoleField i)) = Right (Back (\rest => rewrite decodeNatLaw i rest in Refl))
instructionRoundtrip (InstHole HoleFill)      = Right (Back (\_ => Refl))
instructionRoundtrip (InstHole HoleTake)      = Right (Back (\_ => Refl))
instructionRoundtrip (InstFrameOp fk n) = Right (Back (\rest =>
  rewrite wireFrameRoundtrip fk in rewrite decodeNatLaw n rest in Refl))
instructionRoundtrip (InstSync sc) = Right (Back (\_ => rewrite wireSyncRoundtrip sc in Refl))
instructionRoundtrip (InstExchange sc ch) = Right (Back (\_ =>
  rewrite wireMemScopeRoundtrip sc in rewrite wireCacheHintRoundtrip ch in Refl))
instructionRoundtrip (InstShuffle sm) = Right (Back (\_ => rewrite wireShuffleRoundtrip sm in Refl))

0 ResultReads : UOpNode -> Maybe Ty -> Type
ResultReads nd Nothing  = Reads Wire.encodeTy Wire.decodeTy nd.ty
ResultReads _  (Just _) = ()

0 resultLaw : (nd : UOpNode) -> (m : Maybe Ty) ->
              (0 same : intrinsicResult nd.instr = m) ->
              (0 _ : ResultReads nd m) ->
              (rest : List Bits8) -> decodeResult (intrinsicResult nd.instr) (encodeResult nd ++ rest) = Right (nd.ty, rest)
resultLaw nd Nothing  same law rest with (intrinsicResult nd.instr)
  _ | Nothing = back law rest
  _ | Just _  = absurd same
resultLaw nd (Just t) same _   rest with (intrinsicResult nd.instr) proof known
  _ | Nothing = absurd same
  _ | Just _  = cong (\x => Right (x, rest)) (trans (sym (cong (pick nd.ty) known)) (fixedTy nd))

resultReads : (nd : UOpNode) -> (m : Maybe Ty) -> Either WireError (Proven (ResultReads nd m))
resultReads nd Nothing = case wireTyRoundtrip nd.ty of
  Left err => Left err
  Right r  => Right (Because r)
resultReads _  (Just _) = Right (Because ())

public export
wireNodeRoundtrip : (nd : UOpNode) ->
                    Either WireError (Reads Wire.encodeNode Wire.decodeNode nd)
wireNodeRoundtrip nd = do
  srcs <- wireListRoundtrip idReads nd.src
  fields <- instructionRoundtrip nd.instr
  Because ty <- resultReads nd (intrinsicResult nd.instr)
  Right (Back (\rest =>
    rewrite ahead (ident nd.nodeId) (opCode nd.op :: (encodeId nd.home ++ encodeList encodeId nd.src ++ encodeFields nd.instr ++ encodeResult nd)) rest in
    rewrite opCodeRoundtrip nd.op in
    rewrite ahead (ident nd.home) (encodeList encodeId nd.src ++ encodeFields nd.instr ++ encodeResult nd) rest in
    rewrite ahead srcs (encodeFields nd.instr ++ encodeResult nd) rest in
    rewrite ahead fields (encodeResult nd) rest in
    rewrite resultLaw nd (intrinsicResult nd.instr) Refl ty rest in
    rewrite allocatedReadback nd in Refl))

public export
wireParameterRoundtrip : (p : (Ty, OwnershipMode)) -> Either WireError (Reads Wire.encodeParameter Wire.decodeParameter p)
wireParameterRoundtrip (t, m) = do
  ty <- wireTyRoundtrip t
  Right (Back (\rest =>
    rewrite ahead ty [ownershipCode m] rest in
    rewrite ownershipLaw m in Refl))
  where
    0 ownershipLaw : (x : OwnershipMode) -> ownershipDecode (ownershipCode x) = Just x
    ownershipLaw Borrow = Refl
    ownershipLaw Owned  = Refl
    ownershipLaw Unique = Refl

public export
wireClosSigRoundtrip : (sig : ClosSig) -> Either WireError (Reads Wire.encodeClosSig Wire.decodeClosSig sig)
wireClosSigRoundtrip (MkClosSig ps t) = do
  params <- wireListRoundtrip wireParameterRoundtrip ps
  ty <- wireTyRoundtrip t
  Right (Back (\rest => rewrite ahead params (encodeTy t) rest in rewrite back ty rest in Refl))

public export
wireBlockArgRoundtrip : (arg : BlockArg) -> Either WireError (Reads Wire.encodeBlockArg Wire.decodeBlockArg arg)
wireBlockArgRoundtrip (MkBlockArg i ty m) = do
  param <- wireParameterRoundtrip (ty, m)
  Right (Back (\rest =>
    rewrite ahead (ident i) (encodeParameter (ty, m)) rest in
    rewrite back param rest in Refl))

public export
wireRegionRoundtrip : (rn : RegionNode) -> Either WireError (Reads Wire.encodeRegion Wire.decodeRegion rn)
wireRegionRoundtrip (MkRegionNode rid par knd args decls ss tm) = do
  parent <- wireMaybeRoundtrip idReads par
  params <- wireListRoundtrip wireBlockArgRoundtrip args
  declared <- wireListRoundtrip (wirePairRoundtrip natReads idReads) decls
  stmts <- wireListRoundtrip idReads ss
  Right (Back (\rest =>
    rewrite ahead (ident rid) (encodeMaybe encodeId par ++ [rgnKindCode knd] ++ encodeList encodeBlockArg args ++ encodeList (encodePair encodeNat encodeId) decls ++ encodeList encodeId ss ++ encodeId tm) rest in
    rewrite ahead parent ([rgnKindCode knd] ++ encodeList encodeBlockArg args ++ encodeList (encodePair encodeNat encodeId) decls ++ encodeList encodeId ss ++ encodeId tm) rest in
    rewrite wireRgnKindRoundtrip knd in
    rewrite ahead params (encodeList (encodePair encodeNat encodeId) decls ++ encodeList encodeId ss ++ encodeId tm) rest in
    rewrite ahead declared (encodeList encodeId ss ++ encodeId tm) rest in
    rewrite ahead stmts (encodeId tm) rest in
    rewrite decodeIdLaw tm rest in Refl))

public export
wireFnBodyRoundtrip : (fg : FnGraph) -> Either WireError (Reads Wire.encodeFnBody Wire.decodeFnBody fg)
wireFnBodyRoundtrip (MkFnGraph fn nm rt root nds rgs) = do
  name <- wireStringRoundtrip nm
  ty <- wireTyRoundtrip rt
  nodes <- wireListRoundtrip wireNodeRoundtrip nds
  regions <- wireListRoundtrip wireRegionRoundtrip rgs
  Right (Back (\rest =>
    rewrite ahead (ident fn) (encodeString nm ++ encodeTy rt ++ encodeId root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest in
    rewrite ahead name (encodeTy rt ++ encodeId root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest in
    rewrite ahead ty (encodeId root ++ encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest in
    rewrite ahead (ident root) (encodeList encodeNode nds ++ encodeList encodeRegion rgs) rest in
    rewrite ahead nodes (encodeList encodeRegion rgs) rest in
    rewrite back regions rest in Refl))

rootReads : (roots : List1 FnId) -> Either WireError (Reads Wire.encodeRoots Wire.decodeRoots roots)
rootReads (x ::: xs) = do
  more <- wireListRoundtrip idReads xs
  Right (Back (\rest =>
    rewrite ahead (ident x) (encodeList encodeId xs) rest in rewrite back more rest in Refl))

0 moduleReads : {0 sums : _} -> {0 closures : _} ->
                (roots : List1 FnId) -> (rows : List Bits8) -> (fns : List FnGraph) ->
                Reads Wire.encodeRoots Wire.decodeRoots roots ->
                Reads (encodeList Wire.encodeSumDecl) (decodeList Wire.decodeSumDecl) sums ->
                Reads (encodeList Wire.encodeClosSig) (decodeList Wire.decodeClosSig) closures ->
                addresses roots (length fns) fns = Right () ->
                decodeListElems Wire.decodeFnBody (length fns) rows = Right (fns, []) ->
                decodeModule (Wire.uirModMagic ++ Wire.encodeRoots roots ++ encodeList Wire.encodeSumDecl sums ++ encodeList Wire.encodeClosSig closures
                              ++ encodeNat (length fns) ++ rows) = Right (MkUIRModule roots (boundAt (length fns)) sums closures fns)
moduleReads {sums} {closures} roots rows fns first products families valid read =
  rewrite back first (encodeList Wire.encodeSumDecl sums ++ encodeList Wire.encodeClosSig closures ++ encodeNat (length fns) ++ rows) in
  rewrite back products (encodeList Wire.encodeClosSig closures ++ encodeNat (length fns) ++ rows) in
  rewrite back families (encodeNat (length fns) ++ rows) in
  rewrite decodeNatLaw (length fns) rows in
  rewrite read in rewrite valid in Refl

public export
wireModuleRoundtrip : (m : UIRModule) -> Either WireError (Proven (decodeModule (encodeModule m) = Right m))
wireModuleRoundtrip (MkUIRModule roots next sums closures fns) with (addresses roots (length fns) fns) proof valid
  _ | Left err = Left err
  _ | Right () = do
    first <- rootReads roots
    products <- wireListRoundtrip (wirePairRoundtrip natReads (wireListRoundtrip (wireListRoundtrip wireTyRoundtrip))) sums
    families <- wireListRoundtrip wireClosSigRoundtrip closures
    Because rows <- wireListElemsRoundtrip wireFnBodyRoundtrip fns
    size <- case decNat (length fns) next.size of
              Yes eq => Right (Because eq)
              No _   => Left (ErrUnwritableFunction (idAt (length fns)))
    let Because sizeEq = size
    Right (Because (trans
      (moduleReads roots _ fns first products families valid
        (replace {p = \bs => decodeListElems Wire.decodeFnBody (length fns) bs = Right (fns, [])} (appendNilRightNeutral _) (rows [])))
      (cong (\end => Right (MkUIRModule roots end sums closures fns)) (trans (cong boundAt sizeEq) (boundAtSize next)))))

-- Converse canonicality: whatever a decoder answers is written back as the bytes it took

0 answered : Yields p m -> m = Right x -> p x
answered (Gave ok) Refl = ok

0 join : (as : List Bits8) -> {0 mid : List Bits8} -> as ++ mid = bs -> cs ++ rest = mid -> (as ++ cs) ++ rest = bs
join as first Refl = trans (sym (appendAssociative as cs rest)) first

0 tagged : {0 mid, tail : List Bits8} -> b :: mid = bs -> tail = mid -> b :: tail = bs
tagged first Refl = first

public export
0 decodeByteCanon : Canonical Wire.encodeByte Wire.decodeByte
decodeByteCanon []       = Failed
decodeByteCanon (_ :: _) = Gave Refl

public export
0 decodeBoolCanon : Canonical Wire.encodeBool Wire.decodeBool
decodeBoolCanon [] = Failed
decodeBoolCanon (b :: bs) with (decEq b 0)
  _ | Yes eq = Gave (cong (:: bs) (sym eq))
  _ | No _ with (decEq b 1)
    _ | Yes eq = Gave (cong (:: bs) (sym eq))
    _ | No _   = Failed

public export
0 decodeTagCanon :
  {0 k : TagKind} -> {code : a -> Bits8} -> {fromCode : Bits8 -> Maybe a} ->
  (0 canon : (b : Bits8) -> (x : a) -> fromCode b = Just x -> code x = b) ->
  Canonical (\x => [code x]) (decodeTag k fromCode)
decodeTagCanon _ [] = Failed
decodeTagCanon canon (b :: bs) with (fromCode b) proof hit
  _ | Nothing = Failed
  _ | Just x  = Gave (cong (:: bs) (canon b x hit))

public export
0 decodeOpCanon : Canonical (\o => [opCode o]) (Wire.decodeTag TagOp UOp.Op.opFromCode)
decodeOpCanon = decodeTagCanon opFromCodeCanon

public export
0 decodePairCanon : {encA : a -> List Bits8} -> Canonical encA decA -> Canonical encB decB ->
                    Canonical (encodePair encA encB) (decodePair decA decB)
decodePairCanon canonA canonB bs =
  andThen (canonA bs) $ \(x, r1), ex =>
  andThen (canonB r1) $ \(y, _), ey => Gave $ join (encA x) ex ey

public export
0 decodeMaybeCanon : {enc : a -> List Bits8} -> Canonical enc dec -> Canonical (encodeMaybe enc) (decodeMaybe dec)
decodeMaybeCanon _ [] = Failed
decodeMaybeCanon canon (b :: bs) with (decEq b 0)
  _ | Yes eq = Gave (cong (:: bs) (sym eq))
  _ | No _ with (decEq b 1)
    _ | Yes eq = andThen (canon bs) $ \(_, _), ex => Gave $ cons (sym eq) ex
    _ | No _   = Failed

WroteAll : (a -> List Bits8) -> Nat -> List Bits8 -> (List a, List Bits8) -> Type
WroteAll enc n bs (xs, rest) = (length xs = n, encodeListElems enc xs ++ rest = bs)

0 decodeListElemsCanon : {enc : a -> List Bits8} -> Canonical enc dec ->
                         (n : _) -> (bs : List Bits8) -> Yields (WroteAll enc n bs) (decodeListElems dec n bs)
decodeListElemsCanon _ Z _ = Gave (Refl, Refl)
decodeListElemsCanon canon (S k) bs =
  andThen (canon bs) $ \(x, r1), ex =>
  andThen (decodeListElemsCanon canon k r1) $ \(_, _), (len, exs) => Gave (cong S len, join (enc x) ex exs)

public export
0 decodeListCanon : {enc : a -> List Bits8} -> Canonical enc dec -> Canonical (encodeList enc) (decodeList dec)
decodeListCanon canon bs =
  andThen (decodeNatCanon bs) $ \(n, r1), en =>
  implies (decodeListElemsCanon canon n r1) $ \(_, _), (len, exs) => rewrite len in join (encodeNat n) en exs

public export
0 decodeStringCanon : Canonical Wire.encodeString Wire.decodeString
decodeStringCanon bs = readAsCanon encodeString _ bs

WroteTy : List Bits8 -> (Ty, Subset (List Bits8) p) -> Type
WroteTy bs (t, Element r _) = encodeTyOnto t r = bs

WroteTys : Nat -> List Bits8 -> (List Ty, Subset (List Bits8) p) -> Type
WroteTys n bs (ts, Element r _) = (length ts = n, encodeTyElemsOnto ts r = bs)

mutual
  0 decodeTyAccCanon : (bs : List Bits8) -> (acc : SizeAccessible bs) -> Yields (WroteTy bs) (decodeTyAcc bs acc)
  decodeTyAccCanon [] _ = Failed
  decodeTyAccCanon (tag :: rest) (Access rec) with (tyTagFromCode tag) proof hit
    _ | Nothing = Failed
    _ | Just TyTUnit     = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTUnit hit))
    _ | Just TyTBool     = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTBool hit))
    _ | Just TyTF64      = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTF64 hit))
    _ | Just TyTChar     = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTChar hit))
    _ | Just TyTBig      = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTBig hit))
    _ | Just TyTStr      = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTStr hit))
    _ | Just TyTBuilder  = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTBuilder hit))
    _ | Just TyTBuffer   = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTBuffer hit))
    _ | Just TyTReuseTok = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTReuseTok hit))
    _ | Just TyTF32      = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTF32 hit))
    _ | Just TyTF16      = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTF16 hit))
    _ | Just TyTBF16     = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTBF16 hit))
    _ | Just TyTF8E4M3   = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTF8E4M3 hit))
    _ | Just TyTF8E5M2   = Gave (cong (:: rest) (tyTagFromCodeCanon tag TyTF8E5M2 hit))
    _ | Just TyTInt with (rest)
      _ | [] = Failed
      _ | b1 :: r1 with (widthFromCode b1) proof hw
        _ | Nothing = Failed
        _ | Just w with (r1)
          _ | [] = Failed
          _ | b2 :: r2 with (signedFromCode b2) proof hs
            _ | Nothing = Failed
            _ | Just s = Gave $
              rewrite tyTagFromCodeCanon tag TyTInt hit in
              rewrite widthFromCodeCanon b1 w hw in
              rewrite signedFromCodeCanon b2 s hs in Refl
    _ | Just TyTPacked4 with (rest)
      _ | [] = Failed
      _ | b1 :: r1 with (packed4Decode b1) proof hk
        _ | Nothing = Failed
        _ | Just k = Gave (cong2 (\t, p => t :: p :: r1) (tyTagFromCodeCanon tag TyTPacked4 hit) (packed4FromCodeCanon b1 k hk))
    _ | Just TyTProd =
      andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(n, Element r1 q), en =>
      andThen (decodeTyListAccCanon n r1 (rec r1 (LTESucc q))) $ \(ts, Element r2 _), (len, ets) =>
      Gave $ cons (tyTagFromCodeCanon tag TyTProd hit) (trans (cong (\k => encodeNat k ++ encodeTyElemsOnto ts r2) len) (trans (cong (encodeNat n ++) ets) en))
    _ | Just TyTSum =
      andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(_, Element _ _), en =>
      Gave $ cons (tyTagFromCodeCanon tag TyTSum hit) en
    _ | Just TyTClosure =
      andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(_, Element _ _), en =>
      Gave $ cons (tyTagFromCodeCanon tag TyTClosure hit) en
    _ | Just TyTArray =
      andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(n, Element r1 q), en =>
      andThen (decodeTyAccCanon r1 (rec r1 (LTESucc q))) $ \(_, Element _ _), et =>
      Gave $ cons (tyTagFromCodeCanon tag TyTArray hit) (trans (cong (encodeNat n ++) et) en)
    _ | Just TyTLArray =
      andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(n, Element r1 q), en =>
      andThen (decodeTyAccCanon r1 (rec r1 (LTESucc q))) $ \(_, Element _ _), et =>
      Gave $ cons (tyTagFromCodeCanon tag TyTLArray hit) (trans (cong (encodeNat n ++) et) en)
    _ | Just TyTVec =
      andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(n, Element r1 q), en =>
      andThen (decodeTyAccCanon r1 (rec r1 (LTESucc q))) $ \(_, Element _ _), et =>
      Gave $ cons (tyTagFromCodeCanon tag TyTVec hit) (trans (cong (encodeNat n ++) et) en)
    _ | Just TyTIORef =
      andThen (decodeTyAccCanon rest (rec rest (LTESucc reflexive))) $ \(_, Element _ _), et =>
      Gave $ cons (tyTagFromCodeCanon tag TyTIORef hit) et
    _ | Just TyTIOArray =
      andThen (decodeTyAccCanon rest (rec rest (LTESucc reflexive))) $ \(_, Element _ _), et =>
      Gave $ cons (tyTagFromCodeCanon tag TyTIOArray hit) et
    _ | Just TyTMemo =
      andThen (decodeTyAccCanon rest (rec rest (LTESucc reflexive))) $ \(_, Element _ _), et =>
      Gave $ cons (tyTagFromCodeCanon tag TyTMemo hit) et
    _ | Just TyTHolePtr =
      andThen (decodeTyAccCanon rest (rec rest (LTESucc reflexive))) $ \(_, Element _ _), et =>
      Gave $ cons (tyTagFromCodeCanon tag TyTHolePtr hit) et
    _ | Just TyTFin =
      andThen (boundedCanon (decodeBits64LE rest) (decodeBits64LECanon rest)) $ \(_, Element _ _), en =>
      Gave $ cons (tyTagFromCodeCanon tag TyTFin hit) en

  0 decodeTyListAccCanon : (n : _) -> (bs : List Bits8) -> (acc : SizeAccessible bs) ->
                           Yields (WroteTys n bs) (decodeTyListAcc n bs acc)
  decodeTyListAccCanon Z _ _ = Gave (Refl, Refl)
  decodeTyListAccCanon (S n) bs acc@(Access rec) =
    andThen (decodeTyAccCanon bs acc) $ \(t, Element r1 p1), et =>
    andThen (decodeTyListAccCanon n r1 (rec r1 p1)) $ \(_, Element _ _), (len, ets) =>
    Gave (cong S len, trans (cong (encodeTyOnto t) ets) et)

public export
0 decodeTyCanon : Canonical Wire.encodeTy Wire.decodeTy
decodeTyCanon bs =
  andThen (decodeTyAccCanon bs (sizeAccessible bs)) $ \(t, Element r _), et => Gave $ trans (encodeTyOntoApp t r) et

public export
0 decodeLocCanon : Canonical Wire.encodeLoc Wire.decodeLoc
decodeLocCanon bs =
  andThen (decodeStringCanon bs) $ \(file, r1), ef =>
  andThen (decodeNatCanon r1) $ \(line, r2), el =>
  andThen (decodeNatCanon r2) $ \(_, _), ec => Gave $ join (encodeString file) ef (join (encodeNat line) el ec)

WroteConst : List Bits8 -> (ConstVal, List Bits8) -> Type
WroteConst bs (c, rest) = (CanonConst c, encodeConst c ++ rest = bs)

0 checkedCanon : (w : Width) -> (s : Signedness) -> (n : Integer) -> (rest : List Bits8) ->
                 (bits : Dec (n = maskBits w n)) ->
                 constTagCode CTBits :: widthCode w :: signedCode s :: encodeInteger n ++ rest = bs ->
                 Yields (WroteConst bs) (checkCanonBitsDec w s n rest bits)
checkedCanon w s n rest (Yes eq) all = Gave (sym eq, rewrite sym eq in all)
checkedCanon _ _ _ _    (No _)   _   = Failed

0 checkedFinCanon : (b, v : Bits64) -> (rest : List Bits8) -> (ok : BoolDec (canonFin b v)) ->
                    constTagCode CTFin :: ((encodeBits64LE b ++ encodeBits64LE v) ++ rest) = bs ->
                    Yields (WroteConst bs) (checkCanonFin b v rest ok)
checkedFinCanon _ _ _ (IsTrue p)  all = Gave (p, all)
checkedFinCanon _ _ _ (IsFalse _) _   = Failed

public export
0 decodeConstCanon : (bs : List Bits8) -> Yields (WroteConst bs) (decodeConst bs)
decodeConstCanon bs = andThen (decodeTagCanon constTagFromCodeCanon bs) $ \(tag, r0), e0 => case tag of
  CTUnit => Gave ((), e0)
  CTBool => andThen (decodeBoolCanon r0) $ \(_, _), e => Gave ((), tagged e0 e)
  CTBits =>
    andThen (decodeTagCanon widthFromCodeCanon r0) $ \(w, r1), ew =>
    andThen (decodeTagCanon signedFromCodeCanon r1) $ \(s, r2), es =>
    andThen (decodeIntegerCanon r2) $ \(n, r3), en =>
    checkedCanon w s n r3 _ (tagged e0 (tagged ew (tagged es en)))
  CTF64  => andThen (decodeBits64LECanon r0) $ \(_, _), e => Gave ((), tagged e0 e)
  CTChar => andThen (decodeCharCanon r0) $ \(_, _), e => Gave ((), tagged e0 e)
  CTBig  => andThen (decodeIntegerCanon r0) $ \(_, _), e => Gave ((), tagged e0 e)
  CTStr  => andThen (decodeStringCanon r0) $ \(_, _), e => Gave ((), tagged e0 e)
  CTAtom =>
    andThen (decodeNatCanon r0) $ \(s, r1), es =>
    andThen (decodeNatCanon r1) $ \(_, _), ec => Gave ((), tagged e0 (join (encodeNat s) es ec))
  CTFin  =>
    andThen (decodeBits64LECanon r0) $ \(b, r1), eb =>
    andThen (decodeBits64LECanon r1) $ \(v, r2), ev =>
    checkedFinCanon b v r2 _ (tagged e0 (join (encodeBits64LE b) eb ev))

public export
0 decodeHoleKindCanon : Canonical Wire.encodeHoleKind Wire.decodeHoleKind
decodeHoleKindCanon [] = Failed
decodeHoleKindCanon (b :: bs) with (decEq b 0)
  _ | Yes eq = Gave (cong (:: bs) (sym eq))
  _ | No _ with (decEq b 1)
    _ | Yes eq = andThen (decodeNatCanon bs) $ \(_, _), ei => Gave $ cons (sym eq) ei
    _ | No _ with (decEq b 2)
      _ | Yes eq = Gave (cong (:: bs) (sym eq))
      _ | No _ with (decEq b 3)
        _ | Yes eq = Gave (cong (:: bs) (sym eq))
        _ | No _   = Failed

0 openFormationCanon : (m : Bits64) -> (rest : List Bits8) -> encodeBits64LE m ++ rest = bs ->
                       Yields (Wrote Wire.encodeFormation (2 :: bs)) (openFormation m rest)
openFormationCanon m rest em with (m == 0)
  _ | True  = Failed
  _ | False = Gave (cong (2 ::) em)

public export
0 decodeFormationCanon : Canonical Wire.encodeFormation Wire.decodeFormation
decodeFormationCanon [] = Failed
decodeFormationCanon (b :: bs) with (decEq b 0)
  _ | Yes eq = Gave (cong (:: bs) (sym eq))
  _ | No _ with (decEq b 1)
    _ | Yes eq = Gave (cong (:: bs) (sym eq))
    _ | No _ with (decEq b 2)
      _ | Yes eq = rewrite eq in andThen (decodeBits64LECanon bs) $ \(m, r1), em => openFormationCanon m r1 em
      _ | No _   = Failed

public export
0 decodeReusePlanCanon : Canonical Wire.encodeReusePlan Wire.decodeReusePlan
decodeReusePlanCanon [] = Failed
decodeReusePlanCanon (b :: bs) with (decEq b 0)
  _ | Yes eq = andThen (decodeBits64LECanon bs) $ \(_, _), em => Gave $ cons (sym eq) em
  _ | No _ with (decEq b 1)
    _ | Yes eq = Gave (cong (:: bs) (sym eq))
    _ | No _ with (decEq b 2)
      _ | Yes eq = andThen (decodeBits64LECanon bs) $ \(_, _), em => Gave $ cons (sym eq) em
      _ | No _ with (decEq b 3)
        _ | Yes eq =
          andThen (decodeBits64LECanon bs) $ \(k, r1), ek =>
          andThen (decodeBits64LECanon r1) $ \(_, _), eh => Gave $ cons (sym eq) (join (encodeBits64LE k) ek eh)
        _ | No _ with (decEq b 4)
          _ | No _ = Failed
          _ | Yes eq =
            andThen (decodeBits64LECanon bs) $ \(k, r1), ek =>
            andThen (decodeBits64LECanon r1) $ \(_, _), eh => Gave $ cons (sym eq) (join (encodeBits64LE k) ek eh)

0 scalarStepFields : (ac : AcOp) -> (t : Ty) -> (step : ScalarStep) ->
                     scalarStep ac t = Just step -> (step.operation = ac, step.stateTy = t)
scalarStepFields ac t step prf with (decideReduceTyping ac t)
  _ | Nothing = absurd prf
  _ | Just ok = case prf of Refl => (Refl, Refl)

public export
WroteFields : Op -> List Bits8 -> (Instruction, List Bits8) -> Type
WroteFields op bs (ins, rest) = (instructionOp ins = op, CanonInstr ins, encodeFields ins ++ rest = bs)

public export
0 decodeFieldsCanon : (op : Op) -> (bs : List Bits8) ->
                      Yields (WroteFields op bs) (decodeFields op bs)
decodeFieldsCanon OpWhere      _ = Gave (Refl, (), Refl)
decodeFieldsCanon OpTag        _ = Gave (Refl, (), Refl)
decodeFieldsCanon OpApply      _ = Gave (Refl, (), Refl)
decodeFieldsCanon OpArrayIndex _ = Gave (Refl, (), Refl)
decodeFieldsCanon OpDup        _ = Gave (Refl, (), Refl)
decodeFieldsCanon OpIsUnique   _ = Gave (Refl, (), Refl)
decodeFieldsCanon OpReturn     _ = Gave (Refl, (), Refl)
decodeFieldsCanon OpLoad       _ = Gave (Refl, (), Refl)
decodeFieldsCanon OpStore      _ = Gave (Refl, (), Refl)
decodeFieldsCanon OpReset [] = Failed
decodeFieldsCanon OpReset (tag :: r0) with (decEq tag 0)
  _ | Yes eq = Gave (Refl, (), cong (:: r0) (sym eq))
  _ | No _ with (decEq tag 1)
    _ | No _ = Failed
    _ | Yes eq =
      andThen (decodeNatCanon r0) $ \(s, r1), es =>
      andThen (decodeNatCanon r1) $ \(_, _), ec => Gave (Refl, (), cons (sym eq) (join (encodeNat s) es ec))
decodeFieldsCanon OpConst bs = andThen (decodeConstCanon bs) $ \(_, _), (ok, e) => Gave (Refl, ok, e)
decodeFieldsCanon OpAlu bs with (decodeAluOp bs) proof hA
  _ | Left _ = Failed
  _ | Right (a, r1) = Gave (Refl, (), decodeAluOpCanon bs a r1 hA)
decodeFieldsCanon OpCast bs = andThen (decodeTagCanon castOpFromCodeCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpGuard bs =
  andThen (decodeTagCanon guardKindFromCodeCanon bs) $ \(_, r1), eg =>
  andThen (decodeTagCanon crashCauseFromCodeCanon r1) $ \(_, r2), ec =>
  andThen (decodeLocCanon r2) $ \(_, _), el => Gave (Refl, (), tagged eg (tagged ec el))
decodeFieldsCanon OpCrash bs =
  andThen (decodeTagCanon crashCauseFromCodeCanon bs) $ \(_, r1), ec =>
  andThen (decodeLocCanon r1) $ \(_, _), el => Gave (Refl, (), tagged ec el)
decodeFieldsCanon OpCall bs = andThen (decodeIdCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpTailCall bs = andThen (decodeIdCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpExtCall [] = Failed
decodeFieldsCanon OpExtCall (tag :: r1) with (decEq tag 0)
  _ | Yes eq = andThen (decodeStringCanon r1) $ \(_, _), ek => Gave (Refl, (), cons (sym eq) ek)
  _ | No _ with (decEq tag 1)
    _ | No _ = Failed
    _ | Yes eq = andThen (decodeTagCanon symFromCodeCanon r1) $ \(_, _), es => Gave (Refl, (), cons (sym eq) es)
decodeFieldsCanon OpJump bs = andThen (decodeIdCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpSwitch bs =
  andThen (decodeListCanon (decodePairCanon decodeIntegerCanon decodeIdCanon) bs) $ \(arms, r1), ea =>
  andThen (decodeIdCanon r1) $ \(_, _), ed =>
  Gave (Refl, (), join (encodeList (encodePair encodeInteger encodeId) arms) ea ed)
decodeFieldsCanon OpCon bs =
  andThen (decodeNatCanon bs) $ \(s, r1), es =>
  andThen (decodeNatCanon r1) $ \(c, r2), ec =>
  andThen (decodeFormationCanon r2) $ \(_, _), em => Gave (Refl, (), join (encodeNat s) es (join (encodeNat c) ec em))
decodeFieldsCanon OpField bs =
  andThen (decodeNatCanon bs) $ \(s, r1), es =>
  andThen (decodeNatCanon r1) $ \(c, r2), ec =>
  andThen (decodeNatCanon r2) $ \(_, _), ef => Gave (Refl, (), join (encodeNat s) es (join (encodeNat c) ec ef))
decodeFieldsCanon OpLambda bs =
  andThen (decodeNatCanon bs) $ \(c, r1), ec =>
  andThen (decodeIdCanon r1) $ \(_, _), er => Gave (Refl, (), join (encodeNat c) ec er)
decodeFieldsCanon OpMemoDelay bs =
  andThen (decodeBoolCanon bs) $ \(b, r1), eb =>
  andThen (decodeIdCanon r1) $ \(_, _), er => Gave (Refl, (), join (encodeBool b) eb er)
decodeFieldsCanon OpMemoForce bs = andThen (decodeLocCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpArrayBuild bs =
  andThen (decodeNatCanon bs) $ \(rk, r1), ek =>
  andThen (decodeIdCanon r1) $ \(_, _), er => Gave (Refl, (), join (encodeNat rk) ek er)
decodeFieldsCanon OpArrayView bs = andThen (decodeNatCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpRange bs =
  andThen (decodeTagCanon axisKindFromCodeCanon bs) $ \(_, r1), ea =>
  andThen (decodeIdCanon r1) $ \(_, _), er => Gave (Refl, (), tagged ea er)
decodeFieldsCanon OpReduce bs with (decodeTag TagAcOp acOpFromCode bs) proof hAc
  _ | Left _ = Failed
  _ | Right (ac, r1) with (decodeTag TagFpContract fpFromCode r1) proof hFp
    _ | Left _ = Failed
    _ | Right (fp, more) with (decodeTy more) proof hTy
      _ | Left _ = Failed
      _ | Right (t, tail) with (decodeId {space = Regions} tail) proof hR
        _ | Left _ = Failed
        _ | Right (r, r2) with (scalarStep ac t) proof hSt
          _ | Nothing = Failed
          _ | Just step =
            let (opEq, tyEq) = scalarStepFields ac t step hSt
            in Gave (Refl, (),
                rewrite opEq in
                rewrite tyEq in
                tagged (answered (decodeTagCanon acOpFromCodeCanon bs) hAc) $
                tagged (answered (decodeTagCanon fpFromCodeCanon r1) hFp) $
                join (encodeTy t) (answered (decodeTyCanon more) hTy) (answered (decodeIdCanon tail) hR))
decodeFieldsCanon OpAlloc bs = andThen (decodeTagCanon allocKindFromCodeCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpArrayUpdate bs = andThen (decodeIdCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpDrop bs = andThen (decodeTagCanon dropKindFromCodeCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpReuse bs =
  andThen (decodeNatCanon bs) $ \(s, r1), es =>
  andThen (decodeNatCanon r1) $ \(c, r2), ec =>
  andThen (decodeReusePlanCanon r2) $ \(_, _), em => Gave (Refl, (), join (encodeNat s) es (join (encodeNat c) ec em))
decodeFieldsCanon OpHole bs = andThen (decodeHoleKindCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpFrameOp bs =
  andThen (decodeTagCanon frameKindFromCodeCanon bs) $ \(_, r1), ef =>
  andThen (decodeNatCanon r1) $ \(_, _), en => Gave (Refl, (), tagged ef en)
decodeFieldsCanon OpSync bs = andThen (decodeTagCanon syncFromCodeCanon bs) $ \(_, _), e => Gave (Refl, (), e)
decodeFieldsCanon OpExchange bs =
  andThen (decodeTagCanon memScopeFromCodeCanon bs) $ \(_, r1), es =>
  andThen (decodeTagCanon cacheHintFromCodeCanon r1) $ \(_, _), ec => Gave (Refl, (), tagged es ec)
decodeFieldsCanon OpShuffle bs = andThen (decodeTagCanon shuffleModeFromCodeCanon bs) $ \(_, _), e => Gave (Refl, (), e)

public export
0 decodeParameterCanon : Canonical Wire.encodeParameter Wire.decodeParameter
decodeParameterCanon bs =
  andThen (decodeTyCanon bs) $ \(ty, r1), et =>
  andThen (decodeTagCanon ownershipFromCodeCanon r1) $ \(_, _), em => Gave $ join (encodeTy ty) et em

public export
0 decodeClosSigCanon : Canonical Wire.encodeClosSig Wire.decodeClosSig
decodeClosSigCanon bs =
  andThen (decodeListCanon decodeParameterCanon bs) $ \(ps, r1), eps =>
  andThen (decodeTyCanon r1) $ \(_, _), et => Gave $ join (encodeList encodeParameter ps) eps et

public export
0 decodeBlockArgCanon : Canonical Wire.encodeBlockArg Wire.decodeBlockArg
decodeBlockArgCanon bs =
  andThen (decodeIdCanon bs) $ \(arg, r1), ea =>
  andThen (decodeParameterCanon r1) $ \((_, _), _), ep => Gave $ join (encodeId arg) ea ep

public export
0 decodeRegionCanon : Canonical Wire.encodeRegion Wire.decodeRegion
decodeRegionCanon bs =
  andThen (decodeIdCanon bs) $ \(rid, r1), e1 =>
  andThen (decodeMaybeCanon decodeIdCanon r1) $ \(par, r2), e2 =>
  andThen (decodeTagCanon rgnKindFromCodeCanon r2) $ \(_, r3), e3 =>
  andThen (decodeListCanon decodeBlockArgCanon r3) $ \(args, r4), e4 =>
  andThen (decodeListCanon (decodePairCanon decodeNatCanon decodeIdCanon) r4) $ \(decls, r5), e5 =>
  andThen (decodeListCanon decodeIdCanon r5) $ \(ss, r6), e6 =>
  andThen (decodeIdCanon r6) $ \(_, _), e7 =>
  Gave $ join (encodeId rid) e1 $ join (encodeMaybe encodeId par) e2 $ tagged e3 $
  join (encodeList encodeBlockArg args) e4 $ join (encodeList (encodePair encodeNat encodeId) decls) e5 $
  join (encodeList encodeId ss) e6 e7

0 readNodeFields : (nid : UOpId) -> (ty : Ty) -> (hm : RegionId) -> (srcs : List UOpId) -> (ins : Instruction) ->
                   (nd : UOpNode) -> readNode nid ty hm srcs ins = Right nd ->
                   (nd.nodeId = nid, nd.home = hm, nd.src = srcs, nd.instr = ins, nd.ty = pick ty (intrinsicResult ins))
readNodeFields nid ty hm srcs ins nd eq with (arityOf (operandCount ins) srcs)
  _ | No _  = absurd eq
  _ | Yes _ = case eq of Refl => (Refl, Refl, Refl, Refl, Refl)

0 decodeResultWrite : (ins : Instruction) -> (t : Ty) -> (bs : List Bits8) -> (nd : UOpNode) ->
                      (0 eIns : nd.instr = ins) -> (pair : (Ty, List Bits8)) ->
                      (0 hRes : decodeResult (intrinsicResult ins) bs = Right pair) ->
                      (0 eTy : nd.ty = pick (fst pair) (intrinsicResult ins)) ->
                      Wire.encodeResult nd ++ snd pair = bs
decodeResultWrite ins _ bs nd eIns (t, r) hRes eTy with (intrinsicResult ins) proof hInt
  _ | Just _ = rewrite eIns in rewrite hInt in case hRes of Refl => Refl
  _ | Nothing =
    let ok = answered (decodeTyCanon bs) hRes
    in rewrite eIns in rewrite hInt in rewrite eTy in ok

0 flatNode : (x, y, z, w, r : List Bits8) -> (x ++ (y ++ (z ++ w))) ++ r = (x ++ y) ++ (z ++ (w ++ r))
flatNode x y z w r =
  trans (sym (appendAssociative x (y ++ (z ++ w)) r)) $
  trans (cong (x ++) (sym (appendAssociative y (z ++ w) r))) $
  trans (cong (x ++) (cong (y ++) (sym (appendAssociative z w r)))) $
  appendAssociative x y (z ++ (w ++ r))

0 finishNodeCanon : {0 bs : List Bits8} -> (nid : UOpId) -> (op : Op) -> (hm : RegionId) -> (srcs : List UOpId) ->
                    (r4 : List Bits8) -> (pair : (Instruction, List Bits8)) ->
                    (0 okFields : WroteFields op r4 pair) ->
                    (0 prefixEq : encodeId {space = Definitions} nid ++ (opCode op :: ((encodeId {space = Regions} hm ++ encodeList (encodeId {space = Definitions}) srcs) ++ r4)) = bs) ->
                    Yields (Wrote Wire.encodeNode bs) (finishNode nid hm srcs pair)
finishNodeCanon nid op hm srcs r4 (ins, r5) (opEq, _, ef) prefixEq with (decodeResult (intrinsicResult ins) r5) proof hRes
  _ | Left _ = Failed
  _ | Right (ty, r6) with (readNode nid ty hm srcs ins) proof hRead
    _ | Left _ = Failed
    _ | Right nd =
      let (eId, eHm, eSrc, eIns, eTy) = readNodeFields nid ty hm srcs ins nd hRead
          resEq = decodeResultWrite ins TUnit r5 nd eIns (ty, r6) hRes eTy
          bodyEq = the (Wire.encodeFields ins ++ (Wire.encodeResult nd ++ r6) = r4)
                       (trans (cong (Wire.encodeFields ins ++) resEq) ef)
          inner = trans (flatNode (encodeId {space = Regions} hm) (encodeList (encodeId {space = Definitions}) srcs) (Wire.encodeFields ins) (Wire.encodeResult nd) r6)
                        (cong ((encodeId {space = Regions} hm ++ encodeList (encodeId {space = Definitions}) srcs) ++) bodyEq)
          reassoc = trans (sym (appendAssociative (encodeId {space = Definitions} nid) (opCode op :: (encodeId {space = Regions} hm ++ encodeList (encodeId {space = Definitions}) srcs ++ Wire.encodeFields ins ++ Wire.encodeResult nd)) r6))
                          (cong (encodeId {space = Definitions} nid ++) (cong (opCode op ::) inner))
      in Gave $
           let 0 res = the (Wire.encodeNode nd ++ r6 =
                            (encodeId {space = Definitions} nid ++ (opCode op :: (encodeId {space = Regions} hm ++ encodeList (encodeId {space = Definitions}) srcs ++ Wire.encodeFields ins ++ Wire.encodeResult nd))) ++ r6) $
                       rewrite eId in rewrite eHm in rewrite eSrc in rewrite eIns in rewrite opEq in Refl
           in trans res (trans reassoc prefixEq)

public export
0 decodeNodeCanon : Canonical Wire.encodeNode Wire.decodeNode
decodeNodeCanon bs =
  andThen (decodeIdCanon bs) $ \(nid, r1), e1 =>
  andThen (decodeTagCanon opFromCodeCanon r1) $ \(op, r2), e2 =>
  andThen (decodeIdCanon r2) $ \(hm, r3), e3 =>
  andThen (decodeListCanon decodeIdCanon r3) $ \(srcs, r4), e4 =>
  andThen (decodeFieldsCanon op r4) $ \pair, okF =>
    finishNodeCanon nid op hm srcs r4 pair okF $
      trans (cong (encodeId {space = Definitions} nid ++) (tagged e2 (join (encodeId {space = Regions} hm) e3 e4))) e1

public export
0 decodeFnBodyCanon : Canonical Wire.encodeFnBody Wire.decodeFnBody
decodeFnBodyCanon bs =
  andThen (decodeIdCanon bs) $ \(fn, r1), e1 =>
  andThen (decodeStringCanon r1) $ \(nm, r2), e2 =>
  andThen (decodeTyCanon r2) $ \(rt, r3), e3 =>
  andThen (decodeIdCanon r3) $ \(root, r4), e4 =>
  andThen (decodeListCanon decodeNodeCanon r4) $ \(nds, r5), e5 =>
  andThen (decodeListCanon decodeRegionCanon r5) $ \(_, _), e6 =>
  Gave $ join (encodeId fn) e1 $ join (encodeString nm) e2 $ join (encodeTy rt) e3 $
  join (encodeId root) e4 $ join (encodeList encodeNode nds) e5 e6

public export
0 decodeSumDeclCanon : Canonical Wire.encodeSumDecl Wire.decodeSumDecl
decodeSumDeclCanon = decodePairCanon decodeNatCanon (decodeListCanon (decodeListCanon decodeTyCanon))

public export
0 decodeRootsCanon : Canonical Wire.encodeRoots Wire.decodeRoots
decodeRootsCanon bs =
  andThen (decodeIdCanon bs) $ \(first, more), e1 =>
  andThen (decodeListCanon decodeIdCanon more) $ \(_, _), e2 =>
  Gave (join (encodeId first) e1 e2)

||| Full-module converse canonicality: any byte stream accepted by `decodeModule`
||| equals `encodeModule m` byte-for-byte (including late bytes and trailing EOF).
public export
0 decodeModuleCanon : (bs : List Bits8) -> Yields (\m => Wire.encodeModule m = bs) (Wire.decodeModule bs)
decodeModuleCanon bs =
  andThen (readWirePrefixCanon (ErrBadMagic ContainerModule) Wire.uirModMagic bs) $ \rest, eMagic =>
  andThen (decodeRootsCanon rest) $ \(roots, r1), eRoots =>
  andThen (decodeListCanon decodeSumDeclCanon r1) $ \(sums, r2), eSums =>
  andThen (decodeListCanon decodeClosSigCanon r2) $ \(families, r3), eClos =>
  andThen (decodeNatCanon r3) $ \(count, r4), eCount =>
  andThen (decodeListElemsCanon decodeFnBodyCanon count r4) $ \(fns, trailing), (lenEq, eFns) =>
    case trailing of
      [] => andThen (toUnitYields (addresses roots count fns)) $ \(), _ =>
              Gave $
                let eFns0 = the (encodeListElems Wire.encodeFnBody fns = r4)
                                (trans (sym (appendNilRightNeutral (encodeListElems Wire.encodeFnBody fns))) eFns)
                    e4 = the (encodeNat (length fns) ++ encodeListElems Wire.encodeFnBody fns = r3)
                             (trans (cong (\k => encodeNat k ++ encodeListElems Wire.encodeFnBody fns) lenEq)
                                    (trans (cong (encodeNat count ++) eFns0) eCount))
                    e3 = the (encodeList Wire.encodeClosSig families ++ (encodeNat (length fns) ++ encodeListElems Wire.encodeFnBody fns) = r2)
                             (trans (cong (encodeList Wire.encodeClosSig families ++) e4) eClos)
                    e2 = the (encodeList Wire.encodeSumDecl sums ++ (encodeList Wire.encodeClosSig families ++ (encodeNat (length fns) ++ encodeListElems Wire.encodeFnBody fns)) = r1)
                             (trans (cong (encodeList Wire.encodeSumDecl sums ++) e3) eSums)
                    e1 = the (Wire.encodeRoots roots ++ (encodeList Wire.encodeSumDecl sums ++ (encodeList Wire.encodeClosSig families ++ (encodeNat (length fns) ++ encodeListElems Wire.encodeFnBody fns))) = rest)
                             (trans (cong (Wire.encodeRoots roots ++) e2) eRoots)
                in trans (cong (Wire.uirModMagic ++) e1) eMagic
      _ :: _ => Failed
  where
    toUnitYields : (x : Either WireError ()) -> Yields (const ()) x
    toUnitYields (Left _)   = Failed
    toUnitYields (Right ()) = Gave ()
