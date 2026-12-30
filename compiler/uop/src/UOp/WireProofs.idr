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
import Data.List.Elem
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
wireTagRoundtrip : {0 code : a -> Bits8} -> {0 fromCode : Bits8 -> Maybe a} -> {0 k : TagKind} ->
                   (0 rt : (x : a) -> fromCode (code x) = Just x) ->
                   (x : a) -> Either WireError (Reads (encodeTag code) (decodeTag k fromCode) x)
wireTagRoundtrip rt x = Right (Back (\_ => rewrite rt x in Refl))

public export
wireIsoRoundtrip : {to : b -> a} -> {0 from : a -> b} ->
                   {0 enc : a -> List Bits8} -> {0 dec : List Bits8 -> Either WireError (a, List Bits8)} ->
                   (0 inv : (x : b) -> from (to x) = x) ->
                   ((y : a) -> Either WireError (Reads enc dec y)) ->
                   (x : b) -> Either WireError (Reads (encodeIso to enc) (decodeIso from dec) x)
wireIsoRoundtrip inv law x = do
  hx <- law (to x)
  Right (Back (\rest => rewrite back hx rest in rewrite inv x in Refl))

boolReads : (b : Bool) -> Either WireError (Reads Wire.encodeBool Wire.decodeBool b)
boolReads False = Right (Back (\_ => Refl))
boolReads True  = Right (Back (\_ => Refl))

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
wireListElemsRoundtrip law xs = go xs (\p => p)
  where
    0 ListLaw : List a -> Type
    ListLaw ys = (rest : List Bits8) ->
                 decodeListElems dec (length ys) (encodeListElems enc ys ++ rest) = Right (ys, rest)

    go : (ys : List a) -> (0 k : ListLaw ys -> ListLaw xs) ->
         Either WireError (Proven (ListLaw xs))
    go [] k = Right (Because (k (\_ => Refl)))
    go (y :: ys) k = do
      hy <- law y
      go ys (\hRest => k (\rest => rewrite ahead hy (encodeListElems enc ys) rest in rewrite hRest rest in Refl))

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

0 wireNatBoundLaw : (n : Nat) -> (rest : List Bits8) ->
  (q : LTE (length rest) (length (encodeNat n ++ rest)) **
    decodeNatBound (encodeNat n ++ rest) = Right (n, Element rest q))
wireNatBoundLaw n rest = boundedLaw _ _ (decodeNatLaw n rest)

0 wireWordBoundLaw : (b : Bits64) -> (rest : List Bits8) -> decodeBits64LE (encodeBits64LE b ++ rest) = Right (b, rest) ->
  (q : LTE (length rest) (length (encodeBits64LE b ++ rest)) **
    decodeBits64LEBound (encodeBits64LE b ++ rest) = Right (b, Element rest q))
wireWordBoundLaw _ _ = boundedLaw _ _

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
  wireTyAccRoundtrip TUnit     = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBool     = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF64      = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TChar     = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBig      = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TStr      = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBuilder  = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBuffer   = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TReuseTok = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF32      = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF16      = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TBF16     = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF8E4M3   = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip TF8E5M2   = Right (Because (\_, (Access _) => (LTESucc reflexive ** Refl)))
  wireTyAccRoundtrip (TInt w s) = Right (Because (\_, (Access _) =>
    (transitive (LTESucc reflexive) (lteSuccRight (lteSuccLeft (LTESucc reflexive))) **
      rewrite widthCodeRoundtrip w in rewrite signedCodeRoundtrip s in Refl)))
  wireTyAccRoundtrip (TPacked4 k) = Right (Because (\_, (Access _) =>
    (lteSuccRight (LTESucc reflexive) ** rewrite packed4Law k in Refl)))
    where
      0 packed4Law : (x : Packed4Kind) -> packed4FromCode (packed4Code x) = Just x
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
    case decideBool (isValidFinBound b) of
      IsFalse _ => Left (ErrNonCanonicalFin b 0)
      IsTrue ok => Right (Because (\rest, (Access _) =>
        let (q ** eqB) = wireWordBoundLaw b rest (back word rest)
        in (LTESucc q ** rewrite eqB in rewrite ok in Refl)))
  wireTyAccRoundtrip (TProd ts) = do
    Because elems <- wireTyListAccRoundtrip ts
    Right (Because (\rest, (Access rec) =>
      let (q ** eqN) = wireNatBoundLaw (length ts) (encodeTyElemsOnto ts rest)
          (q2 ** eqL) = elems rest (rec (encodeTyElemsOnto ts rest) (LTESucc q))
      in (LTESucc (transitive q2 q) ** rewrite eqN in rewrite eqL in Refl)))
  wireTyAccRoundtrip (TArray n a)   = wireNatArgTyRoundtrip TArray   TyTArray   n a (\_, acc => case acc of Access _ => Refl) (\_ => Refl)
  wireTyAccRoundtrip (TLArray n a)  = wireNatArgTyRoundtrip TLArray  TyTLArray  n a (\_, acc => case acc of Access _ => Refl) (\_ => Refl)
  wireTyAccRoundtrip (TVec n a)     = wireNatArgTyRoundtrip TVec     TyTVec     n a (\_, acc => case acc of Access _ => Refl) (\_ => Refl)
  wireTyAccRoundtrip (TIORef a)     = wireUnaryTyRoundtrip  TIORef   TyTIORef   a   (\_, acc => case acc of Access _ => Refl) (\_ => Refl)
  wireTyAccRoundtrip (TIOArray a)   = wireUnaryTyRoundtrip  TIOArray TyTIOArray a   (\_, acc => case acc of Access _ => Refl) (\_ => Refl)
  wireTyAccRoundtrip (TMemo a)      = wireUnaryTyRoundtrip  TMemo    TyTMemo    a   (\_, acc => case acc of Access _ => Refl) (\_ => Refl)
  wireTyAccRoundtrip (THolePtr a)   = wireUnaryTyRoundtrip  THolePtr TyTHolePtr a   (\_, acc => case acc of Access _ => Refl) (\_ => Refl)

  wireNatArgTyRoundtrip : (mk : Nat -> Ty -> Ty) -> (tTag : TyTag) -> (n : _) -> (a : Ty) ->
                          (0 decOk : (rest : List Bits8) -> (0 acc : SizeAccessible (tyTagCode tTag :: (encodeNat n ++ encodeTyOnto a rest))) ->
                                     decodeTyAcc (tyTagCode tTag :: (encodeNat n ++ encodeTyOnto a rest)) acc =
                                     decodeNatArgTy mk (tyTagCode tTag) (encodeNat n ++ encodeTyOnto a rest) acc) ->
                          (0 encOk : (rest : List Bits8) -> encodeTyOnto (mk n a) rest = tyTagCode tTag :: (encodeNat n ++ encodeTyOnto a rest)) ->
                          Either WireError (Proven (TyReads (mk n a)))
  wireNatArgTyRoundtrip mk tTag n a decOk encOk = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest => rewrite encOk rest in \acc => case acc of
      Access rec =>
        let (q ** eqN) = wireNatBoundLaw n (encodeTyOnto a rest)
            (p2 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc q))
        in (transitive p2 (lteSuccRight q) ** rewrite decOk rest (Access rec) in rewrite eqN in rewrite eqA in Refl)))

  wireUnaryTyRoundtrip : (mk : Ty -> Ty) -> (tTag : TyTag) -> (a : Ty) ->
                         (0 decOk : (rest : List Bits8) -> (0 acc : SizeAccessible (tyTagCode tTag :: encodeTyOnto a rest)) ->
                                    decodeTyAcc (tyTagCode tTag :: encodeTyOnto a rest) acc =
                                    decodeUnaryTy mk (tyTagCode tTag) (encodeTyOnto a rest) acc) ->
                         (0 encOk : (rest : List Bits8) -> encodeTyOnto (mk a) rest = tyTagCode tTag :: encodeTyOnto a rest) ->
                         Either WireError (Proven (TyReads (mk a)))
  wireUnaryTyRoundtrip mk tTag a decOk encOk = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest => rewrite encOk rest in \acc => case acc of
      Access rec =>
        let (p1 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
        in (lteSuccRight p1 ** rewrite decOk rest (Access rec) in rewrite eqA in Refl)))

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
wireLocRoundtrip = wireIsoRoundtrip (\(MkLoc _ _ _) => Refl)
  (wirePairRoundtrip wireStringRoundtrip (wirePairRoundtrip natReads natReads))

0 bitsLaw : (w : Width) -> (s : Signedness) -> (n : Integer) -> maskBits w n = n ->
            Reads Wire.encodeInteger Wire.decodeInteger n -> Reads Wire.encodeConst Wire.decodeConst (CBits w s n)
bitsLaw w s n masked digits = Back (\rest =>
  rewrite masked in
  rewrite widthCodeRoundtrip w in
  rewrite signedCodeRoundtrip s in
  rewrite back digits rest in
  validBits (decEq n (maskBits w n)))
  where
    validBits : (d : Dec (n = maskBits w n)) -> checkCanonBitsDec w s n rest d = Right (CBits w s n, rest)
    validBits (Yes _) = Refl
    validBits (No no) = void (no (sym masked))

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
                  (d : BoolDec (m == 0)) -> openFormation m rest d = Right (OpenFields m nz, rest)
openRoundtrip m nz rest (IsTrue yes) = void (absurd (trans (sym yes) nz))
openRoundtrip m nz rest (IsFalse no) = cong (\p => Right (OpenFields m p, rest)) (same no nz)
  where
    same : {0 a : Bool} -> (u, v : a = False) -> u = v
    same Refl Refl = Refl

wireFormationRoundtrip : (fm : Formation) -> Either WireError (Reads Wire.encodeFormation Wire.decodeFormation fm)
wireFormationRoundtrip FreshCell  = Right (Back (\_ => Refl))
wireFormationRoundtrip StaticCell = Right (Back (\_ => Refl))
wireFormationRoundtrip (OpenFields m nz) = do
  mask <- bits64Reads m
  Right (Back (\rest => rewrite back mask rest in openRoundtrip m nz rest (decideBool (m == 0))))

wireReusePlanRoundtrip : (plan : ReusePlan) -> Either WireError (Reads Wire.encodeReusePlan Wire.decodeReusePlan plan)
wireReusePlanRoundtrip RetagCell = Right (Back (\_ => Refl))
wireReusePlanRoundtrip (TryReuse m) = do
  mask <- bits64Reads m
  Right (Back (\rest => rewrite back mask rest in Refl))
wireReusePlanRoundtrip (SameCtor m) = do
  mask <- bits64Reads m
  Right (Back (\rest => rewrite back mask rest in Refl))
wireReusePlanRoundtrip (OpenReuse same k h) = do
  kept <- bits64Reads k
  holes <- bits64Reads h
  Right (Back (\rest => case same of
    True  => rewrite ahead kept (encodeBits64LE h) rest in rewrite back holes rest in Refl
    False => rewrite ahead kept (encodeBits64LE h) rest in rewrite back holes rest in Refl))

0 elemBool : (b : Bool) -> Elem b [False, True]
elemBool False = Here
elemBool True  = There Here

0 elemAppendL : Elem x xs -> Elem x (xs ++ ys)
elemAppendL Here      = Here
elemAppendL (There e) = There (elemAppendL e)

0 elemAppendR : {xs : List a} -> Elem x ys -> Elem x (xs ++ ys)
elemAppendR {xs = []}     e = e
elemAppendR {xs = _ :: _} e = There (elemAppendR e)

0 elemConcatMap : {f : a -> List b} -> Elem x xs -> Elem y (f x) -> Elem y (concatMap f xs)
elemConcatMap Here      ey = elemAppendL ey
elemConcatMap (There e) ey = elemAppendR (elemConcatMap e ey)

0 elemFp : (fp : FpContract) -> Elem fp Wire.allFpContracts
elemFp (MkFpContract a b c d e) =
  elemConcatMap {f = \x => concatMap (\y => concatMap (\z => concatMap (\w => map (MkFpContract x y z w) [False, True]) [False, True]) [False, True]) [False, True]} (elemBool a) $
  elemConcatMap {f = \y => concatMap (\z => concatMap (\w => map (MkFpContract a y z w) [False, True]) [False, True]) [False, True]} (elemBool b) $
  elemConcatMap {f = \z => concatMap (\w => map (MkFpContract a b z w) [False, True]) [False, True]} (elemBool c) $
  elemConcatMap {f = \w => map (MkFpContract a b c w) [False, True]} (elemBool d) $
  elemMap (MkFpContract a b c d) (elemBool e)

public export
0 wireFpRoundtrip : (fp : FpContract) -> fpFromCode (fpCode fp) = Just fp
wireFpRoundtrip fp = codeTableRoundtrip fpCode allFpContracts Refl fp (elemFp fp)

0 stepRoundtrip : (s : ScalarStep) -> scalarStep s.operation s.stateTy = Just s
stepRoundtrip (MkScalarStep _ _ ReduceInt) = Refl
stepRoundtrip (MkScalarStep _ _ ReduceAnd) = Refl
stepRoundtrip (MkScalarStep _ _ ReduceOr)  = Refl
stepRoundtrip (MkScalarStep _ _ ReduceXor) = Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFAdd {flt})) = case flt of AFF16 => Refl; AFBF16 => Refl; AFF32 => Refl; AFF64 => Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMul {flt})) = case flt of AFF16 => Refl; AFBF16 => Refl; AFF32 => Refl; AFF64 => Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMin {flt})) = case flt of AFF16 => Refl; AFBF16 => Refl; AFF32 => Refl; AFF64 => Refl
stepRoundtrip (MkScalarStep _ _ (ReduceFMax {flt})) = case flt of AFF16 => Refl; AFBF16 => Refl; AFF32 => Refl; AFF64 => Refl

wireHoleKindRoundtrip : (hk : HoleKind) -> Either WireError (Reads Wire.encodeHoleKind Wire.decodeHoleKind hk)
wireHoleKindRoundtrip HoleRoot      = Right (Back (\_ => Refl))
wireHoleKindRoundtrip (HoleField i) = Right (Back (\rest => rewrite decodeNatLaw i rest in Refl))
wireHoleKindRoundtrip HoleFill      = Right (Back (\_ => Refl))
wireHoleKindRoundtrip HoleTake      = Right (Back (\_ => Refl))

wireInst1 : {0 enc : a -> List Bits8} -> {0 dec : List Bits8 -> Either WireError (a, List Bits8)} ->
            (0 mk : a -> Instruction) -> {x : a} ->
            Either WireError (Reads enc dec x) ->
            (0 eqEnc : encodeFields (mk x) = enc x) ->
            (0 eqDec : (bs : List Bits8) -> decodeFields (instructionOp (mk x)) bs = decodeIso mk dec bs) ->
            Either WireError (Reads Wire.encodeFields (Wire.decodeFields (instructionOp (mk x))) (mk x))
wireInst1 _ r eqEnc eqDec = do
  hx <- r
  Right (Back (\rest => rewrite eqEnc in rewrite eqDec (enc x ++ rest) in rewrite back hx rest in Refl))

wireInst2 : {0 encA : a -> List Bits8} -> {0 encB : b -> List Bits8} ->
            {0 decA : List Bits8 -> Either WireError (a, List Bits8)} ->
            {0 decB : List Bits8 -> Either WireError (b, List Bits8)} ->
            (0 mk : a -> b -> Instruction) -> {x : a} -> {y : b} ->
            Either WireError (Reads encA decA x) ->
            Either WireError (Reads encB decB y) ->
            (0 eqEnc : encodeFields (mk x y) = encodePair encA encB (MkPair x y)) ->
            (0 eqDec : (bs : List Bits8) -> decodeFields (instructionOp (mk x y)) bs = decode2 mk decA decB bs) ->
            Either WireError (Reads Wire.encodeFields (Wire.decodeFields (instructionOp (mk x y))) (mk x y))
wireInst2 _ ra rb eqEnc eqDec = do
  hx <- ra; hy <- rb
  Right (Back (\rest => rewrite eqEnc in rewrite eqDec ((encA x ++ encB y) ++ rest) in rewrite ahead hx (encB y) rest in rewrite back hy rest in Refl))

wireInst3 : {0 encA : a -> List Bits8} -> {0 encB : b -> List Bits8} -> {0 encC : c -> List Bits8} ->
            {0 decA : List Bits8 -> Either WireError (a, List Bits8)} ->
            {0 decB : List Bits8 -> Either WireError (b, List Bits8)} ->
            {0 decC : List Bits8 -> Either WireError (c, List Bits8)} ->
            (0 mk : a -> b -> c -> Instruction) -> {x : a} -> {y : b} -> {z : c} ->
            Either WireError (Reads encA decA x) ->
            Either WireError (Reads encB decB y) ->
            Either WireError (Reads encC decC z) ->
            (0 eqEnc : encodeFields (mk x y z) = encodePair encA (encodePair encB encC) (MkPair x (MkPair y z))) ->
            (0 eqDec : (bs : List Bits8) -> decodeFields (instructionOp (mk x y z)) bs = decode3 mk decA decB decC bs) ->
            Either WireError (Reads Wire.encodeFields (Wire.decodeFields (instructionOp (mk x y z))) (mk x y z))
wireInst3 _ ra rb rc eqEnc eqDec = do
  hx <- ra; hy <- rb; hz <- rc
  Right (Back (\rest => rewrite eqEnc in rewrite eqDec ((encA x ++ (encB y ++ encC z)) ++ rest) in rewrite ahead hx (encB y ++ encC z) rest in rewrite ahead hy (encC z) rest in rewrite back hz rest in Refl))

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
instructionRoundtrip (InstAlu a)  = Right (Back (\rest => rewrite wireAluRoundtrip a rest in Refl))
instructionRoundtrip (InstExtCall (BuiltinCall s)) = Right (Back (\_ => rewrite symCodeRoundtrip s in Refl))
instructionRoundtrip (InstExtCall (RustCall key)) = do
  name <- wireStringRoundtrip key
  Right (Back (\rest => rewrite back name rest in Refl))
instructionRoundtrip (InstReduce step fp r) = do
  state <- wireTyRoundtrip step.stateTy
  Right (Back (\rest =>
    rewrite wireAcOpRoundtrip step.operation in rewrite wireFpRoundtrip fp in
    rewrite ahead state (encodeId r) rest in
    rewrite decodeIdLaw r rest in
    rewrite stepRoundtrip step in Refl))
instructionRoundtrip (InstConst c)          = wireInst1 InstConst (wireConstRoundtrip c) Refl (\_ => Refl)
instructionRoundtrip (InstCast c)           = wireInst1 InstCast (wireTagRoundtrip {k = TagCast} {code = castOpCode} wireCastRoundtrip c) Refl (\_ => Refl)
instructionRoundtrip (InstCall fn)          = wireInst1 InstCall (idReads fn) Refl (\_ => Refl)
instructionRoundtrip (InstTailCall fn)      = wireInst1 InstTailCall (idReads fn) Refl (\_ => Refl)
instructionRoundtrip (InstJump r)           = wireInst1 InstJump (idReads r) Refl (\_ => Refl)
instructionRoundtrip (InstMemoForce l)      = wireInst1 InstMemoForce (wireLocRoundtrip l) Refl (\_ => Refl)
instructionRoundtrip (InstArrayView rk)     = wireInst1 InstArrayView (natReads rk) Refl (\_ => Refl)
instructionRoundtrip (InstAlloc ak)         = wireInst1 InstAlloc (wireTagRoundtrip {k = TagAlloc} {code = allocKindCode} wireAllocRoundtrip ak) Refl (\_ => Refl)
instructionRoundtrip (InstArrayUpdate r)    = wireInst1 InstArrayUpdate (idReads r) Refl (\_ => Refl)
instructionRoundtrip (InstDrop dk)          = wireInst1 InstDrop (wireTagRoundtrip {k = TagDrop} {code = dropKindCode} wireDropRoundtrip dk) Refl (\_ => Refl)
instructionRoundtrip (InstHole hk)          = wireInst1 InstHole (wireHoleKindRoundtrip hk) Refl (\_ => Refl)
instructionRoundtrip (InstSync sc)          = wireInst1 InstSync (wireTagRoundtrip {k = TagSync} {code = syncCode} wireSyncRoundtrip sc) Refl (\_ => Refl)
instructionRoundtrip (InstShuffle sm)       = wireInst1 InstShuffle (wireTagRoundtrip {k = TagShuffle} {code = shuffleModeCode} wireShuffleRoundtrip sm) Refl (\_ => Refl)
instructionRoundtrip (InstCrash c l)        = wireInst2 InstCrash (wireTagRoundtrip {k = TagCrash} {code = crashCauseCode} wireCrashRoundtrip c) (wireLocRoundtrip l) Refl (\_ => Refl)
instructionRoundtrip (InstSwitch arms d)    = wireInst2 InstSwitch (wireListRoundtrip (wirePairRoundtrip integerReads idReads) arms) (idReads d) Refl (\_ => Refl)
instructionRoundtrip (InstLambda c r)       = wireInst2 InstLambda (natReads c) (idReads r) Refl (\_ => Refl)
instructionRoundtrip (InstMemoDelay b r)    = wireInst2 InstMemoDelay (boolReads b) (idReads r) Refl (\_ => Refl)
instructionRoundtrip (InstArrayBuild rk r)  = wireInst2 InstArrayBuild (natReads rk) (idReads r) Refl (\_ => Refl)
instructionRoundtrip (InstRange ax r)       = wireInst2 InstRange (wireTagRoundtrip {k = TagAxis} {code = axisKindCode} wireAxisRoundtrip ax) (idReads r) Refl (\_ => Refl)
instructionRoundtrip (InstFrameOp fk n)     = wireInst2 InstFrameOp (wireTagRoundtrip {k = TagFrame} {code = frameKindCode} wireFrameRoundtrip fk) (natReads n) Refl (\_ => Refl)
instructionRoundtrip (InstExchange sc ch)   = wireInst2 InstExchange (wireTagRoundtrip {k = TagMemScope} {code = memScopeCode} wireMemScopeRoundtrip sc) (wireTagRoundtrip {k = TagCacheHint} {code = cacheHintCode} wireCacheHintRoundtrip ch) Refl (\_ => Refl)
instructionRoundtrip (InstGuard g c l)      = wireInst3 InstGuard (wireTagRoundtrip {k = TagGuard} {code = guardKindCode} wireGuardRoundtrip g) (wireTagRoundtrip {k = TagCrash} {code = crashCauseCode} wireCrashRoundtrip c) (wireLocRoundtrip l) Refl (\_ => Refl)
instructionRoundtrip (InstCon s c m)        = wireInst3 InstCon (natReads s) (natReads c) (wireFormationRoundtrip m) Refl (\_ => Refl)
instructionRoundtrip (InstField s c f)      = wireInst3 InstField (natReads s) (natReads c) (natReads f) Refl (\_ => Refl)
instructionRoundtrip (InstReuse s c m)      = wireInst3 InstReuse (natReads s) (natReads c) (wireReusePlanRoundtrip m) Refl (\_ => Refl)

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
wireParameterRoundtrip = wirePairRoundtrip wireTyRoundtrip (wireTagRoundtrip {k = TagOwnership} {code = ownershipCode} ownRt)
  where
    0 ownRt : (m : OwnershipMode) -> ownershipFromCode (ownershipCode m) = Just m
    ownRt m = codeTableRoundtrip ownershipCode ownershipModes Refl m (elemOwn m)
      where
        0 elemOwn : (x : OwnershipMode) -> Elem x UOp.ExtSym.ownershipModes
        elemOwn Borrow = Here
        elemOwn Owned  = There Here
        elemOwn Unique = There (There Here)

public export
wireClosSigRoundtrip : (sig : ClosSig) -> Either WireError (Reads Wire.encodeClosSig Wire.decodeClosSig sig)
wireClosSigRoundtrip = wireIsoRoundtrip (\(MkClosSig _ _) => Refl)
  (wirePairRoundtrip (wireListRoundtrip wireParameterRoundtrip) wireTyRoundtrip)

public export
wireBlockArgRoundtrip : (arg : BlockArg) -> Either WireError (Reads Wire.encodeBlockArg Wire.decodeBlockArg arg)
wireBlockArgRoundtrip = wireIsoRoundtrip (\(MkBlockArg _ _ _) => Refl)
  (wirePairRoundtrip idReads wireParameterRoundtrip)

public export
wireRegionRoundtrip : (rn : RegionNode) -> Either WireError (Reads Wire.encodeRegion Wire.decodeRegion rn)
wireRegionRoundtrip = wireIsoRoundtrip (\(MkRegionNode _ _ _ _ _ _ _) => Refl)
  (wirePairRoundtrip idReads (wirePairRoundtrip (wireMaybeRoundtrip idReads)
    (wirePairRoundtrip (wireTagRoundtrip {k = TagRgnKind} {code = rgnKindCode} wireRgnKindRoundtrip)
      (wirePairRoundtrip (wireListRoundtrip wireBlockArgRoundtrip)
        (wirePairRoundtrip (wireListRoundtrip (wirePairRoundtrip natReads idReads))
          (wirePairRoundtrip (wireListRoundtrip idReads) idReads))))))

public export
wireFnBodyRoundtrip : (fg : FnGraph) -> Either WireError (Reads Wire.encodeFnBody Wire.decodeFnBody fg)
wireFnBodyRoundtrip = wireIsoRoundtrip (\(MkFnGraph _ _ _ _ _ _) => Refl)
  (wirePairRoundtrip idReads (wirePairRoundtrip wireStringRoundtrip
    (wirePairRoundtrip wireTyRoundtrip (wirePairRoundtrip idReads
      (wirePairRoundtrip (wireListRoundtrip wireNodeRoundtrip) (wireListRoundtrip wireRegionRoundtrip))))))

rootReads : (roots : List1 FnId) -> Either WireError (Reads Wire.encodeRoots Wire.decodeRoots roots)
rootReads = wireIsoRoundtrip (\(_ ::: _) => Refl) (wirePairRoundtrip idReads (wireListRoundtrip idReads))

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
