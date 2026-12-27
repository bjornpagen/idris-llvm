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
import UOp.Proofs.Wire
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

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

0 wireNatBoundLaw : (n : _) -> (rest : List Bits8) ->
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

0 natTyBody : (ctor : _ -> Ty -> Ty) -> (n : _) -> (a : Ty) -> (rest : List Bits8) ->
              (rec : (ys : List Bits8) -> LT (length ys) (S (length (encodeNat n ++ encodeTyOnto a rest))) -> SizeAccessible ys) ->
              TyReads a ->
              (p : LT (length rest) (S (length (encodeNat n ++ encodeTyOnto a rest))) **
                (bindE (decodeNatBound (encodeNat n ++ encodeTyOnto a rest)) $ \(rk, Element r1 q) =>
                 bindE (decodeTyAcc r1 (rec r1 (LTESucc q))) $ \(el, Element r2 p2) =>
                 Right (ctor rk el, Element r2 (transitive p2 (lteSuccRight q)))) = Right (ctor n a, Element rest p))
natTyBody ctor n a rest rec elem =
  let (q ** eqN) = wireNatBoundLaw n (encodeTyOnto a rest)
      (p2 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc q))
  in (transitive p2 (lteSuccRight q) ** rewrite eqN in rewrite eqA in Refl)

0 wrapTyBody : (ctor : Ty -> Ty) -> (a : Ty) -> (rest : List Bits8) ->
               (rec : (ys : List Bits8) -> LT (length ys) (S (length (encodeTyOnto a rest))) -> SizeAccessible ys) ->
               TyReads a ->
               (p : LT (length rest) (S (length (encodeTyOnto a rest))) **
                 (bindE (decodeTyAcc (encodeTyOnto a rest) (rec (encodeTyOnto a rest) (LTESucc reflexive))) $ \(el, Element r1 p1) =>
                  Right (ctor el, Element r1 (lteSuccRight p1))) = Right (ctor a, Element rest p))
wrapTyBody ctor a rest rec elem =
  let (p1 ** eqA) = elem rest (rec (encodeTyOnto a rest) (LTESucc reflexive))
  in (lteSuccRight p1 ** rewrite eqA in Refl)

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
    Right (Because (\rest, (Access rec) => natTyBody TArray n a rest rec elem))
  wireTyAccRoundtrip (TLArray n a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) => natTyBody TLArray n a rest rec elem))
  wireTyAccRoundtrip (TVec n a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) => natTyBody TVec n a rest rec elem))
  wireTyAccRoundtrip (TIORef a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) => wrapTyBody TIORef a rest rec elem))
  wireTyAccRoundtrip (TIOArray a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) => wrapTyBody TIOArray a rest rec elem))
  wireTyAccRoundtrip (TMemo a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) => wrapTyBody TMemo a rest rec elem))
  wireTyAccRoundtrip (THolePtr a) = do
    Because elem <- wireTyAccRoundtrip a
    Right (Because (\rest, (Access rec) => wrapTyBody THolePtr a rest rec elem))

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
wireReusePlanRoundtrip (OpenReuse same k h) = do
  kept <- bits64Reads k
  holes <- bits64Reads h
  Right (Back (\rest => case same of
    True  => rewrite ahead kept (encodeBits64LE h) rest in rewrite back holes rest in Refl
    False => rewrite ahead kept (encodeBits64LE h) rest in rewrite back holes rest in Refl))

0 codeNotIn : (a -> Bits8) -> Bits8 -> List a -> Bool
codeNotIn _    _ []        = True
codeNotIn code b (y :: ys) = case decEq (code y) b of
  Yes _ => False
  No  _ => codeNotIn code b ys

0 distinctCodes : (a -> Bits8) -> List a -> Bool
distinctCodes _    []        = True
distinctCodes code (y :: ys) = codeNotIn code (code y) ys && distinctCodes code ys

0 codeNotInElim : (code : a -> Bits8) -> (b : Bits8) -> (xs : List a) ->
                  codeNotIn code b xs = True -> Elem x xs -> code x = b -> Void
codeNotInElim code b (y :: ys) prf el eq with (decEq (code y) b)
  _ | Yes _  = absurd prf
  _ | No neq = case el of
    Here       => neq eq
    There rest => codeNotInElim code b ys prf rest eq

0 codeTableRoundtrip : (code : a -> Bits8) -> (xs : List a) ->
                       distinctCodes code xs = True -> (x : a) -> Elem x xs ->
                       decodeCodeTable code xs (code x) = Just x
codeTableRoundtrip code (y :: ys) prf x el with (codeNotIn code (code y) ys) proof hni
  _ | False = absurd prf
  _ | True with (decEq (code y) (code x))
    _ | Yes eq = case el of
      Here       => Refl
      There rest => void (codeNotInElim code (code y) ys hni rest (sym eq))
    _ | No neq = case el of
      Here       => void (neq Refl)
      There rest => codeTableRoundtrip code ys prf x rest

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
  elemConcatMap (elemBool a) $ elemConcatMap (elemBool b) $ elemConcatMap (elemBool c) $
  elemConcatMap (elemBool d) $ elemMap (\z => MkFpContract a b c d z) (elemBool e)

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
  Right (Back (\rest => rewrite ahead ty [ownershipCode m] rest in
    rewrite codeTableRoundtrip ownershipCode [Borrow, Owned, Unique] Refl m (elemOwn m) in Refl))
  where
    0 elemOwn : (x : OwnershipMode) -> Elem x [Borrow, Owned, Unique]
    elemOwn Borrow = Here
    elemOwn Owned  = There Here
    elemOwn Unique = There (There Here)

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
