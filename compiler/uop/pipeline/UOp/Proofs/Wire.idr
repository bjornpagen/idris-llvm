-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Purely erased (`0`) converse-canonicality theorems for the canonical binary
||| `.uir` wire codec (`UOp.Wire`), separated from runtime deciders under HQ R6.
module UOp.Proofs.Wire

import Control.WellFounded
import Data.Bits
import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- What decoding a literal guarantees of it

public export
0 CanonConst : ConstVal -> Type
CanonConst (CBits w _ n) = maskBits w n = n
CanonConst (CFin b v)    = canonFin b v = True
CanonConst _             = ()

public export
0 CanonInstr : Instruction -> Type
CanonInstr (InstConst c) = CanonConst c
CanonInstr _             = ()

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

0 decodeTagBoundCanon :
  {0 k : TagKind} -> {code : a -> Bits8} -> {fromCode : Bits8 -> Maybe a} ->
  (0 canon : (b : Bits8) -> (x : a) -> fromCode b = Just x -> code x = b) ->
  (bs : List Bits8) -> Yields (\(x, Element r _) => code x :: r = bs) (decodeTagBound k fromCode bs)
decodeTagBoundCanon _ [] = Failed
decodeTagBoundCanon canon (b :: bs) with (fromCode b) proof hit
  _ | Nothing = Failed
  _ | Just x  = Gave (cong (:: bs) (canon b x hit))

public export
0 decodeTagCanon :
  {0 k : TagKind} -> {code : a -> Bits8} -> {fromCode : Bits8 -> Maybe a} ->
  (0 canon : (b : Bits8) -> (x : a) -> fromCode b = Just x -> code x = b) ->
  Canonical (encodeTag code) (decodeTag k fromCode)
decodeTagCanon canon bs with (decodeTagBound k fromCode bs) proof hit
  _ | Left _                 = Failed
  _ | Right (_, Element _ _) = Gave (answered (decodeTagBoundCanon canon bs) hit)

public export
0 decodeOpCanon : Canonical (encodeTag UOp.Op.opCode) (Wire.decodeTag TagOp UOp.Op.opFromCode)
decodeOpCanon = decodeTagCanon opFromCodeCanon

public export
0 decodePairCanon : {0 encA : a -> List Bits8} -> {0 encB : b -> List Bits8} ->
                    Canonical encA decA -> Canonical encB decB ->
                    Canonical (encodePair encA encB) (decodePair decA decB)
decodePairCanon canonA canonB bs =
  andThen (canonA bs) $ \(x, r1), ex =>
  andThen (canonB r1) $ \(_, _), ey => Gave $ join (encA x) ex ey

public export
0 decodeIsoCanon : {0 to : b -> a} -> {0 from : a -> b} ->
                   {0 enc : a -> List Bits8} -> {0 dec : List Bits8 -> Either WireError (a, List Bits8)} ->
                   (0 inv : (y : a) -> to (from y) = y) ->
                   Canonical enc dec ->
                   Canonical (encodeIso to enc) (decodeIso from dec)
decodeIsoCanon inv canon bs =
  andThen (canon bs) $ \(y, r), ok => Gave (trans (cong (\z => enc z ++ r) (inv y)) ok)

public export
0 decodeMaybeCanon : {enc : a -> List Bits8} -> Canonical enc dec -> Canonical (encodeMaybe enc) (decodeMaybe dec)
decodeMaybeCanon _ [] = Failed
decodeMaybeCanon canon (b :: bs) with (decEq b 0)
  _ | Yes eq = Gave (cong (:: bs) (sym eq))
  _ | No _ with (decEq b 1)
    _ | Yes eq = andThen (canon bs) $ \(_, _), ex => Gave $ cons (sym eq) ex
    _ | No _   = Failed

0 WroteAll : (a -> List Bits8) -> Nat -> List Bits8 -> (List a, List Bits8) -> Type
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

0 WroteTy : List Bits8 -> (Ty, Subset (List Bits8) p) -> Type
WroteTy bs (t, Element r _) = encodeTyOnto t r = bs

0 WroteTys : Nat -> List Bits8 -> (List Ty, Subset (List Bits8) p) -> Type
WroteTys n bs (ts, Element r _) = (length ts = n, encodeTyElemsOnto ts r = bs)

mutual
  0 decodeTyAccCanon : (bs : List Bits8) -> (acc : SizeAccessible bs) -> Yields (WroteTy bs) (decodeTyAcc bs acc)
  0 decodeUnaryTyCanon : (mk : Ty -> Ty) -> (tTag : TyTag) ->
                         (0 encEq : (el : Ty) -> (r : List Bits8) -> encodeTyOnto (mk el) r = tyTagCode tTag :: encodeTyOnto el r) ->
                         (tag : Bits8) -> (rest : List Bits8) -> (rec : (r : List Bits8) -> Smaller r (tag :: rest) -> SizeAccessible r) ->
                         (0 eTag : tyTagCode tTag = tag) ->
                         Yields (WroteTy (tag :: rest)) (decodeUnaryTy mk tag rest (Access rec))
  decodeUnaryTyCanon mk tTag encEq tag rest rec eTag =
    andThen (decodeTyAccCanon rest (rec rest (LTESucc reflexive))) $ \(el, Element r _), et =>
    Gave $ trans (encEq el r) (cons eTag et)

  0 decodeNatArgTyCanon : (mk : Nat -> Ty -> Ty) -> (tTag : TyTag) ->
                          (0 encEq : (k : Nat) -> (el : Ty) -> (r : List Bits8) -> encodeTyOnto (mk k el) r = tyTagCode tTag :: (encodeNat k ++ encodeTyOnto el r)) ->
                          (tag : Bits8) -> (rest : List Bits8) -> (rec : (r : List Bits8) -> Smaller r (tag :: rest) -> SizeAccessible r) ->
                          (0 eTag : tyTagCode tTag = tag) ->
                          Yields (WroteTy (tag :: rest)) (decodeNatArgTy mk tag rest (Access rec))
  decodeNatArgTyCanon mk tTag encEq tag rest rec eTag =
    andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(k, Element r1 q), en =>
    andThen (decodeTyAccCanon r1 (rec r1 (LTESucc q))) $ \(el, Element r2 _), et =>
    Gave $ trans (encEq k el r2) (cons eTag (trans (cong (encodeNat k ++) et) en))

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
    _ | Just TyTInt =
      andThen (decodeTagBoundCanon widthFromCodeCanon rest) $ \(w, Element r1 _), ew =>
      andThen (decodeTagBoundCanon signedFromCodeCanon r1) $ \(_, Element _ _), es =>
      Gave $ cons (tyTagFromCodeCanon tag TyTInt hit) (trans (cong (widthCode w ::) es) ew)
    _ | Just TyTPacked4 =
      andThen (decodeTagBoundCanon packed4Canon rest) $ \(_, Element _ _), ek =>
      Gave $ cons (tyTagFromCodeCanon tag TyTPacked4 hit) ek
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
    _ | Just TyTArray   = decodeNatArgTyCanon TArray   TyTArray   (\_, _, _ => Refl) tag rest rec (tyTagFromCodeCanon tag TyTArray hit)
    _ | Just TyTLArray  = decodeNatArgTyCanon TLArray  TyTLArray  (\_, _, _ => Refl) tag rest rec (tyTagFromCodeCanon tag TyTLArray hit)
    _ | Just TyTVec     = decodeNatArgTyCanon TVec     TyTVec     (\_, _, _ => Refl) tag rest rec (tyTagFromCodeCanon tag TyTVec hit)
    _ | Just TyTIORef   = decodeUnaryTyCanon  TIORef   TyTIORef   (\_, _ => Refl)    tag rest rec (tyTagFromCodeCanon tag TyTIORef hit)
    _ | Just TyTIOArray = decodeUnaryTyCanon  TIOArray TyTIOArray (\_, _ => Refl)    tag rest rec (tyTagFromCodeCanon tag TyTIOArray hit)
    _ | Just TyTMemo    = decodeUnaryTyCanon  TMemo    TyTMemo    (\_, _ => Refl)    tag rest rec (tyTagFromCodeCanon tag TyTMemo hit)
    _ | Just TyTHolePtr = decodeUnaryTyCanon  THolePtr TyTHolePtr (\_, _ => Refl)    tag rest rec (tyTagFromCodeCanon tag TyTHolePtr hit)
    _ | Just TyTFin with (decodeBits64LEBound rest) proof read
      _ | Left _ = Failed
      _ | Right (b, Element r q) with (isValidFinBound b)
        _ | False = Failed
        _ | True = Gave (cons (tyTagFromCodeCanon tag TyTFin hit)
                         (answered (boundedCanon (decodeBits64LE rest) (decodeBits64LECanon rest)) read))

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
decodeLocCanon = decodeIsoCanon (\(MkPair _ (MkPair _ _)) => Refl)
  (decodePairCanon decodeStringCanon (decodePairCanon decodeNatCanon decodeNatCanon))

0 WroteConst : List Bits8 -> (ConstVal, List Bits8) -> Type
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

0 openFormationCanon : {b : Bits8} -> b = 2 -> (m : Bits64) -> (rest : List Bits8) -> encodeBits64LE m ++ rest = bs ->
                       (d : BoolDec (m == 0)) -> Yields (Wrote Wire.encodeFormation (b :: bs)) (openFormation m rest d)
openFormationCanon _   _ _ _  (IsTrue _)  = Failed
openFormationCanon tag _ _ em (IsFalse _) = Gave (cons (sym tag) em)

public export
0 decodeFormationCanon : Canonical Wire.encodeFormation Wire.decodeFormation
decodeFormationCanon [] = Failed
decodeFormationCanon (b :: bs) with (decEq b 0)
  _ | Yes eq = Gave (cong (:: bs) (sym eq))
  _ | No _ with (decEq b 1)
    _ | Yes eq = Gave (cong (:: bs) (sym eq))
    _ | No _ with (decEq b 2)
      _ | Yes eq = andThen (decodeBits64LECanon bs) $ \(m, r1), em => openFormationCanon eq m r1 em (decideBool (m == 0))
      _ | No _   = Failed

0 readTwoCanon : (tag : Bits8) -> (same : Bool) -> (bs : List Bits8) ->
                (0 tagEq : tag = if same then 3 else 4) ->
                Yields (Wrote Wire.encodeReusePlan (tag :: bs)) (readTwo (OpenReuse same) bs)
readTwoCanon tag same bs tagEq =
  andThen (decodeBits64LECanon bs) $ \(k, r1), ek =>
  andThen (decodeBits64LECanon r1) $ \(h, r2), eh =>
  Gave $ trans (cong (++ r2) (openCode same k h)) (cons (sym tagEq) (join (encodeBits64LE k) ek eh))
  where
    0 openCode : (s : Bool) -> (k, h : Bits64) ->
                 encodeReusePlan (OpenReuse s k h) = (if s then 3 else 4) :: encodeBits64LE k ++ encodeBits64LE h
    openCode True _ _ = Refl
    openCode False _ _ = Refl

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
        _ | Yes eq = readTwoCanon b True bs eq
        _ | No _ with (decEq b 4)
          _ | Yes eq = readTwoCanon b False bs eq
          _ | No _   = Failed

0 scalarStepFields : (ac : AcOp) -> (t : Ty) -> (step : ScalarStep) ->
                     scalarStep ac t = Just step -> (step.operation = ac, step.stateTy = t)
scalarStepFields ac t step prf with (decideReduceTyping ac t)
  _ | Nothing = absurd prf
  _ | Just ok = case prf of Refl => (Refl, Refl)

public export
0 WroteFields : Op -> List Bits8 -> (Instruction, List Bits8) -> Type
WroteFields op bs (ins, rest) = (instructionOp ins = op, CanonInstr ins, encodeFields ins ++ rest = bs)

0 canonInst1 : {0 enc : a -> List Bits8} -> {0 dec : List Bits8 -> Either WireError (a, List Bits8)} ->
               (0 mk : a -> Instruction) -> {0 op : Op} ->
               Canonical enc dec ->
               (0 opOk : (x : a) -> instructionOp (mk x) = op) ->
               (0 ciOk : (x : a) -> CanonInstr (mk x)) ->
               (0 encOk : (x : a) -> encodeFields (mk x) = enc x) ->
               (0 bs : List Bits8) -> Yields (WroteFields op bs) (decodeIso mk dec bs)
canonInst1 mk canon opOk ciOk encOk bs =
  andThen (canon bs) $ \(x, r), ok => Gave (opOk x, ciOk x, trans (cong (++ r) (encOk x)) ok)

0 canonInst2 : {0 encA : a -> List Bits8} -> {0 encB : b -> List Bits8} ->
               {0 decA : List Bits8 -> Either WireError (a, List Bits8)} ->
               {0 decB : List Bits8 -> Either WireError (b, List Bits8)} ->
               (0 mk : a -> b -> Instruction) -> {0 op : Op} ->
               Canonical encA decA -> Canonical encB decB ->
               (0 opOk : (x : a) -> (y : b) -> instructionOp (mk x y) = op) ->
               (0 ciOk : (x : a) -> (y : b) -> CanonInstr (mk x y)) ->
               (0 encOk : (x : a) -> (y : b) -> encodeFields (mk x y) = encodePair encA encB (MkPair x y)) ->
               (0 bs : List Bits8) -> Yields (WroteFields op bs) (decode2 mk decA decB bs)
canonInst2 mk cA cB opOk ciOk encOk bs =
  andThen (decodePairCanon cA cB bs) $ \(MkPair x y, r), ok =>
  Gave (opOk x y, ciOk x y, trans (cong (++ r) (encOk x y)) ok)

0 canonInst3 : {0 encA : a -> List Bits8} -> {0 encB : b -> List Bits8} -> {0 encC : c -> List Bits8} ->
               {0 decA : List Bits8 -> Either WireError (a, List Bits8)} ->
               {0 decB : List Bits8 -> Either WireError (b, List Bits8)} ->
               {0 decC : List Bits8 -> Either WireError (c, List Bits8)} ->
               (0 mk : a -> b -> c -> Instruction) -> {0 op : Op} ->
               Canonical encA decA -> Canonical encB decB -> Canonical encC decC ->
               (0 opOk : (x : a) -> (y : b) -> (z : c) -> instructionOp (mk x y z) = op) ->
               (0 ciOk : (x : a) -> (y : b) -> (z : c) -> CanonInstr (mk x y z)) ->
               (0 encOk : (x : a) -> (y : b) -> (z : c) -> encodeFields (mk x y z) = encodePair encA (encodePair encB encC) (MkPair x (MkPair y z))) ->
               (0 bs : List Bits8) -> Yields (WroteFields op bs) (decode3 mk decA decB decC bs)
canonInst3 mk cA cB cC opOk ciOk encOk bs =
  andThen (decodePairCanon cA (decodePairCanon cB cC) bs) $ \(MkPair x (MkPair y z), r), ok =>
  Gave (opOk x y z, ciOk x y z, trans (cong (++ r) (encOk x y z)) ok)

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
decodeFieldsCanon OpExtCall [] = Failed
decodeFieldsCanon OpExtCall (tag :: r1) with (decEq tag 0)
  _ | Yes eq = andThen (decodeStringCanon r1) $ \(_, _), ek => Gave (Refl, (), cons (sym eq) ek)
  _ | No _ with (decEq tag 1)
    _ | No _ = Failed
    _ | Yes eq = andThen (decodeTagCanon symFromCodeCanon r1) $ \(_, _), es => Gave (Refl, (), cons (sym eq) es)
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
decodeFieldsCanon OpCast        bs = canonInst1 InstCast (decodeTagCanon castOpFromCodeCanon) (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpCall        bs = canonInst1 InstCall decodeIdCanon (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpTailCall    bs = canonInst1 InstTailCall decodeIdCanon (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpJump        bs = canonInst1 InstJump decodeIdCanon (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpMemoForce   bs = canonInst1 InstMemoForce decodeLocCanon (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpArrayView   bs = canonInst1 InstArrayView decodeNatCanon (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpAlloc       bs = canonInst1 InstAlloc (decodeTagCanon allocKindFromCodeCanon) (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpArrayUpdate bs = canonInst1 InstArrayUpdate decodeIdCanon (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpDrop        bs = canonInst1 InstDrop (decodeTagCanon dropKindFromCodeCanon) (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpHole        bs = canonInst1 InstHole decodeHoleKindCanon (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpSync        bs = canonInst1 InstSync (decodeTagCanon syncFromCodeCanon) (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpShuffle     bs = canonInst1 InstShuffle (decodeTagCanon shuffleModeFromCodeCanon) (\_ => Refl) (\_ => ()) (\_ => Refl) bs
decodeFieldsCanon OpCrash       bs = canonInst2 InstCrash (decodeTagCanon crashCauseFromCodeCanon) decodeLocCanon (\_, _ => Refl) (\_, _ => ()) (\_, _ => Refl) bs
decodeFieldsCanon OpSwitch      bs = canonInst2 InstSwitch (decodeListCanon (decodePairCanon decodeIntegerCanon decodeIdCanon)) decodeIdCanon (\_, _ => Refl) (\_, _ => ()) (\_, _ => Refl) bs
decodeFieldsCanon OpLambda      bs = canonInst2 InstLambda decodeNatCanon decodeIdCanon (\_, _ => Refl) (\_, _ => ()) (\_, _ => Refl) bs
decodeFieldsCanon OpMemoDelay   bs = canonInst2 InstMemoDelay decodeBoolCanon decodeIdCanon (\_, _ => Refl) (\_, _ => ()) (\_, _ => Refl) bs
decodeFieldsCanon OpArrayBuild  bs = canonInst2 InstArrayBuild decodeNatCanon decodeIdCanon (\_, _ => Refl) (\_, _ => ()) (\_, _ => Refl) bs
decodeFieldsCanon OpRange       bs = canonInst2 InstRange (decodeTagCanon axisKindFromCodeCanon) decodeIdCanon (\_, _ => Refl) (\_, _ => ()) (\_, _ => Refl) bs
decodeFieldsCanon OpFrameOp     bs = canonInst2 InstFrameOp (decodeTagCanon frameKindFromCodeCanon) decodeNatCanon (\_, _ => Refl) (\_, _ => ()) (\_, _ => Refl) bs
decodeFieldsCanon OpExchange    bs = canonInst2 InstExchange (decodeTagCanon memScopeFromCodeCanon) (decodeTagCanon cacheHintFromCodeCanon) (\_, _ => Refl) (\_, _ => ()) (\_, _ => Refl) bs
decodeFieldsCanon OpGuard       bs = canonInst3 InstGuard (decodeTagCanon guardKindFromCodeCanon) (decodeTagCanon crashCauseFromCodeCanon) decodeLocCanon (\_, _, _ => Refl) (\_, _, _ => ()) (\_, _, _ => Refl) bs
decodeFieldsCanon OpCon         bs = canonInst3 InstCon decodeNatCanon decodeNatCanon decodeFormationCanon (\_, _, _ => Refl) (\_, _, _ => ()) (\_, _, _ => Refl) bs
decodeFieldsCanon OpField       bs = canonInst3 InstField decodeNatCanon decodeNatCanon decodeNatCanon (\_, _, _ => Refl) (\_, _, _ => ()) (\_, _, _ => Refl) bs
decodeFieldsCanon OpReuse       bs = canonInst3 InstReuse decodeNatCanon decodeNatCanon decodeReusePlanCanon (\_, _, _ => Refl) (\_, _, _ => ()) (\_, _, _ => Refl) bs

public export
0 decodeParameterCanon : Canonical Wire.encodeParameter Wire.decodeParameter
decodeParameterCanon = decodePairCanon decodeTyCanon (decodeTagCanon ownershipFromCodeCanon)

public export
0 decodeClosSigCanon : Canonical Wire.encodeClosSig Wire.decodeClosSig
decodeClosSigCanon = decodeIsoCanon (\(MkPair _ _) => Refl)
  (decodePairCanon (decodeListCanon decodeParameterCanon) decodeTyCanon)

public export
0 decodeBlockArgCanon : Canonical Wire.encodeBlockArg Wire.decodeBlockArg
decodeBlockArgCanon = decodeIsoCanon (\(MkPair _ (MkPair _ _)) => Refl)
  (decodePairCanon decodeIdCanon decodeParameterCanon)

public export
0 decodeRegionCanon : Canonical Wire.encodeRegion Wire.decodeRegion
decodeRegionCanon = decodeIsoCanon
  (\(MkPair _ (MkPair _ (MkPair _ (MkPair _ (MkPair _ (MkPair _ _)))))) => Refl)
  (decodePairCanon decodeIdCanon (decodePairCanon (decodeMaybeCanon decodeIdCanon) (decodePairCanon (decodeTagCanon rgnKindFromCodeCanon)
    (decodePairCanon (decodeListCanon decodeBlockArgCanon) (decodePairCanon (decodeListCanon (decodePairCanon decodeNatCanon decodeIdCanon))
      (decodePairCanon (decodeListCanon decodeIdCanon) decodeIdCanon))))))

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
          bodyEq = trans (cong (Wire.encodeFields ins ++) (decodeResultWrite ins TUnit r5 nd eIns (ty, r6) hRes eTy)) ef
          inner = trans (flatNode (encodeId {space = Regions} hm) (encodeList (encodeId {space = Definitions}) srcs) (Wire.encodeFields ins) (Wire.encodeResult nd) r6)
                        (cong ((encodeId {space = Regions} hm ++ encodeList (encodeId {space = Definitions}) srcs) ++) bodyEq)
          reassoc = trans (sym (appendAssociative (encodeId {space = Definitions} nid) (opCode op :: (encodeId {space = Regions} hm ++ encodeList (encodeId {space = Definitions}) srcs ++ Wire.encodeFields ins ++ Wire.encodeResult nd)) r6))
                          (cong (encodeId {space = Definitions} nid ++) (cong (opCode op ::) inner))
      in Gave $ trans (rewrite eId in rewrite eHm in rewrite eSrc in rewrite eIns in rewrite opEq in Refl) (trans reassoc prefixEq)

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
decodeFnBodyCanon = decodeIsoCanon
  (\(MkPair _ (MkPair _ (MkPair _ (MkPair _ (MkPair _ _))))) => Refl)
  (decodePairCanon decodeIdCanon (decodePairCanon decodeStringCanon
    (decodePairCanon decodeTyCanon (decodePairCanon decodeIdCanon
      (decodePairCanon (decodeListCanon decodeNodeCanon) (decodeListCanon decodeRegionCanon))))))

public export
0 decodeSumDeclCanon : Canonical Wire.encodeSumDecl Wire.decodeSumDecl
decodeSumDeclCanon = decodePairCanon decodeNatCanon (decodeListCanon (decodeListCanon decodeTyCanon))

public export
0 decodeRootsCanon : Canonical Wire.encodeRoots Wire.decodeRoots
decodeRootsCanon = decodeIsoCanon (\(MkPair _ _) => Refl) (decodePairCanon decodeIdCanon (decodeListCanon decodeIdCanon))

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
      [] => andThen (unitYields (addresses roots count fns)) $ \(), _ =>
              Gave $ trans (cong (Wire.uirModMagic ++) (trans (cong (Wire.encodeRoots roots ++) (trans (cong (encodeList Wire.encodeSumDecl sums ++) (trans (cong (encodeList Wire.encodeClosSig families ++) (trans (cong (\k => encodeNat k ++ encodeListElems Wire.encodeFnBody fns) lenEq) (trans (cong (encodeNat count ++) (trans (sym (appendNilRightNeutral (encodeListElems Wire.encodeFnBody fns))) eFns)) eCount))) eClos)) eSums)) eRoots)) eMagic
      _ :: _ => Failed
  where
    0 unitYields : (r : Either WireError ()) -> Yields (const ()) r
    unitYields (Left _)   = Failed
    unitYields (Right ()) = Gave ()
