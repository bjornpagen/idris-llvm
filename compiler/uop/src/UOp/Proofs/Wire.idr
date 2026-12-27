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

-- Difference-list `Ty` encoding laws

public export
0 encodeTyOntoApp : (t : Ty) -> (acc : List Bits8) -> encodeTy t ++ acc = encodeTyOnto t acc
public export
0 encodeTyElemsOntoApp : (ts : List Ty) -> (acc : List Bits8) -> encodeTyElems ts ++ acc = encodeTyElemsOnto ts acc

0 appAssoc : (t : Bits8) -> (x, y, acc : List Bits8) -> {0 z : List Bits8} -> y ++ acc = z -> t :: ((x ++ y) ++ acc) = t :: (x ++ z)
appAssoc t x y acc eq = cong (t ::) (trans (sym (appendAssociative x y acc)) (cong (x ++) eq))

encodeTyOntoApp (TSum k) acc = cong (tyTagCode TyTSum ::) (rewrite appendNilRightNeutral (encodeNat k) in Refl)
encodeTyOntoApp (TProd xs) acc = appAssoc (tyTagCode TyTProd) (encodeNat (length xs)) (encodeTyElems xs) acc (encodeTyElemsOntoApp xs acc)
encodeTyOntoApp (TArray r a) acc = appAssoc (tyTagCode TyTArray) (encodeNat r) (encodeTy a) acc (encodeTyOntoApp a acc)
encodeTyOntoApp (TLArray r a) acc = appAssoc (tyTagCode TyTLArray) (encodeNat r) (encodeTy a) acc (encodeTyOntoApp a acc)
encodeTyOntoApp (TIORef a)   acc = cong (tyTagCode TyTIORef ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (TIOArray a) acc = cong (tyTagCode TyTIOArray ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (TClosure k) acc = cong (tyTagCode TyTClosure ::) (rewrite appendNilRightNeutral (encodeNat k) in Refl)
encodeTyOntoApp (TMemo a)    acc = cong (tyTagCode TyTMemo ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (THolePtr a) acc = cong (tyTagCode TyTHolePtr ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (TVec n a)   acc = appAssoc (tyTagCode TyTVec) (encodeNat n) (encodeTy a) acc (encodeTyOntoApp a acc)
encodeTyOntoApp (TFin b)     acc = cong (tyTagCode TyTFin ::) (rewrite appendNilRightNeutral (encodeBits64LE b) in Refl)
encodeTyOntoApp TUnit        _   = Refl
encodeTyOntoApp TBool        _   = Refl
encodeTyOntoApp (TInt _ _)   _   = Refl
encodeTyOntoApp TF64         _   = Refl
encodeTyOntoApp TChar        _   = Refl
encodeTyOntoApp TBig         _   = Refl
encodeTyOntoApp TStr         _   = Refl
encodeTyOntoApp TBuilder     _   = Refl
encodeTyOntoApp TBuffer      _   = Refl
encodeTyOntoApp TReuseTok    _   = Refl
encodeTyOntoApp TF32         _   = Refl
encodeTyOntoApp TF16         _   = Refl
encodeTyOntoApp TBF16        _   = Refl
encodeTyOntoApp TF8E4M3      _   = Refl
encodeTyOntoApp TF8E5M2      _   = Refl
encodeTyOntoApp (TPacked4 _) _   = Refl

encodeTyElemsOntoApp []        _   = Refl
encodeTyElemsOntoApp (t :: ts) acc =
  rewrite sym (encodeTyOntoApp t (encodeTyElems ts)) in
  rewrite sym (appendAssociative (encodeTy t) (encodeTyElems ts) acc) in
  rewrite encodeTyElemsOntoApp ts acc in
  encodeTyOntoApp t (encodeTyElemsOnto ts acc)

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

0 decodeTagBoundCanon :
  {0 k : TagKind} -> {code : a -> Bits8} -> {fromCode : Bits8 -> Maybe a} ->
  (0 canon : (b : Bits8) -> (x : a) -> fromCode b = Just x -> code x = b) ->
  (bs : List Bits8) -> Yields (\(x, Element r _) => code x :: r = bs) (decodeTagBound k fromCode bs)
decodeTagBoundCanon _ [] = Failed
decodeTagBoundCanon canon (b :: bs) with (fromCode b) proof hit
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
  andThen (canonB r1) $ \(_, _), ey => Gave $ join (encA x) ex ey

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
  0 natOnlyCanon : (tag : Bits8) -> (rest : List Bits8) -> {0 tg : TyTag} ->
                   {0 ctor : Nat -> Ty} ->
                   tyTagFromCode tag = Just tg ->
                   ((k : Nat) -> (r : List Bits8) -> encodeTyOnto (ctor k) r = tyTagCode tg :: encodeNat k ++ r) ->
                   Yields (WroteTy (tag :: rest))
                     (bindE (decodeNatBound rest) $ \(k, Element r1 q) => Right (ctor k, Element r1 (LTESucc q)))
  natOnlyCanon tag rest hit shape =
    andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(k, Element r1 _), en =>
    Gave $ trans (shape k r1) (cons (tyTagFromCodeCanon tag _ hit) en)

  0 natTyCanon : (tag : Bits8) -> (rest : List Bits8) -> (rec : (ys : List Bits8) -> LT (length ys) (length (tag :: rest)) -> SizeAccessible ys) ->
                 {0 tg : TyTag} -> {0 ctor : Nat -> Ty -> Ty} ->
                 tyTagFromCode tag = Just tg ->
                 ((k : Nat) -> (a : Ty) -> (r : List Bits8) -> encodeTyOnto (ctor k a) r = tyTagCode tg :: encodeNat k ++ encodeTyOnto a r) ->
                 Yields (WroteTy (tag :: rest))
                   (bindE (decodeNatBound rest) $ \(k, Element r1 q) =>
                    bindE (decodeTyAcc r1 (rec r1 (LTESucc q))) $ \(el, Element r2 p2) =>
                    Right (ctor k el, Element r2 (transitive p2 (lteSuccRight q))))
  natTyCanon tag rest rec hit shape =
    andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(k, Element r1 q), en =>
    andThen (decodeTyAccCanon r1 (rec r1 (LTESucc q))) $ \(el, Element r2 _), et =>
    Gave $ trans (shape k el r2) (cons (tyTagFromCodeCanon tag _ hit) (trans (cong (encodeNat k ++) et) en))

  0 wrapTyCanon : (tag : Bits8) -> (rest : List Bits8) -> (rec : (ys : List Bits8) -> LT (length ys) (length (tag :: rest)) -> SizeAccessible ys) ->
                  {0 tg : TyTag} -> {0 ctor : Ty -> Ty} ->
                  tyTagFromCode tag = Just tg ->
                  ((a : Ty) -> (r : List Bits8) -> encodeTyOnto (ctor a) r = tyTagCode tg :: encodeTyOnto a r) ->
                  Yields (WroteTy (tag :: rest))
                    (bindE (decodeTyAcc rest (rec rest (LTESucc reflexive))) $ \(el, Element r1 p1) =>
                     Right (ctor el, Element r1 (lteSuccRight p1)))
  wrapTyCanon tag rest rec hit shape =
    andThen (decodeTyAccCanon rest (rec rest (LTESucc reflexive))) $ \(el, Element r1 _), et =>
    Gave $ trans (shape el r1) (cons (tyTagFromCodeCanon tag _ hit) et)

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
    _ | Just TyTInt =
      andThen (decodeTagBoundCanon widthFromCodeCanon rest) $ \(w, Element r1 _), ew =>
      andThen (decodeTagBoundCanon signedFromCodeCanon r1) $ \(_, Element _ _), es =>
      Gave $ cons (tyTagFromCodeCanon tag TyTInt hit) (trans (cong (widthCode w ::) es) ew)
    _ | Just TyTPacked4 =
      andThen (decodeTagBoundCanon packed4FromCodeCanon rest) $ \(_, Element _ _), ek =>
      Gave $ cons (tyTagFromCodeCanon tag TyTPacked4 hit) ek
    _ | Just TyTProd =
      andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(n, Element r1 q), en =>
      andThen (decodeTyListAccCanon n r1 (rec r1 (LTESucc q))) $ \(ts, Element r2 _), (len, ets) =>
      Gave $ cons (tyTagFromCodeCanon tag TyTProd hit) (trans (cong (\k => encodeNat k ++ encodeTyElemsOnto ts r2) len) (trans (cong (encodeNat n ++) ets) en))
      andThen (boundedCanon (decodeNat rest) (decodeNatCanon rest)) $ \(n, Element r1 q), en =>
      andThen (decodeTyListAccCanon n r1 (rec r1 (LTESucc q))) $ \(ts, Element r2 _), (len, ets) =>
      Gave $ cons (tyTagFromCodeCanon tag TyTProd hit) (trans (cong (\k => encodeNat k ++ encodeTyElemsOnto ts r2) len) (trans (cong (encodeNat n ++) ets) en))
    _ | Just TyTSum     = natOnlyCanon tag rest hit (\_, _ => Refl)
    _ | Just TyTClosure = natOnlyCanon tag rest hit (\_, _ => Refl)
    _ | Just TyTArray   = natTyCanon tag rest rec hit (\_, _, _ => Refl)
    _ | Just TyTLArray  = natTyCanon tag rest rec hit (\_, _, _ => Refl)
    _ | Just TyTVec     = natTyCanon tag rest rec hit (\_, _, _ => Refl)
    _ | Just TyTIORef   = wrapTyCanon tag rest rec hit (\_, _ => Refl)
    _ | Just TyTIOArray = wrapTyCanon tag rest rec hit (\_, _ => Refl)
    _ | Just TyTMemo    = wrapTyCanon tag rest rec hit (\_, _ => Refl)
    _ | Just TyTHolePtr = wrapTyCanon tag rest rec hit (\_, _ => Refl)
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

0 readTwoCanon : (tag : Bits8) -> (same : Bool) -> (bs : List Bits8) ->
                (0 tagEq : tag = if same then 3 else 4) ->
                Yields (Wrote Wire.encodeReusePlan (tag :: bs)) (readTwo (OpenReuse same) bs)
readTwoCanon tag same bs tagEq =
  andThen (decodeBits64LECanon bs) $ \(k, r1), ek =>
  andThen (decodeBits64LECanon r1) $ \(h, r2), eh =>
    Gave $ case same of
      True  => cons (sym tagEq) (join (encodeBits64LE k) ek eh)
      False => cons (sym tagEq) (join (encodeBits64LE k) ek eh)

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
      [] => implies (toUnitYields (addresses roots count fns)) $ \(), _ =>
              let eFns0 = trans (sym (appendNilRightNeutral (encodeListElems Wire.encodeFnBody fns))) eFns
                  e4 = trans (cong (\k => encodeNat k ++ encodeListElems Wire.encodeFnBody fns) lenEq) (trans (cong (encodeNat count ++) eFns0) eCount)
              in trans (cong (Wire.uirModMagic ++) (trans (cong (Wire.encodeRoots roots ++) (trans (cong (encodeList Wire.encodeSumDecl sums ++) (trans (cong (encodeList Wire.encodeClosSig families ++) e4) eClos)) eSums)) eRoots)) eMagic
      _ :: _ => Failed
  where
    0 toUnitYields : (x : Either WireError ()) -> Yields (const ()) x
    toUnitYields (Left _)   = Failed
    toUnitYields (Right ()) = Gave ()
