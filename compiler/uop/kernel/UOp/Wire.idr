-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Canonical binary UIR codec with structural block arguments.
|||
||| Defines the byte-level interchange contract between `compiler/front/` and
||| `compiler/uop/`, with total encoder/decoder pairs for every IR entity.
module UOp.Wire

import Array
import Control.WellFounded
import Data.Bits
import Data.DPair
import Data.List
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.Notation
import UOp.Arena
import UOp.Bits
import public UOp.Digits
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

%hide Linear.Notation.(.)
%default total

||| A function body has the same layout in every enclosing container.
public export
wireVersion : Bits8
wireVersion = 19

||| Closed container kinds for binary wire envelopes.
public export
data ContainerKind
  = ContainerModule
  | ContainerRequest
  | ContainerLibrary

public export
Show ContainerKind where
  show ContainerModule  = "UIRM"
  show ContainerRequest = "UIRQ"
  show ContainerLibrary = "UIRL"

public export
Eq ContainerKind where
  a == b = show a == show b

||| Closed tag domains decoded from single wire bytes.
public export
data TagKind
  = TagBool
  | TagMaybe
  | TagTy
  | TagWidth
  | TagSigned
  | TagPacked4
  | TagConst
  | TagHoleKind
  | TagFormation
  | TagReusePlan
  | TagResetMode
  | TagExtTarget
  | TagBuiltinSym
  | TagCast
  | TagGuard
  | TagCrash
  | TagAxis
  | TagAcOp
  | TagFpContract
  | TagAlloc
  | TagDrop
  | TagFrame
  | TagMemScope
  | TagCacheHint
  | TagShuffle
  | TagOp
  | TagOwnership
  | TagRgnKind
  | TagSync

public export
Show TagKind where
  show TagBool       = "bool"
  show TagMaybe      = "maybe"
  show TagTy         = "ty"
  show TagWidth      = "width"
  show TagSigned     = "signed"
  show TagPacked4    = "packed4"
  show TagConst      = "const"
  show TagHoleKind   = "hole_kind"
  show TagFormation  = "formation"
  show TagReusePlan  = "reuse_plan"
  show TagResetMode  = "reset_mode"
  show TagExtTarget  = "ext_target"
  show TagBuiltinSym = "builtin_sym"
  show TagCast       = "cast"
  show TagGuard      = "guard"
  show TagCrash      = "crash"
  show TagAxis       = "axis"
  show TagAcOp       = "acop"
  show TagFpContract = "fp_contract"
  show TagAlloc      = "alloc"
  show TagDrop       = "drop"
  show TagFrame      = "frame"
  show TagMemScope   = "mem_scope"
  show TagSync       = "sync"
  show TagCacheHint  = "cache_hint"
  show TagShuffle    = "shuffle"
  show TagOp         = "op"
  show TagOwnership  = "ownership"
  show TagRgnKind    = "rgn_kind"

public export
Eq TagKind where
  a == b = show a == show b

||| Closed binary wire decoding error sum.
public export
data WireError
  = ErrEOF
  | ErrBadMagic ContainerKind
  | ErrTrailingBytes ContainerKind
  | ErrInvalidTag TagKind Bits8
  | ErrNonCanonicalNat
  | ErrNonCanonicalInt
  | ErrNegativeZero
  | ErrNonCanonicalStr
  | ErrInvalidUnicodeScalar Integer
  | ErrNonCanonicalBits Width Integer
  | ErrNonCanonicalFin Bits64 Bits64
  | ErrEmptyFieldMask
  | ErrInvalidReductionStep AcOp Ty
  | ErrAlu AluWireErr
  | ErrNodeRead NodeReadError
  | ErrModuleIdentity AdmitError
  | ErrUnwritable ConstVal
  | ErrUnwritableFunction FnId

public export
Eq WireError where
  ErrEOF                    == ErrEOF                    = True
  ErrBadMagic a             == ErrBadMagic b             = a == b
  ErrTrailingBytes a        == ErrTrailingBytes b        = a == b
  ErrInvalidTag k1 b1       == ErrInvalidTag k2 b2       = k1 == k2 && b1 == b2
  ErrNonCanonicalNat        == ErrNonCanonicalNat        = True
  ErrNonCanonicalInt        == ErrNonCanonicalInt        = True
  ErrNegativeZero           == ErrNegativeZero           = True
  ErrNonCanonicalStr        == ErrNonCanonicalStr        = True
  ErrInvalidUnicodeScalar a == ErrInvalidUnicodeScalar b = a == b
  ErrNonCanonicalBits w1 n1 == ErrNonCanonicalBits w2 n2 = w1 == w2 && n1 == n2
  ErrNonCanonicalFin b1 v1  == ErrNonCanonicalFin b2 v2  = b1 == b2 && v1 == v2
  ErrEmptyFieldMask         == ErrEmptyFieldMask         = True
  ErrInvalidReductionStep a1 t1 == ErrInvalidReductionStep a2 t2 = a1 == a2 && t1 == t2
  ErrAlu a                  == ErrAlu b                  = a == b
  ErrNodeRead a             == ErrNodeRead b             = a == b
  ErrModuleIdentity a       == ErrModuleIdentity b       = a == b
  ErrUnwritable a           == ErrUnwritable b           = a == b
  ErrUnwritableFunction a   == ErrUnwritableFunction b   = a == b
  _                         == _                         = False

public export
Show WireError where
  show ErrEOF                      = "unexpected EOF reading wire stream"
  show (ErrBadMagic k)             = "invalid " ++ show k ++ " magic or version"
  show (ErrTrailingBytes k)        = "trailing bytes after " ++ show k
  show (ErrInvalidTag k b)         = "invalid " ++ show k ++ " tag " ++ show b
  show ErrNonCanonicalNat          = "noncanonical uleb128"
  show ErrNonCanonicalInt          = "noncanonical integer magnitude"
  show ErrNegativeZero             = "negative zero"
  show ErrNonCanonicalStr          = "noncanonical string"
  show (ErrInvalidUnicodeScalar u) = "invalid Unicode scalar value: " ++ show u
  show (ErrNonCanonicalBits w n)   = "noncanonical " ++ show w ++ "-bit literal: " ++ show n
  show (ErrNonCanonicalFin b v)    = "invalid Fin<" ++ show b ++ "> literal: " ++ show v
  show ErrEmptyFieldMask           = "empty field mask"
  show (ErrInvalidReductionStep ac t) = "invalid reduction combiner " ++ acOpName ac ++ " for " ++ show t
  show (ErrAlu e)                  = show e
  show (ErrNodeRead e)             = show e
  show (ErrUnwritable _)           = "a constant would be read back as another"
  show (ErrUnwritableFunction fn)  = "invalid function ordinal f" ++ show fn
  show (ErrModuleIdentity err) = show err

||| Definitional `Either` bind so structural codec round-trip proofs reduce
||| directly without dictionary-passing overhead.
public export
bindE : Either e a -> (a -> Either e b) -> Either e b
bindE (Left e)  _ = Left e
bindE (Right x) f = f x

||| Consumes exactly `pref`, or fails with `other`.
public export
readWirePrefix : (other : WireError) -> (pref, bs : List Bits8) -> Either WireError (List Bits8)
readWirePrefix _ [] bytes = Right bytes
readWirePrefix other (_ :: _) [] = Left other
readWirePrefix other (x :: xs) (b :: bs) =
  case decEq x b of
    Yes _ => readWirePrefix other xs bs
    No  _ => Left other

||| What a decoder promises of its answer, if it gives one.
public export
data Yields : (a -> Type) -> Either e a -> Type where
  Failed : Yields p (Left err)
  Gave   : {0 a : Type} -> {0 p : a -> Type} -> {0 x : a} -> (0 ok : p x) -> Yields p (Right x)

public export
0 andThen : Yields p m -> ((x : a) -> p x -> Yields q (k x)) -> Yields q (bindE m k)
andThen Failed    _ = Failed
andThen (Gave ok) f = f _ ok

export
0 implies : Yields p m -> ((x : a) -> p x -> q x) -> Yields q m
implies Failed    _ = Failed
implies (Gave ok) f = Gave (f _ ok)

export
0 cons : {0 x, y : Bits8} -> {0 xs, ys : List Bits8} -> x = y -> xs = ys -> x :: xs = y :: ys
cons Refl Refl = Refl

public export
Wrote : (a -> List Bits8) -> List Bits8 -> (a, List Bits8) -> Type
Wrote enc bs (x, rest) = enc x ++ rest = bs

||| Whatever `dec` answers is written back as the very bytes it took.
public export
Canonical : (a -> List Bits8) -> (List Bits8 -> Either WireError (a, List Bits8)) -> Type
Canonical enc dec = (bs : List Bits8) -> Yields (Wrote enc bs) (dec bs)

public export
0 readWirePrefixCanon : (other : WireError) -> (pref, bs : List Bits8) ->
                        Yields (\rest => pref ++ rest = bs) (readWirePrefix other pref bs)
readWirePrefixCanon _ [] _ = Gave Refl
readWirePrefixCanon _ (_ :: _) [] = Failed
readWirePrefixCanon other (x :: xs) (b :: bs) with (decEq x b)
  _ | No _   = Failed
  _ | Yes eq = implies (readWirePrefixCanon other xs bs) $ \_, ok => cons eq ok

0 readWirePrefixLaw : (other : WireError) -> (pref, rest : List Bits8) ->
                      readWirePrefix other pref (pref ++ rest) = Right rest
readWirePrefixLaw _ [] _ = Refl
readWirePrefixLaw other (x :: xs) rest with (decEq x x)
  _ | Yes _ = readWirePrefixLaw other xs rest
  _ | No neq = void (neq Refl)

||| Evidence that is not read at run time.
public export
data Proven : Type -> Type where
  Because : (0 evidence : p) -> Proven p

||| What `enc` writes for `x`, `dec` reads back as `x`, whatever follows it.
public export
data Reads : (a -> List Bits8) -> (List Bits8 -> Either WireError (a, List Bits8)) -> a -> Type where
  Back : (0 law : (rest : List Bits8) -> dec (enc x ++ rest) = Right (x, rest)) -> Reads enc dec x

export
0 back : {0 enc : a -> List Bits8} -> Reads enc dec x -> (rest : List Bits8) -> dec (enc x ++ rest) = Right (x, rest)
back (Back law) = law

||| No program can prove `cast (cast c) = c` for a variable `c` of a primitive
||| type, whose operations do not reduce on it. For the value at hand the
||| two sides are compared, and the comparison is the evidence.
export
agree : DecEq a => WireError -> (x, y : a) -> Either WireError (Proven (x = y))
agree err x y = case decEq x y of
  Yes same => Right (Because same)
  No _     => Left err

-- Primitive byte-stream codecs (abstract `export` for numeric primitives)

public export
encodeByte : Bits8 -> List Bits8
encodeByte b = [b]

public export
decodeByte : List Bits8 -> Either WireError (Bits8, List Bits8)
decodeByte []        = Left ErrEOF
decodeByte (b :: bs) = Right (b, bs)

public export
encodeBool : Bool -> List Bits8
encodeBool False = [0]
encodeBool True  = [1]

public export
decodeBool : List Bits8 -> Either WireError (Bool, List Bits8)
decodeBool [] = Left ErrEOF
decodeBool (b :: bs) =
  case decEq b 0 of
    Yes _ => Right (False, bs)
    No  _ => case decEq b 1 of
      Yes _ => Right (True, bs)
      No  _ => Left (ErrInvalidTag TagBool b)

0 decodeBoolLaw : (x : Bool) -> (rest : List Bits8) -> decodeBool (encodeBool x ++ rest) = Right (x, rest)
decodeBoolLaw False _ = Refl
decodeBoolLaw True  _ = Refl

-- A leaf is decoded by guessing its value and then consuming exactly the
-- bytes that value is written as. No other spelling of it is accepted, and
-- each guess carries the error that names the other spellings.

public export
readAs : (a -> List Bits8) -> Either WireError (a, WireError) -> List Bits8 -> Either WireError (a, List Bits8)
readAs enc guess bs =
  bindE guess $ \(x, other) =>
  bindE (readWirePrefix other (enc x) bs) $ \rest =>
  Right (x, rest)

export
0 readAsLaw : {0 other : WireError} -> (enc : a -> List Bits8) -> (x : a) -> (rest : List Bits8) ->
              guess = Right (x, other) -> readAs enc guess (enc x ++ rest) = Right (x, rest)
readAsLaw enc x rest Refl = rewrite readWirePrefixLaw other (enc x) rest in Refl

export
0 readAsCanon : (enc : a -> List Bits8) -> (guess : Either WireError (a, WireError)) ->
                Canonical enc (readAs enc guess)
readAsCanon _ (Left _) _ = Failed
readAsCanon enc (Right (x, other)) bs = andThen (readWirePrefixCanon other (enc x) bs) $ \_, ok => Gave ok

-- Digits spell a number unless the bytes end first.
spelled : Maybe t -> (t -> (a, WireError)) -> Either WireError (a, WireError)
spelled Nothing  _ = Left ErrEOF
spelled (Just n) f = Right (f n)

export
decodeNat : List Bits8 -> Either WireError (Nat, List Bits8)
decodeNat bs = readAs encodeNat (spelled (readNat bs) (, ErrNonCanonicalNat)) bs

public export
encodeId : Id space -> List Bits8
encodeId u = encodeNat u.ordinal

export
decodeId : List Bits8 -> Either WireError (Id space, List Bits8)
decodeId bs = bindE (decodeNat bs) $ \(n, rest) => Right (idAt n, rest)

export
0 decodeNatLaw : (n : _) -> (rest : List Bits8) -> decodeNat (encodeNat n ++ rest) = Right (n, rest)
decodeNatLaw n rest = readAsLaw encodeNat n rest (cong (`spelled` (, ErrNonCanonicalNat)) (readNatLaw n rest))

export
nat : (n : Nat) -> Reads Digits.encodeNat Wire.decodeNat n
nat n = Back (decodeNatLaw n)

export
natReads : (n : Nat) -> Either WireError (Reads Digits.encodeNat Wire.decodeNat n)
natReads n = Right (nat n)

export
0 decodeNatCanon : Canonical Digits.encodeNat Wire.decodeNat
decodeNatCanon bs = readAsCanon encodeNat _ bs

export
0 decodeIdLaw : (u : Id space) -> (rest : List Bits8) -> decodeId (encodeId u ++ rest) = Right (u, rest)
decodeIdLaw u rest = rewrite decodeNatLaw u.ordinal rest in cong (\v => Right (v, rest)) (ordinalInjective Refl)

export
ident : (u : Id space) -> Reads Wire.encodeId Wire.decodeId u
ident u = Back (decodeIdLaw u)

export
idReads : (u : Id space) -> Either WireError (Reads Wire.encodeId Wire.decodeId u)
idReads u = Right (ident u)

export
0 decodeIdCanon : Canonical Wire.encodeId Wire.decodeId
decodeIdCanon bs = andThen (decodeNatCanon bs) $ \(_, _), ok => Gave ok

export
encodeBits64LE : Bits64 -> List Bits8
encodeBits64LE v = encodeBytes 8 (cast v)

readBits64LE : List Bits8 -> Either WireError (Bits64, WireError)
readBits64LE bs = spelled (readBytes 8 bs) $ \n => (cast n, ErrNonCanonicalBits W64 (cast n))

export
decodeBits64LE : List Bits8 -> Either WireError (Bits64, List Bits8)
decodeBits64LE bs = readAs encodeBits64LE (readBits64LE bs) bs

export
0 decodeBits64LECanon : Canonical Wire.encodeBits64LE Wire.decodeBits64LE
decodeBits64LECanon bs = readAsCanon encodeBits64LE _ bs

||| A leaf's decoding with the erased witness that no byte was added, so nested
||| decoders recurse by well-founded induction on `SizeAccessible` with zero fuel.
public export
bounded : (0 enc : a -> List Bits8) -> (0 bs : List Bits8) -> (res : Either WireError (a, List Bits8)) ->
          (0 canon : Yields (Wrote enc bs) res) ->
          Either WireError (a, Subset (List Bits8) (\r => LTE (length r) (length bs)))
bounded _   _  (Left err)     _     = Left err
bounded enc bs (Right (x, r)) canon = Right (x, Element r (within canon))
  where
    0 shorter : (pref : List Bits8) -> {0 all : List Bits8} -> pref ++ r = all -> LTE (length r) (length all)
    shorter []          Refl = reflexive
    shorter (_ :: pref) Refl = lteSuccRight (shorter pref Refl)

    0 within : Yields (Wrote enc bs) (the (Either WireError (a, List Bits8)) (Right (x, r))) -> LTE (length r) (length bs)
    within (Gave ok) = shorter (enc x) ok

export
0 boundedCanon : (res : Either WireError (a, List Bits8)) -> (ok : Yields (Wrote enc bs) res) ->
                 Yields (\(x, Element rest _) => enc x ++ rest = bs) (bounded enc bs res ok)
boundedCanon (Left _)       _         = Failed
boundedCanon (Right (_, _)) (Gave ok) = Gave ok

public export
decodeNatBound : (bs : List Bits8) -> Either WireError (Nat, Subset (List Bits8) (\r => LTE (length r) (length bs)))
decodeNatBound bs = bounded encodeNat bs (decodeNat bs) (decodeNatCanon bs)

public export
decodeBits64LEBound : (bs : List Bits8) ->
                      Either WireError (Bits64, Subset (List Bits8) (\r => LTE (length r) (length bs)))
decodeBits64LEBound bs = bounded encodeBits64LE bs (decodeBits64LE bs) (decodeBits64LECanon bs)

||| The integer of a sign and a magnitude.
public export
signed : (negative : Bool) -> (magnitude : Nat) -> Integer
signed negative magnitude = if negative then negate (cast magnitude) else cast magnitude

export
encodeInteger : Integer -> List Bits8
encodeInteger x =
  let bs = encodeMagnitude (cast (abs x))
  in encodeBool (x < 0) ++ encodeNat (length bs) ++ bs

-- Zero has an empty magnitude and a positive sign.
readInteger : List Bits8 -> Either WireError (Integer, WireError)
readInteger bs =
  bindE (decodeBool bs) $ \(negative, bs1) =>
  bindE (decodeNat bs1) $ \(count, bs2) =>
  spelled (readBytes count bs2) $ \magnitude =>
  (signed negative magnitude, if count == 0 then ErrNegativeZero else ErrNonCanonicalInt)

export
decodeInteger : List Bits8 -> Either WireError (Integer, List Bits8)
decodeInteger bs = readAs encodeInteger (readInteger bs) bs

export
0 decodeIntegerCanon : Canonical Wire.encodeInteger Wire.decodeInteger
decodeIntegerCanon bs = readAsCanon encodeInteger _ bs

export
encodeChar : Char -> List Bits8
encodeChar c = encodeNat (cast c)

-- A number that is no Unicode scalar value casts to another's character.
scalar : Nat -> List Bits8 -> Either WireError (Char, List Bits8)
scalar cp rest =
  let c : Char = cast cp
  in if cast c == cp then Right (c, rest) else Left (ErrInvalidUnicodeScalar (cast cp))

export
decodeChar : List Bits8 -> Either WireError (Char, List Bits8)
decodeChar bs = bindE (decodeNat bs) $ \(cp, rest) => scalar cp rest

0 scalarCanon : (cp : _) -> (rest : List Bits8) -> encodeNat cp ++ rest = bs ->
                Yields (Wrote Wire.encodeChar bs) (scalar cp rest)
scalarCanon cp rest ok with (the _ (cast (the Char (cast cp))) == cp) proof agree
  _ | False = Failed
  _ | True  = Gave (trans (cong (\n => encodeNat n ++ rest) (equalNatSound _ cp agree)) ok)

export
0 decodeCharCanon : Canonical Wire.encodeChar Wire.decodeChar
decodeCharCanon bs = andThen (decodeNatCanon bs) $ \(cp, rest), ok => scalarCanon cp rest ok

export
bits64Reads : (b : Bits64) -> Either WireError (Reads Wire.encodeBits64LE Wire.decodeBits64LE b)
bits64Reads b = do
  Because same <- agree (ErrUnwritable (CF64 b)) (cast (kept 8 (cast b))) b
  Right (Back (\rest =>
    readAsLaw {guess = readBits64LE (encodeBits64LE b ++ rest)} encodeBits64LE b rest $
    rewrite readBytesLaw 8 (cast b) rest in
    cong (\w => Right (w, ErrNonCanonicalBits W64 (cast (kept 8 (cast b))))) same))

0 readIntegerLaw : (negative : Bool) -> (n : _) -> (rest : List Bits8) ->
                   let bs = encodeMagnitude n; count = length bs in
                   readInteger ((encodeBool negative ++ encodeNat count ++ bs) ++ rest) =
                   Right (signed negative n, if count == 0 then ErrNegativeZero else ErrNonCanonicalInt)
readIntegerLaw negative n rest =
  rewrite sym (appendAssociative (encodeBool negative) (encodeNat (length (encodeMagnitude n)) ++ encodeMagnitude n) rest) in
  rewrite sym (appendAssociative (encodeNat (length (encodeMagnitude n))) (encodeMagnitude n) rest) in
  rewrite decodeBoolLaw negative (encodeNat (length (encodeMagnitude n)) ++ encodeMagnitude n ++ rest) in
  rewrite decodeNatLaw (length (encodeMagnitude n)) (encodeMagnitude n ++ rest) in
  rewrite magnitudeLaw n rest in Refl

export
integerReads : (i : Integer) -> Either WireError (Reads Wire.encodeInteger Wire.decodeInteger i)
integerReads i = do
  Because same <- agree (ErrUnwritable (CBig i)) (signed (i < 0) (cast (abs i))) i
  Right (Back (\rest => readAsLaw encodeInteger i rest $
    trans (readIntegerLaw (i < 0) (cast (abs i)) rest) (rewrite same in Refl)))

export
charReads : (c : Char) -> Either WireError (Reads Wire.encodeChar Wire.decodeChar c)
charReads c = do
  Because same <- agree (ErrUnwritable (CChar c)) (cast (the Nat (cast c))) c
  Right (Back (\rest =>
    rewrite decodeNatLaw (cast c) rest in
    rewrite same in rewrite equalNatSelf (cast c) in Refl))

public export
encodeListElems : (a -> List Bits8) -> List a -> List Bits8
encodeListElems _ []        = []
encodeListElems f (x :: xs) = f x ++ encodeListElems f xs

public export
encodeList : (a -> List Bits8) -> List a -> List Bits8
encodeList f xs = encodeNat (length xs) ++ encodeListElems f xs

public export
decodeListElems : (List Bits8 -> Either e (a, List Bits8)) ->
                  Nat -> List Bits8 -> Either e (List a, List Bits8)
decodeListElems _ Z     r = Right ([], r)
decodeListElems f (S k) r =
  bindE (f r) $ \(x, r1) =>
  bindE (decodeListElems f k r1) $ \(xs, r2) =>
  Right (x :: xs, r2)

public export
decodeList : (List Bits8 -> Either WireError (a, List Bits8)) ->
             List Bits8 -> Either WireError (List a, List Bits8)
decodeList f bs =
  bindE (decodeNat bs) $ \(n, rest) =>
  decodeListElems f n rest

public export
encodeString : String -> List Bits8
encodeString s = encodeList encodeChar (unpack s)

public export
decodeString : List Bits8 -> Either WireError (String, List Bits8)
decodeString bs =
  readAs encodeString (bindE (decodeList decodeChar bs) $ \r => Right (pack (fst r), ErrNonCanonicalStr)) bs

public export
encodePair : (a -> List Bits8) -> (b -> List Bits8) -> (a, b) -> List Bits8
encodePair fa fb (x, y) = fa x ++ fb y

public export
decodePair : (List Bits8 -> Either e (a, List Bits8)) ->
             (List Bits8 -> Either e (b, List Bits8)) ->
             List Bits8 -> Either e ((a, b), List Bits8)
decodePair fa fb bs =
  bindE (fa bs) $ \(x, bs1) =>
  bindE (fb bs1) $ \(y, bs2) =>
  Right ((x, y), bs2)

public export
encodeMaybe : (a -> List Bits8) -> Maybe a -> List Bits8
encodeMaybe _ Nothing  = [0]
encodeMaybe f (Just x) = 1 :: f x

public export
decodeMaybe : (List Bits8 -> Either WireError (a, List Bits8)) ->
              List Bits8 -> Either WireError (Maybe a, List Bits8)
decodeMaybe _ [] = Left ErrEOF
decodeMaybe f (b :: bs) =
  case decEq b 0 of
    Yes _ => Right (Nothing, bs)
    No  _ => case decEq b 1 of
      Yes _ => bindE (f bs) $ \(x, rest) => Right (Just x, rest)
      No  _ => Left (ErrInvalidTag TagMaybe b)

-- Enum wire codecs (single-source via `UOp.Bits`, `UOp.ExtSym`, `UOp.Op`)

public export
decodeTagBound : TagKind -> (Bits8 -> Maybe a) -> (bs : List Bits8) ->
                 Either WireError (a, Subset (List Bits8) (\r => LT (length r) (length bs)))
decodeTagBound _ _ [] = Left ErrEOF
decodeTagBound k f (b :: rest) = case f b of
  Nothing => Left (ErrInvalidTag k b)
  Just x  => Right (x, Element rest (LTESucc reflexive))

public export
decodeTag : TagKind -> (Bits8 -> Maybe a) -> List Bits8 -> Either WireError (a, List Bits8)
decodeTag k f bs = case decodeTagBound k f bs of
  Left err               => Left err
  Right (x, Element r _) => Right (x, r)

public export
encodeTag : (a -> Bits8) -> a -> List Bits8
encodeTag code x = [code x]

public export
encodeIso : (b -> a) -> (a -> List Bits8) -> b -> List Bits8
encodeIso to enc x = enc (to x)

public export
decodeIso : (a -> b) -> (List Bits8 -> Either e (a, List Bits8)) ->
            List Bits8 -> Either e (b, List Bits8)
decodeIso from dec bs = bindE (dec bs) $ \(x, rest) => Right (from x, rest)

public export
decodeNullary : a -> List Bits8 -> Either e (a, List Bits8)
decodeNullary x rest = Right (x, rest)

public export
decode2 : (a -> b -> c) -> (List Bits8 -> Either e (a, List Bits8)) ->
          (List Bits8 -> Either e (b, List Bits8)) -> List Bits8 -> Either e (c, List Bits8)
decode2 mk da db = decodeIso (\(MkPair x y) => mk x y) (decodePair da db)

public export
decode3 : (a -> b -> c -> d) -> (List Bits8 -> Either e (a, List Bits8)) ->
          (List Bits8 -> Either e (b, List Bits8)) -> (List Bits8 -> Either e (c, List Bits8)) ->
          List Bits8 -> Either e (d, List Bits8)
decode3 mk da db dc = decodeIso (\(MkPair x (MkPair y z)) => mk x y z) (decodePair da (decodePair db dc))

||| Canonical single-byte wire tags for the 26 closed `Ty` constructors.
public export
data TyTag
  = TyTUnit | TyTBool | TyTInt | TyTF64 | TyTChar | TyTBig | TyTStr | TyTBuilder
  | TyTSum | TyTProd | TyTArray | TyTLArray | TyTBuffer | TyTIORef | TyTIOArray
  | TyTClosure | TyTMemo | TyTHolePtr | TyTReuseTok | TyTF32 | TyTF16 | TyTBF16
  | TyTF8E4M3 | TyTF8E5M2 | TyTPacked4 | TyTVec | TyTFin

public export
tyTagCode : TyTag -> Bits8
tyTagCode TyTUnit     = 0
tyTagCode TyTBool     = 1
tyTagCode TyTInt      = 2
tyTagCode TyTF64      = 3
tyTagCode TyTChar     = 4
tyTagCode TyTBig      = 5
tyTagCode TyTStr      = 6
tyTagCode TyTBuilder  = 7
tyTagCode TyTSum      = 9
tyTagCode TyTProd     = 10
tyTagCode TyTArray    = 11
tyTagCode TyTLArray   = 12
tyTagCode TyTBuffer   = 13
tyTagCode TyTIORef    = 14
tyTagCode TyTIOArray  = 15
tyTagCode TyTClosure  = 16
tyTagCode TyTMemo     = 17
tyTagCode TyTHolePtr  = 18
tyTagCode TyTReuseTok = 19
tyTagCode TyTF32      = 21
tyTagCode TyTF16      = 22
tyTagCode TyTBF16     = 23
tyTagCode TyTF8E4M3   = 24
tyTagCode TyTF8E5M2   = 25
tyTagCode TyTPacked4  = 26
tyTagCode TyTVec      = 27
tyTagCode TyTFin      = 28

public export
allTyTags : List TyTag
allTyTags =
  [ TyTUnit, TyTBool, TyTInt, TyTF64, TyTChar, TyTBig, TyTStr, TyTBuilder
  , TyTSum, TyTProd, TyTArray, TyTLArray, TyTBuffer, TyTIORef, TyTIOArray
  , TyTClosure, TyTMemo, TyTHolePtr, TyTReuseTok, TyTF32, TyTF16, TyTBF16
  , TyTF8E4M3, TyTF8E5M2, TyTPacked4, TyTVec, TyTFin
  ]

public export
tyTagFromCode : Bits8 -> Maybe TyTag
tyTagFromCode = decodeCodeTable tyTagCode allTyTags

public export
0 tyTagFromCodeCanon : (b : Bits8) -> (k : TyTag) -> tyTagFromCode b = Just k -> tyTagCode k = b
tyTagFromCodeCanon = decodeCodeTableCanon tyTagCode allTyTags

public export
0 ownershipFromCodeCanon : (b : Bits8) -> (m : OwnershipMode) -> ownershipFromCode b = Just m -> ownershipCode m = b
ownershipFromCodeCanon = decodeCodeTableCanon ownershipCode ownershipModes

||| Linear-time difference-list `Ty` encoder (exhaustive over all 26 constructors).
public export
encodeTyOnto : Ty -> List Bits8 -> List Bits8
public export
encodeTyElemsOnto : List Ty -> List Bits8 -> List Bits8

encodeTyOnto TUnit         acc = tyTagCode TyTUnit :: acc
encodeTyOnto TBool         acc = tyTagCode TyTBool :: acc
encodeTyOnto (TInt w s)    acc = tyTagCode TyTInt :: widthCode w :: signedCode s :: acc
encodeTyOnto TF64          acc = tyTagCode TyTF64 :: acc
encodeTyOnto TChar         acc = tyTagCode TyTChar :: acc
encodeTyOnto TBig          acc = tyTagCode TyTBig :: acc
encodeTyOnto TStr          acc = tyTagCode TyTStr :: acc
encodeTyOnto TBuilder      acc = tyTagCode TyTBuilder :: acc
encodeTyOnto (TSum k)      acc = tyTagCode TyTSum :: encodeNat k ++ acc
encodeTyOnto (TProd xs)    acc = tyTagCode TyTProd :: encodeNat (length xs) ++ encodeTyElemsOnto xs acc
encodeTyOnto (TArray r a)  acc = tyTagCode TyTArray :: encodeNat r ++ encodeTyOnto a acc
encodeTyOnto (TLArray r a) acc = tyTagCode TyTLArray :: encodeNat r ++ encodeTyOnto a acc
encodeTyOnto TBuffer       acc = tyTagCode TyTBuffer :: acc
encodeTyOnto (TIORef a)    acc = tyTagCode TyTIORef :: encodeTyOnto a acc
encodeTyOnto (TIOArray a)  acc = tyTagCode TyTIOArray :: encodeTyOnto a acc
encodeTyOnto (TClosure k)  acc = tyTagCode TyTClosure :: encodeNat k ++ acc
encodeTyOnto (TMemo a)     acc = tyTagCode TyTMemo :: encodeTyOnto a acc
encodeTyOnto (THolePtr a)  acc = tyTagCode TyTHolePtr :: encodeTyOnto a acc
encodeTyOnto TReuseTok     acc = tyTagCode TyTReuseTok :: acc
encodeTyOnto TF32          acc = tyTagCode TyTF32 :: acc
encodeTyOnto TF16          acc = tyTagCode TyTF16 :: acc
encodeTyOnto TBF16         acc = tyTagCode TyTBF16 :: acc
encodeTyOnto TF8E4M3       acc = tyTagCode TyTF8E4M3 :: acc
encodeTyOnto TF8E5M2       acc = tyTagCode TyTF8E5M2 :: acc
encodeTyOnto (TPacked4 k)  acc = tyTagCode TyTPacked4 :: packed4Code k :: acc
encodeTyOnto (TVec n a)    acc = tyTagCode TyTVec :: encodeNat n ++ encodeTyOnto a acc
encodeTyOnto (TFin b)      acc = tyTagCode TyTFin :: encodeBits64LE b ++ acc

encodeTyElemsOnto []        acc = acc
encodeTyElemsOnto (t :: ts) acc = encodeTyOnto t (encodeTyElemsOnto ts acc)

public export
encodeTy : Ty -> List Bits8
encodeTy t = encodeTyOnto t []

public export
encodeTyElems : List Ty -> List Bits8
encodeTyElems ts = encodeTyElemsOnto ts []

public export
0 encodeTyOntoApp : (t : Ty) -> (acc : List Bits8) -> encodeTy t ++ acc = encodeTyOnto t acc
public export
0 encodeTyElemsOntoApp : (ts : List Ty) -> (acc : List Bits8) -> encodeTyElems ts ++ acc = encodeTyElemsOnto ts acc

0 tyAppAssoc : (t : Bits8) -> (x, y, acc : List Bits8) -> {0 z : List Bits8} -> y ++ acc = z -> t :: ((x ++ y) ++ acc) = t :: (x ++ z)
tyAppAssoc t x y acc eq = cong (t ::) (trans (sym (appendAssociative x y acc)) (cong (x ++) eq))

encodeTyOntoApp (TSum k) acc = cong (tyTagCode TyTSum ::) (rewrite appendNilRightNeutral (encodeNat k) in Refl)
encodeTyOntoApp (TProd xs) acc = tyAppAssoc (tyTagCode TyTProd) (encodeNat (length xs)) (encodeTyElems xs) acc (encodeTyElemsOntoApp xs acc)
encodeTyOntoApp (TArray r a) acc = tyAppAssoc (tyTagCode TyTArray) (encodeNat r) (encodeTy a) acc (encodeTyOntoApp a acc)
encodeTyOntoApp (TLArray r a) acc = tyAppAssoc (tyTagCode TyTLArray) (encodeNat r) (encodeTy a) acc (encodeTyOntoApp a acc)
encodeTyOntoApp (TIORef a)   acc = cong (tyTagCode TyTIORef ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (TIOArray a) acc = cong (tyTagCode TyTIOArray ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (TClosure k) acc = cong (tyTagCode TyTClosure ::) (rewrite appendNilRightNeutral (encodeNat k) in Refl)
encodeTyOntoApp (TMemo a)    acc = cong (tyTagCode TyTMemo ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (THolePtr a) acc = cong (tyTagCode TyTHolePtr ::) (encodeTyOntoApp a acc)
encodeTyOntoApp (TVec n a)   acc = tyAppAssoc (tyTagCode TyTVec) (encodeNat n) (encodeTy a) acc (encodeTyOntoApp a acc)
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

mutual
  ||| Fuel-free well-founded `Ty` decoder consuming strictly >= 1 byte per `Ty`.
  ||| Both `SizeAccessible` and `Subset`'s proof are quantity-0 (erased at runtime),
  ||| so decoding a `Ty` is O(|encoded Ty|) without ever scanning the remaining stream.
  public export
  decodeTyAcc : (bs : List Bits8) -> (0 _ : SizeAccessible bs) ->
                Either WireError (Ty, Subset (List Bits8) (\r => LT (length r) (length bs)))

  public export
  decodeTyListAcc : (n : Nat) -> (bs : List Bits8) -> (0 _ : SizeAccessible bs) ->
                    Either WireError (List Ty, Subset (List Bits8) (\r => LTE (length r) (length bs)))

  public export
  decodeUnaryTy : (Ty -> Ty) -> (0 tag : Bits8) -> (rest : List Bits8) -> (0 _ : SizeAccessible (tag :: rest)) ->
                  Either WireError (Ty, Subset (List Bits8) (\r => LT (length r) (length (tag :: rest))))
  decodeUnaryTy mk _ rest (Access rec) =
    bindE (decodeTyAcc rest (rec rest (LTESucc reflexive))) $ \(el, Element r1 p1) =>
    Right (mk el, Element r1 (lteSuccRight p1))

  public export
  decodeNatArgTy : (Nat -> Ty -> Ty) -> (0 tag : Bits8) -> (rest : List Bits8) -> (0 _ : SizeAccessible (tag :: rest)) ->
                   Either WireError (Ty, Subset (List Bits8) (\r => LT (length r) (length (tag :: rest))))
  decodeNatArgTy mk _ rest (Access rec) =
    bindE (decodeNatBound rest) $ \(n, Element r1 q) =>
    bindE (decodeTyAcc r1 (rec r1 (LTESucc q))) $ \(el, Element r2 p2) =>
    Right (mk n el, Element r2 (transitive p2 (lteSuccRight q)))

  decodeTyAcc [] _ = Left ErrEOF
  decodeTyAcc (tag :: rest) acc@(Access rec) =
    case tyTagFromCode tag of
      Nothing => Left (ErrInvalidTag TagTy tag)
      Just TyTUnit => Right (TUnit, Element rest (LTESucc reflexive))
      Just TyTBool => Right (TBool, Element rest (LTESucc reflexive))
      Just TyTInt =>
        bindE (decodeTagBound TagWidth widthFromCode rest) $ \(w, Element r1 q1) =>
        bindE (decodeTagBound TagSigned signedFromCode r1) $ \(s, Element r2 q2) =>
        Right (TInt w s, Element r2 (transitive q2 (lteSuccRight (lteSuccLeft q1))))
      Just TyTF64     => Right (TF64, Element rest (LTESucc reflexive))
      Just TyTChar    => Right (TChar, Element rest (LTESucc reflexive))
      Just TyTBig     => Right (TBig, Element rest (LTESucc reflexive))
      Just TyTStr     => Right (TStr, Element rest (LTESucc reflexive))
      Just TyTBuilder => Right (TBuilder, Element rest (LTESucc reflexive))
      Just TyTSum =>
        bindE (decodeNatBound rest) $ \(sid, Element r1 q) =>
        Right (TSum sid, Element r1 (LTESucc q))
      Just TyTProd =>
        bindE (decodeNatBound rest) $ \(n, Element r1 q) =>
        bindE (decodeTyListAcc n r1 (rec r1 (LTESucc q))) $ \(ts, Element r2 q2) =>
        Right (TProd ts, Element r2 (LTESucc (transitive q2 q)))
      Just TyTArray   => decodeNatArgTy TArray tag rest acc
      Just TyTLArray  => decodeNatArgTy TLArray tag rest acc
      Just TyTBuffer  => Right (TBuffer, Element rest (LTESucc reflexive))
      Just TyTIORef   => decodeUnaryTy TIORef tag rest acc
      Just TyTIOArray => decodeUnaryTy TIOArray tag rest acc
      Just TyTClosure =>
        bindE (decodeNatBound rest) $ \(cid, Element r1 q) =>
        Right (TClosure cid, Element r1 (LTESucc q))
      Just TyTMemo    => decodeUnaryTy TMemo tag rest acc
      Just TyTHolePtr => decodeUnaryTy THolePtr tag rest acc
      Just TyTReuseTok => Right (TReuseTok, Element rest (LTESucc reflexive))
      Just TyTF32      => Right (TF32, Element rest (LTESucc reflexive))
      Just TyTF16      => Right (TF16, Element rest (LTESucc reflexive))
      Just TyTBF16     => Right (TBF16, Element rest (LTESucc reflexive))
      Just TyTF8E4M3   => Right (TF8E4M3, Element rest (LTESucc reflexive))
      Just TyTF8E5M2   => Right (TF8E5M2, Element rest (LTESucc reflexive))
      Just TyTPacked4 =>
        bindE (decodeTagBound TagPacked4 packed4FromCode rest) $ \(k, Element r1 q1) =>
        Right (TPacked4 k, Element r1 (lteSuccRight q1))
      Just TyTVec => decodeNatArgTy TVec tag rest acc
      Just TyTFin =>
        bindE (decodeBits64LEBound rest) $ \(b, Element r1 q) =>
        if isValidFinBound b
          then Right (TFin b, Element r1 (LTESucc q))
          else Left (ErrNonCanonicalFin b 0)

  decodeTyListAcc Z bs _ = Right ([], Element bs reflexive)
  decodeTyListAcc (S n) bs acc@(Access rec) =
    bindE (decodeTyAcc bs acc) $ \(t, Element r1 p1) =>
    bindE (decodeTyListAcc n r1 (rec r1 p1)) $ \(ts, Element r2 q2) =>
    Right (t :: ts, Element r2 (transitive q2 (lteSuccLeft p1)))

public export
decodeTy : List Bits8 -> Either WireError (Ty, List Bits8)
decodeTy bs =
  bindE (decodeTyAcc bs (sizeAccessible bs)) $ \(t, Element r _) =>
  Right (t, r)

-- Loc, ConstVal, HoleKind, instruction fields

public export
encodeLoc : Loc -> List Bits8
encodeLoc = encodeIso (\l => MkPair l.file (MkPair l.line l.col)) (encodePair encodeString (encodePair encodeNat encodeNat))

public export
decodeLoc : List Bits8 -> Either WireError (Loc, List Bits8)
decodeLoc = decode3 MkLoc decodeString decodeNat decodeNat

public export
data ConstTag = CTUnit | CTBool | CTBits | CTF64 | CTChar | CTBig | CTStr | CTAtom | CTFin

public export
constTagCode : ConstTag -> Bits8
constTagCode CTUnit = 0
constTagCode CTBool = 1
constTagCode CTBits = 2
constTagCode CTF64  = 3
constTagCode CTChar = 4
constTagCode CTBig  = 5
constTagCode CTStr  = 6
constTagCode CTAtom = 7
constTagCode CTFin  = 8

public export
allConstTags : List ConstTag
allConstTags = [CTUnit, CTBool, CTBits, CTF64, CTChar, CTBig, CTStr, CTAtom, CTFin]

public export
constTagFromCode : Bits8 -> Maybe ConstTag
constTagFromCode = decodeCodeTable constTagCode allConstTags

public export
0 constTagFromCodeCanon : (b : Bits8) -> (k : ConstTag) -> constTagFromCode b = Just k -> constTagCode k = b
constTagFromCodeCanon = decodeCodeTableCanon constTagCode allConstTags

public export
canonFin : Bits64 -> Bits64 -> Bool
canonFin b v = isValidFinBound b && v < b

public export
checkCanonFin : (b, v : Bits64) -> List Bits8 -> BoolDec (canonFin b v) -> Either WireError (ConstVal, List Bits8)
checkCanonFin b v rest (IsTrue _)  = Right (CFin b v, rest)
checkCanonFin b v _    (IsFalse _) = Left (ErrNonCanonicalFin b v)

public export
encodeConst : ConstVal -> List Bits8
encodeConst CUnit         = [constTagCode CTUnit]
encodeConst (CBool b)     = constTagCode CTBool :: encodeBool b
encodeConst (CBits w s n) = constTagCode CTBits :: widthCode w :: signedCode s :: encodeInteger (maskBits w n)
encodeConst (CF64 bits)   = constTagCode CTF64  :: encodeBits64LE bits
encodeConst (CChar c)     = constTagCode CTChar :: encodeChar c
encodeConst (CBig n)      = constTagCode CTBig  :: encodeInteger n
encodeConst (CStr s)      = constTagCode CTStr  :: encodeString s
encodeConst (CAtom s c)   = constTagCode CTAtom :: encodeNat s ++ encodeNat c
encodeConst (CFin b v)    = constTagCode CTFin  :: encodeBits64LE b ++ encodeBits64LE v

public export
checkCanonBitsDec : (w : Width) -> Signedness -> (n : Integer) -> List Bits8 ->
                    Dec (n = maskBits w n) -> Either WireError (ConstVal, List Bits8)
checkCanonBitsDec w s n rest (Yes _) = Right (CBits w s n, rest)
checkCanonBitsDec w s n _    (No  _) = Left (ErrNonCanonicalBits w n)

public export
decodeConst : List Bits8 -> Either WireError (ConstVal, List Bits8)
decodeConst bs =
  bindE (decodeTag TagConst constTagFromCode bs) $ \(tag, rest) =>
  case tag of
    CTUnit => Right (CUnit, rest)
    CTBool => bindE (decodeBool rest) $ \(b, r1) => Right (CBool b, r1)
    CTBits =>
      bindE (decodeTag TagWidth widthFromCode rest) $ \(w, r1) =>
      bindE (decodeTag TagSigned signedFromCode r1) $ \(s, r2) =>
      bindE (decodeInteger r2) $ \(n, r3) =>
      checkCanonBitsDec w s n r3 (decEq n (maskBits w n))
    CTF64  => bindE (decodeBits64LE rest) $ \(bits, r1) => Right (CF64 bits, r1)
    CTChar => bindE (decodeChar rest) $ \(c, r1) => Right (CChar c, r1)
    CTBig  => bindE (decodeInteger rest) $ \(n, r1) => Right (CBig n, r1)
    CTStr  => bindE (decodeString rest) $ \(s, r1) => Right (CStr s, r1)
    CTAtom =>
      bindE (decodeNat rest) $ \(s, r1) =>
      bindE (decodeNat r1) $ \(c, r2) =>
      Right (CAtom s c, r2)
    CTFin =>
      bindE (decodeBits64LE rest) $ \(b, r1) =>
      bindE (decodeBits64LE r1) $ \(v, r2) =>
      checkCanonFin b v r2 (decideBool (canonFin b v))

public export
encodeHoleKind : HoleKind -> List Bits8
encodeHoleKind HoleRoot      = [0]
encodeHoleKind (HoleField i) = 1 :: encodeNat i
encodeHoleKind HoleFill      = [2]
encodeHoleKind HoleTake      = [3]

public export
decodeHoleKind : List Bits8 -> Either WireError (HoleKind, List Bits8)
decodeHoleKind bs =
  bindE (decodeByte bs) $ \(tag, rest) =>
  case decEq tag 0 of
    Yes _ => Right (HoleRoot, rest)
    No  _ => case decEq tag 1 of
      Yes _ => bindE (decodeNat rest) $ \(i, r1) => Right (HoleField i, r1)
      No  _ => case decEq tag 2 of
        Yes _ => Right (HoleFill, rest)
        No  _ => case decEq tag 3 of
          Yes _ => Right (HoleTake, rest)
          No  _ => Left (ErrInvalidTag TagHoleKind tag)

public export
encodeFormation : Formation -> List Bits8
encodeFormation FreshCell = [0]
encodeFormation StaticCell = [1]
encodeFormation (OpenFields m _) = 2 :: encodeBits64LE m

public export
openFormation : (m : Bits64) -> List Bits8 -> BoolDec (m == 0) -> Either WireError (Formation, List Bits8)
openFormation m _    (IsTrue _)   = Left ErrEmptyFieldMask
openFormation m rest (IsFalse nz) = Right (OpenFields m nz, rest)

public export
decodeFormation : List Bits8 -> Either WireError (Formation, List Bits8)
decodeFormation [] = Left ErrEOF
decodeFormation (b :: bs) =
  case decEq b 0 of
    Yes _ => Right (FreshCell, bs)
    No  _ => case decEq b 1 of
      Yes _ => Right (StaticCell, bs)
      No  _ => case decEq b 2 of
        Yes _ => bindE (decodeBits64LE bs) $ \(m, rest) => openFormation m rest (decideBool (m == 0))
        No  _ => Left (ErrInvalidTag TagFormation b)

public export
encodeReusePlan : ReusePlan -> List Bits8
encodeReusePlan (TryReuse m) = 0 :: encodeBits64LE m
encodeReusePlan RetagCell = [1]
encodeReusePlan (SameCtor m) = 2 :: encodeBits64LE m
encodeReusePlan (OpenReuse True k h) = 3 :: encodeBits64LE k ++ encodeBits64LE h
encodeReusePlan (OpenReuse False k h) = 4 :: encodeBits64LE k ++ encodeBits64LE h

public export
readTwo : (Bits64 -> Bits64 -> ReusePlan) -> List Bits8 -> Either WireError (ReusePlan, List Bits8)
readTwo mk bs = bindE (decodeBits64LE bs) $ \(k, r1) => bindE (decodeBits64LE r1) $ \(h, r2) => Right (mk k h, r2)

public export
decodeReusePlan : List Bits8 -> Either WireError (ReusePlan, List Bits8)
decodeReusePlan [] = Left ErrEOF
decodeReusePlan (b :: bs) =
  case decEq b 0 of
    Yes _ => bindE (decodeBits64LE bs) $ \(m, rest) => Right (TryReuse m, rest)
    No  _ => case decEq b 1 of
      Yes _ => Right (RetagCell, bs)
      No  _ => case decEq b 2 of
        Yes _ => bindE (decodeBits64LE bs) $ \(m, rest) => Right (SameCtor m, rest)
        No  _ => case decEq b 3 of
          Yes _ => readTwo (OpenReuse True) bs
          No  _ => case decEq b 4 of
            Yes _ => readTwo (OpenReuse False) bs
            No  _ => Left (ErrInvalidTag TagReusePlan b)

public export
fpCode : FpContract -> Bits8
fpCode (MkFpContract a b c d e) =
  (if a then 1 else 0) .|. (if b then 2 else 0) .|. (if c then 4 else 0) .|.
  (if d then 8 else 0) .|. (if e then 16 else 0)

public export
allFpContracts : List FpContract
allFpContracts =
  let bs : List Bool = [False, True] in
  concatMap (\a => concatMap (\b => concatMap (\c => concatMap (\d => map (MkFpContract a b c d) bs) bs) bs) bs) bs

public export
fpFromCode : Bits8 -> Maybe FpContract
fpFromCode = decodeCodeTable fpCode allFpContracts

public export
0 fpFromCodeCanon : (b : Bits8) -> (fp : FpContract) -> fpFromCode b = Just fp -> fpCode fp = b
fpFromCodeCanon = decodeCodeTableCanon fpCode allFpContracts

-- Function references use the same typed ordinals as the graph. A forward
-- edge costs one integer and does not require a speculative decode.
public export
encodeFields : Instruction -> List Bits8
encodeFields InstWhere = []
encodeFields InstTag = []
encodeFields InstApply = []
encodeFields InstArrayIndex = []
encodeFields InstDup = []
encodeFields InstIsUnique = []
encodeFields InstReturn = []
encodeFields InstLoad = []
encodeFields InstStore = []
encodeFields (InstReset ReleaseFields) = [0]
encodeFields (InstReset (TakeFields s c)) = 1 :: (encodeNat s ++ encodeNat c)
encodeFields (InstAlu a)            = encodeAluOp a
encodeFields (InstExtCall (RustCall key))  = 0 :: encodeString key
encodeFields (InstExtCall (BuiltinCall s)) = [1, symCode s]
encodeFields (InstReduce ac fp r)   = acOpCode ac.operation :: fpCode fp :: (encodeTy ac.stateTy ++ encodeId r)
encodeFields (InstConst c)          = encodeConst c
encodeFields (InstCast c)           = encodeTag castOpCode c
encodeFields (InstCall fn)          = encodeId fn
encodeFields (InstTailCall fn)      = encodeId fn
encodeFields (InstJump r)           = encodeId r
encodeFields (InstMemoForce l)      = encodeLoc l
encodeFields (InstArrayView rk)     = encodeNat rk
encodeFields (InstAlloc ak)         = encodeTag allocKindCode ak
encodeFields (InstArrayUpdate r)    = encodeId r
encodeFields (InstDrop dk)          = encodeTag dropKindCode dk
encodeFields (InstHole hk)          = encodeHoleKind hk
encodeFields (InstSync sc)          = encodeTag syncCode sc
encodeFields (InstShuffle sm)       = encodeTag shuffleModeCode sm
encodeFields (InstCrash c l)        = encodePair (encodeTag crashCauseCode) encodeLoc (MkPair c l)
encodeFields (InstSwitch arms d)    = encodePair (encodeList (encodePair encodeInteger encodeId)) encodeId (MkPair arms d)
encodeFields (InstLambda c r)       = encodePair encodeNat encodeId (MkPair c r)
encodeFields (InstMemoDelay b r)    = encodePair encodeBool encodeId (MkPair b r)
encodeFields (InstArrayBuild rk r)  = encodePair encodeNat encodeId (MkPair rk r)
encodeFields (InstRange ax r)       = encodePair (encodeTag axisKindCode) encodeId (MkPair ax r)
encodeFields (InstFrameOp fk n)     = encodePair (encodeTag frameKindCode) encodeNat (MkPair fk n)
encodeFields (InstExchange sc ch)   = encodePair (encodeTag memScopeCode) (encodeTag cacheHintCode) (MkPair sc ch)
encodeFields (InstGuard g c l)      = encodePair (encodeTag guardKindCode) (encodePair (encodeTag crashCauseCode) encodeLoc) (MkPair g (MkPair c l))
encodeFields (InstCon s c m)        = encodePair encodeNat (encodePair encodeNat encodeFormation) (MkPair s (MkPair c m))
encodeFields (InstField s c f)      = encodePair encodeNat (encodePair encodeNat encodeNat) (MkPair s (MkPair c f))
encodeFields (InstReuse s c m)      = encodePair encodeNat (encodePair encodeNat encodeReusePlan) (MkPair s (MkPair c m))

public export
decodeResetFields : List Bits8 -> Either WireError (Instruction, List Bits8)
decodeResetFields rest =
  bindE (decodeByte rest) $ \(tag, r) =>
  case decEq tag 0 of
    Yes _ => Right (InstReset ReleaseFields, r)
    No  _ => case decEq tag 1 of
      Yes _ => bindE (decodeNat r) $ \(s, r1) =>
               bindE (decodeNat r1) $ \(c, r2) =>
               Right (InstReset (TakeFields s c), r2)
      No  _ => Left (ErrInvalidTag TagResetMode tag)

public export
decodeAluFields : List Bits8 -> Either WireError (Instruction, List Bits8)
decodeAluFields rest = case decodeAluOp rest of
  Right (a, r1) => Right (InstAlu a, r1)
  Left err      => Left (ErrAlu err)

public export
decodeExtFields : List Bits8 -> Either WireError (Instruction, List Bits8)
decodeExtFields rest =
  bindE (decodeByte rest) $ \(tag, r1) =>
  case decEq tag 0 of
    Yes _ => bindE (decodeString r1) $ \(key, r2) => Right (InstExtCall (RustCall key), r2)
    No  _ => case decEq tag 1 of
      Yes _ => bindE (decodeTag TagBuiltinSym symFromCode r1) $ \(s, r2) =>
               Right (InstExtCall (BuiltinCall s), r2)
      No  _ => Left (ErrInvalidTag TagExtTarget tag)

public export
decodeReduceFields : List Bits8 -> Either WireError (Instruction, List Bits8)
decodeReduceFields rest =
  bindE (decodeTag TagAcOp acOpFromCode rest) $ \(ac, r1) =>
  bindE (decodeTag TagFpContract fpFromCode r1) $ \(fp, more) =>
  bindE (decodeTy more) $ \(t, tail) =>
  bindE (decodeId tail) $ \(r, r2) =>
  case scalarStep ac t of
    Just step => Right (InstReduce step fp r, r2)
    Nothing   => Left (ErrInvalidReductionStep ac t)

public export
decodeFields : Op -> List Bits8 -> Either WireError (Instruction, List Bits8)
decodeFields OpWhere       = decodeNullary InstWhere
decodeFields OpTag         = decodeNullary InstTag
decodeFields OpApply       = decodeNullary InstApply
decodeFields OpArrayIndex  = decodeNullary InstArrayIndex
decodeFields OpDup         = decodeNullary InstDup
decodeFields OpIsUnique    = decodeNullary InstIsUnique
decodeFields OpReturn      = decodeNullary InstReturn
decodeFields OpLoad        = decodeNullary InstLoad
decodeFields OpStore       = decodeNullary InstStore
decodeFields OpReset       = decodeResetFields
decodeFields OpAlu         = decodeAluFields
decodeFields OpExtCall     = decodeExtFields
decodeFields OpReduce      = decodeReduceFields
decodeFields OpConst       = decodeIso InstConst decodeConst
decodeFields OpCast        = decodeIso InstCast (decodeTag TagCast castOpFromCode)
decodeFields OpCall        = decodeIso InstCall decodeId
decodeFields OpTailCall    = decodeIso InstTailCall decodeId
decodeFields OpJump        = decodeIso InstJump decodeId
decodeFields OpMemoForce   = decodeIso InstMemoForce decodeLoc
decodeFields OpArrayView   = decodeIso InstArrayView decodeNat
decodeFields OpAlloc       = decodeIso InstAlloc (decodeTag TagAlloc allocKindFromCode)
decodeFields OpArrayUpdate = decodeIso InstArrayUpdate decodeId
decodeFields OpDrop        = decodeIso InstDrop (decodeTag TagDrop dropKindFromCode)
decodeFields OpHole        = decodeIso InstHole decodeHoleKind
decodeFields OpSync        = decodeIso InstSync (decodeTag TagSync syncFromCode)
decodeFields OpShuffle     = decodeIso InstShuffle (decodeTag TagShuffle shuffleModeFromCode)
decodeFields OpCrash       = decode2 InstCrash (decodeTag TagCrash crashCauseFromCode) decodeLoc
decodeFields OpSwitch      = decode2 InstSwitch (decodeList (decodePair decodeInteger decodeId)) decodeId
decodeFields OpLambda      = decode2 InstLambda decodeNat decodeId
decodeFields OpMemoDelay   = decode2 InstMemoDelay decodeBool decodeId
decodeFields OpArrayBuild  = decode2 InstArrayBuild decodeNat decodeId
decodeFields OpRange       = decode2 InstRange (decodeTag TagAxis axisKindFromCode) decodeId
decodeFields OpFrameOp     = decode2 InstFrameOp (decodeTag TagFrame frameKindFromCode) decodeNat
decodeFields OpExchange    = decode2 InstExchange (decodeTag TagMemScope memScopeFromCode) (decodeTag TagCacheHint cacheHintFromCode)
decodeFields OpGuard       = decode3 InstGuard (decodeTag TagGuard guardKindFromCode) (decodeTag TagCrash crashCauseFromCode) decodeLoc
decodeFields OpCon         = decode3 InstCon decodeNat decodeNat decodeFormation
decodeFields OpField       = decode3 InstField decodeNat decodeNat decodeNat
decodeFields OpReuse       = decode3 InstReuse decodeNat decodeNat decodeReusePlan

-- Decode the payload before deciding if a result annotation exists.
-- A constructor already names its sum and a reduction carries its step.
public export
encodeResult : UOpNode -> List Bits8
encodeResult nd = case intrinsicResult nd.instr of
  Just _ => []
  Nothing => encodeTy nd.ty

public export
decodeResult : Maybe Ty -> List Bits8 -> Either WireError (Ty, List Bits8)
decodeResult (Just ty) rest = Right (ty, rest)
decodeResult Nothing   rest = decodeTy rest

public export
encodeNode : UOpNode -> List Bits8
encodeNode nd =
     encodeId nd.nodeId
  ++ [opCode nd.op]
  ++ encodeId nd.home
  ++ encodeList encodeId nd.src
  ++ encodeFields nd.instr
  ++ encodeResult nd

public export
finishNode : UOpId -> RegionId -> List UOpId -> (Instruction, List Bits8) -> Either WireError (UOpNode, List Bits8)
finishNode nid hm srcs (ins, bs) =
  bindE (decodeResult (intrinsicResult ins) bs) $ \(ty, rest) =>
  case readNode nid ty hm srcs ins of
    Left err => Left (ErrNodeRead err)
    Right nd => Right (nd, rest)

public export
decodeNode : List Bits8 -> Either WireError (UOpNode, List Bits8)
decodeNode bs =
  bindE (decodeId bs) $ \(nid, r1) =>
  bindE (decodeTag TagOp opFromCode r1) $ \(op, r2) =>
  bindE (decodeId r2) $ \(hm, r3) =>
  bindE (decodeList decodeId r3) $ \(srcs, r4) =>
  bindE (decodeFields op r4) (finishNode nid hm srcs)

public export
encodeParameter : (Ty, OwnershipMode) -> List Bits8
encodeParameter = encodePair encodeTy (encodeTag ownershipCode)

public export
decodeParameter : List Bits8 -> Either WireError ((Ty, OwnershipMode), List Bits8)
decodeParameter = decodePair decodeTy (decodeTag TagOwnership ownershipFromCode)

public export
encodeClosSig : ClosSig -> List Bits8
encodeClosSig = encodeIso (\s => MkPair s.argParams s.resTy) (encodePair (encodeList encodeParameter) encodeTy)

public export
decodeClosSig : List Bits8 -> Either WireError (ClosSig, List Bits8)
decodeClosSig = decode2 MkClosSig (decodeList decodeParameter) decodeTy

||| The enclosing block and argument order determine home and slot.
||| The root's arguments are also the entire parameter signature.
public export
encodeBlockArg : BlockArg -> List Bits8
encodeBlockArg = encodeIso (\a => MkPair a.argId (MkPair a.argTy a.argMode)) (encodePair encodeId encodeParameter)

public export
decodeBlockArg : List Bits8 -> Either WireError (BlockArg, List Bits8)
decodeBlockArg = decodeIso (\(MkPair a (MkPair t m)) => MkBlockArg a t m) (decodePair decodeId decodeParameter)

public export
encodeRegion : RegionNode -> List Bits8
encodeRegion = encodeIso
  (\rn => MkPair rn.rgnId (MkPair rn.parent (MkPair rn.kind (MkPair rn.args (MkPair rn.decls (MkPair rn.stmts rn.term))))))
  (encodePair encodeId (encodePair (encodeMaybe encodeId) (encodePair (encodeTag rgnKindCode)
    (encodePair (encodeList encodeBlockArg) (encodePair (encodeList (encodePair encodeNat encodeId))
      (encodePair (encodeList encodeId) encodeId))))))

public export
decodeRegion : List Bits8 -> Either WireError (RegionNode, List Bits8)
decodeRegion = decodeIso
  (\(MkPair rid (MkPair par (MkPair knd (MkPair args (MkPair decls (MkPair ss tm)))))) => MkRegionNode rid par knd args decls ss tm)
  (decodePair decodeId (decodePair (decodeMaybe decodeId) (decodePair (decodeTag TagRgnKind rgnKindFromCode)
    (decodePair (decodeList decodeBlockArg) (decodePair (decodeList (decodePair decodeNat decodeId))
      (decodePair (decodeList decodeId) decodeId))))))

public export
encodeFnBody : FnGraph -> List Bits8
encodeFnBody = encodeIso
  (\fg => MkPair fg.fnId (MkPair fg.fnName (MkPair fg.retTy (MkPair fg.root (MkPair fg.nodes fg.regions)))))
  (encodePair encodeId (encodePair encodeString (encodePair encodeTy (encodePair encodeId
    (encodePair (encodeList encodeNode) (encodeList encodeRegion))))))

public export
decodeFnBody : List Bits8 -> Either WireError (FnGraph, List Bits8)
decodeFnBody = decodeIso
  (\(MkPair fn (MkPair nm (MkPair rt (MkPair root (MkPair nds rgs))))) => MkFnGraph fn nm rt root nds rgs)
  (decodePair decodeId (decodePair decodeString (decodePair decodeTy (decodePair decodeId
    (decodePair (decodeList decodeNode) (decodeList decodeRegion))))))

||| Canonical module-level `.uir` binary container (`"UIRM"`) shared
||| between `compiler/front/` and `compiler/uop/`.
public export
uirModMagic : List Bits8
uirModMagic = [0x55, 0x49, 0x52, 0x4D, wireVersion]

public export
encodeSumDecl : (Nat, List (List Ty)) -> List Bits8
encodeSumDecl = encodePair encodeNat (encodeList (encodeList encodeTy))

public export
decodeSumDecl : List Bits8 -> Either WireError ((Nat, List (List Ty)), List Bits8)
decodeSumDecl = decodePair decodeNat (decodeList (decodeList decodeTy))

public export
encodeRoots : List1 FnId -> List Bits8
encodeRoots = encodeIso (\(x ::: xs) => MkPair x xs) (encodePair encodeId (encodeList encodeId))

public export
decodeRoots : List Bits8 -> Either WireError (List1 FnId, List Bits8)
decodeRoots = decode2 (:::) decodeId (decodeList decodeId)

-- The body at i owns i. Check forward edges without resolving a spelling
-- or asking the caller to supply a matching dictionary.
public export
addresses : List1 FnId -> Nat -> List FnGraph -> Either WireError ()
addresses roots count fns = do
  mapFst ErrModuleIdentity (distinctLabels fns)
  mapFst (ErrModuleIdentity . ErrAdmitVerify) (checkRoots present roots)
  walk (idAt 0) fns
  where
    present : FnId -> Bool
    present fn = fn.ordinal < count
    refers : UOpNode -> Either WireError ()
    refers node = case directCall node of
      Just call => unless (present call.callee) (Left (ErrUnwritableFunction call.callee))
      Nothing => Right ()
    walk : FnId -> List FnGraph -> Either WireError ()
    walk i [] = unless (i.ordinal == count) (Left (ErrUnwritableFunction i))
    walk i (f :: fs) = do
      unless (f.fnId == i) (Left (ErrUnwritableFunction f.fnId))
      traverse_ refers f.nodes
      walk (idAt (S i.ordinal)) fs

||| Frame the module's function bodies. A buffered writer can emit the
||| header with an empty tail, then encode one function at a time.
public export
encodeModuleHeader : UIRModule -> List Bits8 -> List Bits8
encodeModuleHeader m bodies =
     uirModMagic
  ++ encodeRoots m.roots
  ++ encodeList encodeSumDecl m.sums
  ++ encodeList encodeClosSig m.closures
  ++ encodeNat (length m.fns)
  ++ bodies

||| Relocate by id. Rejects duplicate or out-of-range function ordinals, and
||| avoids cloning when the module is already densely numbered `0..count-1`.
export
numbered : UIRModule -> Either WireError (UIRModule, FnId -> Either WireError FnId)
numbered m = do
  let count = length m.fns
      alreadyDense = isDense (idAt 0) m.fns
  if alreadyDense
    then do
      mapFst ErrModuleIdentity (distinctLabels m.fns)
      checkUniqueRoots SS.empty (forget m.roots)
      let ok = \fn => if fn.ordinal < count then Right fn else Left (ErrUnwritableFunction fn)
      traverse_ (\fn => ignore (ok fn)) (forget m.roots)
      traverse_ (\f => traverse_ (\nd => maybe (Right ()) (ignore . ok . (.callee)) (directCall nd)) f.nodes) m.fns
      Right ({ nextFn := boundAt count } m, ok)
    else do
      positions <- buildPositions m.nextFn m.fns
      let place = \fn => maybe (Left (ErrUnwritableFunction fn)) Right (SM.lookup fn positions)
      roots <- mapRoots place m.roots
      fns <- traverseE (remapFn place) m.fns []
      Right ({ roots := roots, nextFn := boundAt count, fns := fns } m, place)
  where
    traverseE : (a -> Either WireError b) -> List a -> List b -> Either WireError (List b)
    traverseE _ [] acc = Right (reverse acc)
    traverseE f (x :: xs) acc = case f x of
      Left err => Left err
      Right y  => traverseE f xs (y :: acc)

    checkUniqueRoots : SS.SortedSet FnId -> List FnId -> Either WireError ()
    checkUniqueRoots _ [] = Right ()
    checkUniqueRoots seen (r :: rs) =
      if SS.contains r seen then Left (ErrUnwritableFunction r)
      else checkUniqueRoots (SS.insert r seen) rs

    isDense : FnId -> List FnGraph -> Bool
    isDense _ [] = True
    isDense i (f :: fs) = f.fnId == i && isDense (idAt (S i.ordinal)) fs

    buildPositions : (b : Bound Functions) -> List FnGraph -> Either WireError (SM.SortedMap FnId FnId)
    buildPositions end = go (idAt 0) SM.empty
      where
        go : FnId -> SM.SortedMap FnId FnId -> List FnGraph -> Either WireError (SM.SortedMap FnId FnId)
        go _ acc [] = Right acc
        go i acc (f :: rest) =
          if f.fnId.ordinal >= end.size || isJust (SM.lookup f.fnId acc)
            then Left (ErrUnwritableFunction f.fnId)
            else go (idAt (S i.ordinal)) (SM.insert f.fnId i acc) rest

    remapNode : (FnId -> Either WireError FnId) -> UOpNode -> Either WireError UOpNode
    remapNode place nd = case directCall nd of
      Nothing => Right nd
      Just ct => map (\fn => retargetCall nd fn nd.src) (place ct.callee)

    remapFn : (FnId -> Either WireError FnId) -> FnGraph -> Either WireError FnGraph
    remapFn place f = do
      fn <- place f.fnId
      nodes <- traverseE (remapNode place) f.nodes []
      Right ({ fnId := fn, nodes := nodes } f)

    mapRoots : (FnId -> Either WireError FnId) -> List1 FnId -> Either WireError (List1 FnId)
    mapRoots place (r ::: rs) = [| place r ::: traverseE place rs [] |]

public export
encodeModule : UIRModule -> List Bits8
encodeModule m = encodeModuleHeader m (encodeListElems encodeFnBody m.fns)

public export
decodeModule : List Bits8 -> Either WireError UIRModule
decodeModule bytes =
  bindE (readWirePrefix (ErrBadMagic ContainerModule) uirModMagic bytes) $ \rest =>
  bindE (decodeRoots rest) $ \(roots, r1) =>
  bindE (decodeList decodeSumDecl r1) $ \(sums, r2) =>
  bindE (decodeList decodeClosSig r2) $ \(families, r3) =>
  bindE (decodeNat r3) $ \(count, r4) =>
  bindE (decodeListElems decodeFnBody count r4) $ \(fns, trailing) =>
  case trailing of
    [] => bindE (addresses roots count fns) $ \() => Right (MkUIRModule roots (boundAt count) sums families fns)
    _  => Left (ErrTrailingBytes ContainerModule)
