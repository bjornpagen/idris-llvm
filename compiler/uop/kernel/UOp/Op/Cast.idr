-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Cast encodings, operand relations and evidence for bounded results.
module UOp.Op.Cast

import Data.Maybe
import UOp.Control
import UOp.Types
import UOp.Op.Scalar

%default total

public export
data CastOp
  = CastZExt | CastSExt | CastTrunc
  | CastSIToFP | CastUIToFP | CastFPToSI | CastFPToUI
  | CastBitcast | CastNumWiden | CastNumNarrow

public export
castNeedsFinite : CastOp -> Bool
castNeedsFinite CastFPToSI = True
castNeedsFinite CastFPToUI = True
castNeedsFinite _          = False

public export
castNeedsFinGuard : CastOp -> Ty -> Bool
castNeedsFinGuard CastBitcast (TFin _) = True
castNeedsFinGuard _           _        = False

public export
castNeedsGuard : CastOp -> Ty -> Bool
castNeedsGuard op t = castNeedsFinite op || castNeedsFinGuard op t

public export
castOpInfo : (op : CastOp) -> WireSymbol op
castOpInfo CastZExt      = TagByte 0 "zext"
castOpInfo CastSExt      = TagByte 1 "sext"
castOpInfo CastTrunc     = TagByte 2 "trunc"
castOpInfo CastSIToFP    = TagByte 3 "sitofp"
castOpInfo CastUIToFP    = TagByte 4 "uitofp"
castOpInfo CastFPToSI    = TagByte 5 "fptosi"
castOpInfo CastFPToUI    = TagByte 6 "fptoui"
castOpInfo CastBitcast   = TagByte 7 "bitcast"
castOpInfo CastNumWiden  = TagByte 8 "num_widen"
castOpInfo CastNumNarrow = TagByte 9 "num_narrow"

public export
castOpCode : CastOp -> Bits8
castOpCode c = (castOpInfo c).wireByte

public export
allCastOps : List CastOp
allCastOps =
  [ CastZExt, CastSExt, CastTrunc
  , CastSIToFP, CastUIToFP, CastFPToSI, CastFPToUI
  , CastBitcast, CastNumWiden, CastNumNarrow
  ]

public export
castOpFromCode : Bits8 -> Maybe CastOp
castOpFromCode = decodeCodeTable castOpCode allCastOps

public export
0 castOpFromCodeCanon : (b : Bits8) -> (c : CastOp) -> castOpFromCode b = Just c -> castOpCode c = b
castOpFromCodeCanon = decodeCodeTableCanon castOpCode allCastOps

public export
Eq CastOp where
  a == b = castOpCode a == castOpCode b

public export
castOpName : CastOp -> String
castOpName c = (castOpInfo c).mnemonic

public export
Show CastOp where
  show = castOpName

||| Strictly typed scalar/numeric casts (single source of truth for `Typed` and `Arena.verifyFn`).
||| The only managed result is a fresh BigInt. Conversions cannot forge
||| a token, hole or alias of another managed input.
||| Floating-point conversions admit `IsArithFloat` (`TF16`, `TBF16`, `TF32`, `TF64`),
||| matching LLVM `sitofp`/`uitofp`/`fptosi`/`fptoui`/`fpext`/`fptrunc`; packed FP8
||| storage bytes (`TF8E4M3`, `TF8E5M2`) convert only via `CastBitcast`.
public export
data CastTyping : CastOp -> Ty -> Ty -> Type where
  CTZExt           : {auto 0 ok : widthBits w1 < widthBits w2 = True} ->
                     CastTyping CastZExt (TInt w1 s1) (TInt w2 s2)
  CTSExt           : {auto 0 ok : widthBits w1 < widthBits w2 = True} ->
                     CastTyping CastSExt (TInt w1 s1) (TInt w2 s2)
  CTTrunc          : {auto 0 ok : widthBits w2 < widthBits w1 = True} ->
                     CastTyping CastTrunc (TInt w1 s1) (TInt w2 s2)
  CTSIToFP         : {auto 0 flt : IsArithFloat b} ->
                     CastTyping CastSIToFP (TInt w Signed) b
  CTUIToFP         : {auto 0 flt : IsArithFloat b} ->
                     CastTyping CastUIToFP (TInt w Unsigned) b
  CTFPToSI         : {auto 0 flt : IsArithFloat a} ->
                     CastTyping CastFPToSI a (TInt w Signed)
  CTFPToUI         : {auto 0 flt : IsArithFloat a} ->
                     CastTyping CastFPToUI a (TInt w Unsigned)
  CTBitcast        : CanBitcast a b -> CastTyping CastBitcast a b
  CTUIntFin        : {auto 0 valid : ValidFinBound b} ->
                     CastTyping CastBitcast (TInt (finBoundWidth b) Unsigned) (TFin b)
  CTNumWiden       : CastTyping CastNumWiden (TInt w s) TBig
  CTFinWiden       : {auto 0 valid : ValidFinBound b} -> CastTyping CastNumWiden (TFin b) TBig
  CTNumWidenFloat  : {auto 0 fltA : IsArithFloat a} -> {auto 0 fltB : IsArithFloat b} ->
                     {auto 0 ok : floatRank a < floatRank b = True} ->
                     CastTyping CastNumWiden a b
  CTIntChar        : CastTyping CastNumNarrow (TInt w s) TChar
  CTNumNarrow      : CastTyping CastNumNarrow TBig (TInt w s)
  CTNumNarrowFloat : {auto 0 fltA : IsArithFloat a} -> {auto 0 fltB : IsArithFloat b} ->
                     {auto 0 ok : floatRank b < floatRank a = True} ->
                     CastTyping CastNumNarrow a b

public export
asIntOfWidth : (w : Width) -> (t : Ty) -> Maybe (s : Signedness ** t = TInt w s)
asIntOfWidth w (TInt w2 s) = case decEqWidth w w2 of
  Yes Refl => Just (s ** Refl)
  No  _    => Nothing
asIntOfWidth _ _ = Nothing

public export
bitcastFromInt : (w : Width) -> (s : Signedness) -> (b : Ty) -> Maybe (CanBitcast (TInt w s) b)
bitcastFromInt _  _ (TFin _)    = Nothing
bitcastFromInt w1 _ (TInt w2 _) = case decEqWidth w1 w2 of
  Yes Refl => Just BitcastIntSign
  No  _    => Nothing
bitcastFromInt W64 _ TF64         = Just BitcastI64F64
bitcastFromInt W32 _ TF32         = Just BitcastI32F32
bitcastFromInt W16 _ TF16         = Just BitcastI16F16
bitcastFromInt W16 _ TBF16        = Just BitcastI16BF16
bitcastFromInt W8  _ TF8E4M3      = Just BitcastI8F8E4M3
bitcastFromInt W8  _ TF8E5M2      = Just BitcastI8F8E5M2
bitcastFromInt W8  _ (TPacked4 _) = Just BitcastI8Packed4
bitcastFromInt _   _ _            = Nothing

public export
bitcastToInt : (w : Width) -> ({s : Signedness} -> CanBitcast a (TInt w s)) -> (b : Ty) -> Maybe (CanBitcast a b)
bitcastToInt w ctor b = case asIntOfWidth w b of
  Just (_ ** Refl) => Just ctor
  Nothing          => Nothing

public export
decideBitcast : (a, b : Ty) -> Maybe (CanBitcast a b)
decideBitcast (TInt w1 s1) b = bitcastFromInt w1 s1 b
decideBitcast TF64         b = bitcastToInt W64 BitcastF64I64 b
decideBitcast TF32         b = bitcastToInt W32 BitcastF32I32 b
decideBitcast TF16         b = bitcastToInt W16 BitcastF16I16 b
decideBitcast TBF16        b = bitcastToInt W16 BitcastBF16I16 b
decideBitcast TF8E4M3      b = bitcastToInt W8  BitcastF8E4M3I8 b
decideBitcast TF8E5M2      b = bitcastToInt W8  BitcastF8E5M2I8 b
decideBitcast (TPacked4 _) b = bitcastToInt W8  BitcastPacked4I8 b
decideBitcast TChar        b = case asIntOfWidth W32 b of
  Just (Unsigned ** Refl) => Just BitcastCharU32
  _                       => Nothing
decideBitcast (TFin bound) b =
  case (asIntOfWidth (finBoundWidth bound) b, decBoolTrue (isValidFinBound bound)) of
    (Just (Unsigned ** Refl), Just valid) => Just (BitcastFinUInt {valid})
    _                                     => Nothing
decideBitcast _            _ = Nothing

public export
decideIntDst : (cop : CastOp) -> (a : Ty) -> (w2 : Width) -> (s2 : Signedness) -> Maybe (CastTyping cop a (TInt w2 s2))
decideIntDst CastZExt (TInt w1 _) w2 _ = map (\ok => CTZExt {ok}) (decBoolTrue (widthBits w1 < widthBits w2))
decideIntDst CastSExt (TInt w1 _) w2 _ = map (\ok => CTSExt {ok}) (decBoolTrue (widthBits w1 < widthBits w2))
decideIntDst CastTrunc (TInt w1 _) w2 _ = map (\ok => CTTrunc {ok}) (decBoolTrue (widthBits w2 < widthBits w1))
decideIntDst CastFPToSI t _ Signed = map (\flt => CTFPToSI {flt}) (decideArithFloat t)
decideIntDst CastFPToUI t _ Unsigned = map (\flt => CTFPToUI {flt}) (decideArithFloat t)
decideIntDst CastBitcast a w2 s2 = map CTBitcast (decideBitcast a (TInt w2 s2))
decideIntDst CastNumNarrow TBig _ _ = Just CTNumNarrow
decideIntDst _ _ _ _ = Nothing

public export
decideArithFloatDst : {b : Ty} -> (0 fltB : IsArithFloat b) -> (cop : CastOp) -> (a : Ty) -> Maybe (CastTyping cop a b)
decideArithFloatDst fltB CastSIToFP (TInt _ Signed) = Just (CTSIToFP {flt = fltB})
decideArithFloatDst fltB CastUIToFP (TInt _ Unsigned) = Just (CTUIToFP {flt = fltB})
decideArithFloatDst _ CastBitcast a = map CTBitcast (decideBitcast a b)
decideArithFloatDst fltB CastNumWiden a =
  decideArithFloat a >>= \fltA => map (\ok => CTNumWidenFloat {fltA} {fltB} {ok}) (decBoolTrue (floatRank a < floatRank b))
decideArithFloatDst fltB CastNumNarrow a =
  decideArithFloat a >>= \fltA => map (\ok => CTNumNarrowFloat {fltA} {fltB} {ok}) (decBoolTrue (floatRank b < floatRank a))
decideArithFloatDst _ _ _ = Nothing

public export
decideBitcastOnly : (cop : CastOp) -> (a, b : Ty) -> Maybe (CastTyping cop a b)
decideBitcastOnly CastBitcast a b = map CTBitcast (decideBitcast a b)
decideBitcastOnly _           _ _ = Nothing

public export
decideBigDst : (cop : CastOp) -> (a : Ty) -> Maybe (CastTyping cop a TBig)
decideBigDst CastNumWiden (TFin b)   = map (\valid => CTFinWiden {valid}) (decBoolTrue (isValidFinBound b))
decideBigDst CastNumWiden (TInt _ _) = Just CTNumWiden
decideBigDst _            _          = Nothing

public export
decideCharDst : (cop : CastOp) -> (a : Ty) -> Maybe (CastTyping cop a TChar)
decideCharDst CastNumNarrow (TInt _ _) = Just CTIntChar
decideCharDst _             _          = Nothing

public export
decideFinDst : (cop : CastOp) -> (a : Ty) -> (b : Bits64) -> Maybe (CastTyping cop a (TFin b))
decideFinDst CastBitcast (TInt w Unsigned) b =
  case (decEqWidth w (finBoundWidth b), decBoolTrue (isValidFinBound b)) of
    (Yes Refl, Just valid) => Just (CTUIntFin {valid})
    _                      => Nothing
decideFinDst _ _ _ = Nothing

||| Single-source decision procedure for `CastTyping` (exhaustive over all 27 `Ty`s).
||| Dispatches on the destination type first so capability types (`TReuseTok`,
||| `THolePtr _`) reject every cast in one definitional step (`Refl`).
public export
decideCastTyping : (cop : CastOp) -> (a, b : Ty) -> Maybe (CastTyping cop a b)
decideCastTyping cop a (TInt w2 s2) = decideIntDst cop a w2 s2
decideCastTyping cop a TF64         = decideArithFloatDst AFF64  cop a
decideCastTyping cop a TChar        = decideCharDst cop a
decideCastTyping cop a TBig         = decideBigDst cop a
decideCastTyping cop a TF32         = decideArithFloatDst AFF32  cop a
decideCastTyping cop a TF16         = decideArithFloatDst AFF16  cop a
decideCastTyping cop a TBF16        = decideArithFloatDst AFBF16 cop a
decideCastTyping cop a TF8E4M3      = decideBitcastOnly cop a TF8E4M3
decideCastTyping cop a TF8E5M2      = decideBitcastOnly cop a TF8E5M2
decideCastTyping cop a (TPacked4 k) = decideBitcastOnly cop a (TPacked4 k)
decideCastTyping cop a (TFin b)     = decideFinDst cop a b
decideCastTyping _   _ _            = Nothing

||| Boolean view of `CastTyping` derived directly from `decideCastTyping`.
public export
castTypesOk : CastOp -> Ty -> Ty -> Bool
castTypesOk cop a b = isJust (decideCastTyping cop a b)

||| Exclusive upper bound required on the source operand of a narrowing cast
||| into `TFin b`. Returns `Just b` iff the cast narrows an unsigned word into
||| a canonical `TFin b`; returns `Nothing` for all total bitcasts and other casts.
public export
castFinBoundRequired : CastOp -> Ty -> Ty -> Maybe Bits64
castFinBoundRequired CastBitcast (TInt w Unsigned) (TFin b) =
  if w == finBoundWidth b && isValidFinBound b then Just b else Nothing
castFinBoundRequired _ _ _ = Nothing

||| Certified evidence justifying narrowing an unsigned word
||| `TInt (finBoundWidth b) Unsigned` into `TFin b`.
||| Replaces bare uncertified `below : Integer` parameters (`Front.Builder:1096`).
public export
data FinBoundSource : (b : Bits64) -> Type where
  FinConstBelow   : {auto 0 valid : ValidFinBound b} ->
                    (v : Bits64) -> (0 lt : (v < b) = True) -> FinBoundSource b
  FinFromSubset   : (src : Bits64) -> (0 sub : FinSubset src b) -> FinBoundSource b
  FinGuardedBelow : {auto 0 valid : ValidFinBound b} ->
                    (upper : Integer) -> (0 ok : (upper <= cast b) = True) ->
                    FinBoundSource b

public export
0 finBoundSourceValid : {0 b : Bits64} -> FinBoundSource b -> ValidFinBound b
finBoundSourceValid (FinConstBelow {valid} _ _)     = valid
finBoundSourceValid (FinFromSubset _ (_, valid, _)) = valid
finBoundSourceValid (FinGuardedBelow {valid} _ _)   = valid

public export
decideFinConstBelow : (v, b : Bits64) -> Maybe (FinBoundSource b)
decideFinConstBelow v b =
  case (decBoolTrue (isValidFinBound b), decBoolTrue (v < b)) of
    (Just valid, Just lt) => Just (FinConstBelow {valid} v lt)
    _                     => Nothing

public export
decideFinSubset : (src, dst : Bits64) -> Maybe (FinBoundSource dst)
decideFinSubset src dst =
  case (decBoolTrue (isValidFinBound src), decBoolTrue (isValidFinBound dst), decBoolTrue (src <= dst)) of
    (Just vSrc, Just vDst, Just le) => Just (FinFromSubset src (vSrc, vDst, le))
    _                               => Nothing

public export
decideFinGuardedBelow : (upper : Integer) -> (b : Bits64) -> Maybe (FinBoundSource b)
decideFinGuardedBelow upper b =
  case (decBoolTrue (isValidFinBound b), decBoolTrue (upper <= cast b)) of
    (Just valid, Just ok) => Just (FinGuardedBelow {valid} upper ok)
    _                     => Nothing

-- Under CastTyping, only numeric narrowing into a machine integer
-- reads a BigInt. A conversion producing a BigInt allocates a cell.
public export
scalarCast : CastOp -> Ty -> Bool
scalarCast op t = case t of
  TBig => False
  TInt _ _ => op /= CastNumNarrow
  _ => True

public export
0 floatCast : {t : Ty} -> (op : CastOp) -> IsArithFloat t -> scalarCast op t = True
floatCast _ AFF16 = Refl
floatCast _ AFBF16 = Refl
floatCast _ AFF32 = Refl
floatCast _ AFF64 = Refl
