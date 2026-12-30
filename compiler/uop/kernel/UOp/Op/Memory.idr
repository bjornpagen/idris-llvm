-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Cell formation, reuse, allocation, slot access and destruction.
module UOp.Op.Memory

import Data.Maybe
import UOp.Control
import UOp.Types
import UOp.Op.Execution
import UOp.Op.Scalar

%default total

||| Only a fresh allocation can contain destinations. A zero mask has
||| exactly one dynamic representation, so a closed cell needs no mask.
public export
data Formation : Type where
  FreshCell  : Formation
  StaticCell : Formation
  OpenFields : (bits : Bits64) -> (0 nonempty : (bits == 0) = False) -> Formation

public export
formation : Bits64 -> Formation
formation bits with (bits == 0) proof isEmpty
  _ | True  = FreshCell
  _ | False = OpenFields bits isEmpty

public export
holeMask : Formation -> Bits64
holeMask FreshCell           = 0
holeMask StaticCell          = 0
holeMask (OpenFields bits _) = bits

public export
Eq Formation where
  FreshCell      == FreshCell      = True
  StaticCell     == StaticCell     = True
  OpenFields a _ == OpenFields b _ = a == b
  _              == _              = False

||| A nullable reset can allocate instead. Once a token is known to be
||| present, only the same constructor can preserve any stored fields.
public export
data ReusePlan
  = TryReuse Bits64
  | RetagCell
  | SameCtor Bits64
  | OpenReuse Bool Bits64 Bits64

public export
reuseMask : ReusePlan -> Bits64
reuseMask (TryReuse bits) = bits
reuseMask RetagCell       = 0
reuseMask (SameCtor bits) = bits
reuseMask (OpenReuse _ keep _) = keep

public export
reuseHoleMask : ReusePlan -> Bits64
reuseHoleMask (OpenReuse _ _ holes) = holes
reuseHoleMask _ = 0

public export
needsToken : ReusePlan -> Bool
needsToken (TryReuse _) = False
needsToken RetagCell    = True
needsToken (SameCtor _) = True
needsToken (OpenReuse _ _ _) = True

public export
keepsTag : ReusePlan -> Bool
keepsTag (TryReuse _)         = False
keepsTag RetagCell            = False
keepsTag (SameCtor _)         = True
keepsTag (OpenReuse same _ _) = same

public export
Eq ReusePlan where
  TryReuse a        == TryReuse b        = a == b
  RetagCell         == RetagCell         = True
  SameCtor a        == SameCtor b        = a == b
  OpenReuse s1 k1 h1 == OpenReuse s2 k2 h2 = s1 == s2 && k1 == k2 && h1 == h2
  _                 == _                 = False

public export
data AllocKind
  = AllocHeapUncounted | AllocHeapObject | AllocBuffer
  | AllocIORef | AllocArena | AllocLocal
  | AllocShared | AllocPeer | AllocBuilder | AllocCaf

public export
allocKindInfo : (op : AllocKind) -> WireSymbol op
allocKindInfo AllocHeapUncounted = TagByte 0 "heap_raw"
allocKindInfo AllocHeapObject    = TagByte 1 "heap_obj"
allocKindInfo AllocBuffer        = TagByte 2 "buffer"
allocKindInfo AllocIORef         = TagByte 3 "ioref"
allocKindInfo AllocArena         = TagByte 5 "arena"
allocKindInfo AllocLocal         = TagByte 6 "local"
allocKindInfo AllocShared        = TagByte 7 "shared"
allocKindInfo AllocPeer          = TagByte 8 "peer"
allocKindInfo AllocBuilder       = TagByte 9 "builder"
allocKindInfo AllocCaf           = TagByte 10 "caf"

public export
allocKindCode : AllocKind -> Bits8
allocKindCode a = (allocKindInfo a).wireByte

public export
allAllocKinds : List AllocKind
allAllocKinds =
  [ AllocHeapUncounted, AllocHeapObject, AllocBuffer, AllocIORef
  , AllocArena, AllocLocal, AllocShared, AllocPeer, AllocBuilder, AllocCaf
  ]

public export
allocKindFromCode : Bits8 -> Maybe AllocKind
allocKindFromCode = decodeCodeTable allocKindCode allAllocKinds

public export
0 allocKindFromCodeCanon : (b : Bits8) -> (a : AllocKind) -> allocKindFromCode b = Just a -> allocKindCode a = b
allocKindFromCodeCanon = decodeCodeTableCanon allocKindCode allAllocKinds

public export
Eq AllocKind where
  a == b = allocKindCode a == allocKindCode b

public export
allocKindName : AllocKind -> String
allocKindName a = (allocKindInfo a).mnemonic

-- An exchange moves the sole owner. A read or a retaining write must
-- allow the caller and the slot to own the same value simultaneously.
public export
data SlotTransfer = MoveSlot | RetainSlot

-- A slot cannot outlive a transient hole or reuse token. A counted array
-- owns its elements independently of how its address is passed around.
-- Exhaustive over all 27 `Ty` constructors so new linear capabilities can
-- never fail open into a slot.
mutual
  public export
  slotElementOk : SlotTransfer -> Ty -> Bool
  slotElementOk _          TUnit         = True
  slotElementOk _          TBool         = True
  slotElementOk _          (TInt _ _)    = True
  slotElementOk _          TF64          = True
  slotElementOk _          TChar         = True
  slotElementOk _          TBig          = True
  slotElementOk _          TStr          = True
  slotElementOk MoveSlot   TBuilder      = True
  slotElementOk RetainSlot TBuilder      = False
  slotElementOk _          (TSum _)      = True
  slotElementOk mode       (TProd ts)    = slotElementOkList mode ts
  slotElementOk _          (TArray _ t)  = slotElementOk MoveSlot t
  slotElementOk _          (TLArray _ t) = slotElementOk MoveSlot t
  slotElementOk _          TBuffer       = True
  slotElementOk _          (TIORef t)    = slotElementOk RetainSlot t
  slotElementOk _          (TIOArray t)  = slotElementOk MoveSlot t
  slotElementOk _          (TClosure _)  = True
  slotElementOk _          (TMemo t)     = slotElementOk RetainSlot t
  slotElementOk _          (THolePtr _)  = False
  slotElementOk _          TReuseTok     = False
  slotElementOk _          TF32          = True
  slotElementOk _          TF16          = True
  slotElementOk _          TBF16         = True
  slotElementOk _          TF8E4M3       = True
  slotElementOk _          TF8E5M2       = True
  slotElementOk _          (TPacked4 _)  = True
  slotElementOk _          (TVec lanes t) = lanes > 0 && isPrimScalarTy t
  slotElementOk _          (TFin b)       = isValidFinBound b

  public export
  slotElementOkList : SlotTransfer -> List Ty -> Bool
  slotElementOkList _    []          = True
  slotElementOkList mode (t :: rest) = slotElementOk mode t && slotElementOkList mode rest

-- A count alone can create only zero-initialized plain data. Handles,
-- managed owners and transient capabilities require a real producer.
public export
zeroSlotTy : Ty -> Bool
zeroSlotTy TUnit          = True
zeroSlotTy TBool          = True
zeroSlotTy (TInt _ _)     = True
zeroSlotTy TF64           = True
zeroSlotTy TChar          = True
zeroSlotTy TF32           = True
zeroSlotTy TF16           = True
zeroSlotTy TBF16          = True
zeroSlotTy TF8E4M3        = True
zeroSlotTy TF8E5M2        = True
zeroSlotTy (TPacked4 _)   = True
zeroSlotTy (TVec lanes t) = lanes > 0 && isPrimScalarTy t
zeroSlotTy (TFin b)       = isValidFinBound b
zeroSlotTy _              = False

-- All other arrays publish only after one value per coordinate has
-- moved into place. Mutable indexing has a single signed coordinate.
public export
arrayBuildOutput : Ty -> Maybe (Nat, Ty)
arrayBuildOutput (TArray rk t) = guard (slotElementOk MoveSlot t) $> (rk, t)
arrayBuildOutput (TLArray 1 t) = guard (slotElementOk MoveSlot t) $> (1, t)
arrayBuildOutput (TIOArray t)  = guard (slotElementOk MoveSlot t) $> (1, t)
arrayBuildOutput _             = Nothing

-- Derive the exact telescope from the result. The typed constructor can
-- use it directly, without reducing the runtime equality decision on Ty.
public export
allocArity : AllocKind -> Nat
allocArity AllocBuilder = 0
allocArity _            = 1

larrayAllocKind : AllocKind -> Bool
larrayAllocKind AllocHeapUncounted = True
larrayAllocKind AllocHeapObject    = True
larrayAllocKind AllocArena         = True
larrayAllocKind AllocLocal         = True
larrayAllocKind AllocShared        = True
larrayAllocKind AllocPeer          = True
larrayAllocKind _                  = False

public export
allocationOperand : AllocKind -> Ty -> Maybe Ty
allocationOperand kind       (TLArray _ t)       = guard (larrayAllocKind kind && zeroSlotTy t) $> TInt W64 Signed
allocationOperand AllocIORef (TIORef t)          = guard (slotElementOk RetainSlot t) $> t
allocationOperand AllocCaf   (TIORef t@(TSum _)) = Just t
allocationOperand AllocBuffer TBuffer            = Just (TInt W64 Signed)
allocationOperand _          _                   = Nothing

public export
allocationInputs : AllocKind -> Ty -> Maybe (List Ty)
allocationInputs AllocBuilder ty = guard (ty == TBuilder) $> []
allocationInputs kind         ty = map (\t => [t]) (allocationOperand kind ty)

0 optSingletonWidth : (m : Maybe Ty) -> map (\t => [t]) m = Just ts -> 1 = length ts
optSingletonWidth (Just _) Refl = Refl
optSingletonWidth Nothing  Refl impossible

public export
0 allocationWidth : (kind : AllocKind) -> (ty : Ty) -> allocationInputs kind ty = Just ts ->
                    allocArity kind = length ts
allocationWidth AllocBuilder ty ok with (ty == TBuilder)
  _ | True  = case ok of Refl => Refl
  _ | False = case ok of Refl impossible
allocationWidth AllocHeapUncounted ty ok = optSingletonWidth (allocationOperand AllocHeapUncounted ty) ok
allocationWidth AllocHeapObject    ty ok = optSingletonWidth (allocationOperand AllocHeapObject ty) ok
allocationWidth AllocBuffer        ty ok = optSingletonWidth (allocationOperand AllocBuffer ty) ok
allocationWidth AllocIORef         ty ok = optSingletonWidth (allocationOperand AllocIORef ty) ok
allocationWidth AllocArena         ty ok = optSingletonWidth (allocationOperand AllocArena ty) ok
allocationWidth AllocLocal         ty ok = optSingletonWidth (allocationOperand AllocLocal ty) ok
allocationWidth AllocShared        ty ok = optSingletonWidth (allocationOperand AllocShared ty) ok
allocationWidth AllocPeer          ty ok = optSingletonWidth (allocationOperand AllocPeer ty) ok
allocationWidth AllocCaf           ty ok = optSingletonWidth (allocationOperand AllocCaf ty) ok

public export
allocTypesOk : AllocKind -> List Ty -> Ty -> Bool
allocTypesOk kind args result = allocationInputs kind result == Just args

-- The immutable extent precedes the payload on these mutable objects.
public export
hasStoredExtent : Ty -> Bool
hasStoredExtent TBuffer      = True
hasStoredExtent (TIOArray _) = True
hasStoredExtent _            = False

-- The address determines whether an index is present and what it counts.
-- Byte offsets have no element alignment, even for a word-sized primitive.
public export
data BufferAddress a = RefCell a | ExtentOf a | LinearSlot a a | IOSlot a a | ByteOffset a a

public export
data BufferAction a = ReadCell | WriteCell a | ExchangeCell MemScope CacheHint a

export
record BufferAccess (a : Type) where
  constructor Access
  location : BufferAddress a
  element : Ty
  operation : BufferAction a

export
(.address) : BufferAccess a -> BufferAddress a
(.address) b = b.location

export
(.elementTy) : BufferAccess a -> Ty
(.elementTy) b = b.element

export
(.action) : BufferAccess a -> BufferAction a
(.action) b = b.operation

-- Typed operands and dynamic values share one access decoder. Only
-- an exchange moves a slot. The other operations must admit retention.
public export
decodeSlotAccess : BufferAction () -> Ty -> List (Ty, a) -> Maybe (BufferAccess a)
decodeSlotAccess op result args = case args of
  (TIORef t, ref) :: rest => typed (RefCell ref) t rest
  (TLArray 1 t, buf) :: (TInt W64 Signed, i) :: rest => typed (LinearSlot buf i) t rest
  (TIOArray t, buf) :: (TInt W64 Signed, i) :: rest => typed (IOSlot buf i) t rest
  [(t, buf)] => case op of
    ReadCell           => guard (hasStoredExtent t && result == TInt W64 Signed) $> Access (ExtentOf buf) result ReadCell
    WriteCell ()       => Nothing
    ExchangeCell _ _ () => Nothing
  (TBuffer, buf) :: (TInt W64 Signed, i) :: rest => case op of
    ReadCell => case rest of
      [] => guard (isPrimScalarTy result) $> Access (ByteOffset buf i) result ReadCell
      _  => Nothing
    WriteCell () => case rest of
      [(t, v)] => guard (result == TUnit && isPrimScalarTy t) $> Access (ByteOffset buf i) t (WriteCell v)
      _        => Nothing
    ExchangeCell _ _ () => Nothing
  _ => Nothing
  where
    typed : BufferAddress a -> Ty -> List (Ty, a) -> Maybe (BufferAccess a)
    typed loc t rest = case op of
      ReadCell => case rest of
        [] => guard (result == t && slotElementOk RetainSlot t) $> Access loc t ReadCell
        _  => Nothing
      WriteCell () => case rest of
        [(u, v)] => guard (result == TUnit && u == t && slotElementOk RetainSlot t) $> Access loc t (WriteCell v)
        _        => Nothing
      ExchangeCell sc ch () => case rest of
        [(u, v)] => guard (result == t && u == t && slotElementOk MoveSlot t) $> Access loc t (ExchangeCell sc ch v)
        _        => Nothing

public export
0 slotSignature : BufferAction () -> Ty -> List Ty -> Bool
slotSignature op result args = isJust (decodeSlotAccess op result (map (, ()) args))

-- A closed suspension may still allocate a fresh memo on each execution.
public export
memoCapturesOk : Bool -> List Ty -> Bool
memoCapturesOk True  ts = null ts
memoCapturesOk False ts = slotElementOkList MoveSlot ts

public export
data DropKind
  = DropFull | DropUniqueDeep | DropUnshare | DropToken | DropMaybeToken

public export
dropKindInfo : (op : DropKind) -> WireSymbol op
dropKindInfo DropFull       = TagByte 0 "full"
dropKindInfo DropUniqueDeep = TagByte 1 "unique"
dropKindInfo DropUnshare    = TagByte 2 "unshare"
dropKindInfo DropToken      = TagByte 3 "token"
dropKindInfo DropMaybeToken = TagByte 4 "maybe_token"

public export
dropKindCode : DropKind -> Bits8
dropKindCode d = (dropKindInfo d).wireByte

public export
allDropKinds : List DropKind
allDropKinds = [DropFull, DropUniqueDeep, DropUnshare, DropToken, DropMaybeToken]

public export
dropKindFromCode : Bits8 -> Maybe DropKind
dropKindFromCode = decodeCodeTable dropKindCode allDropKinds

public export
0 dropKindFromCodeCanon : (b : Bits8) -> (d : DropKind) -> dropKindFromCode b = Just d -> dropKindCode d = b
dropKindFromCodeCanon = decodeCodeTableCanon dropKindCode allDropKinds

public export
Eq DropKind where
  a == b = dropKindCode a == dropKindCode b

public export
dropKindName : DropKind -> String
dropKindName d = (dropKindInfo d).mnemonic

||| Strictly typed input relation for `OpDrop`:
||| - `DropToken` / `DropMaybeToken` accept only `TReuseTok`.
||| - `DropFull` / `DropUniqueDeep` reject `TReuseTok` (avoids `FaultTokenDropKind`).
||| - `DropUnshare` rejects strictly linear values (`TReuseTok`, `THolePtr`, `TBuilder`, ...).
public export
data DropTyping : DropKind -> List Ty -> Type where
  DTFull       : {auto 0 notTok : isReuseTokTy t = False} -> DropTyping DropFull [t]
  DTUniqueDeep : {auto 0 notTok : isReuseTokTy t = False} -> DropTyping DropUniqueDeep [t]
  DTUnshare    : {auto 0 notLin : isStrictlyLinearTy t = False} -> DropTyping DropUnshare [t]
  DTToken      : DropTyping DropToken      [TReuseTok]
  DTMaybeToken : DropTyping DropMaybeToken [TReuseTok]

public export
decideDropTyping : (dk : DropKind) -> (ts : List Ty) -> Maybe (DropTyping dk ts)
decideDropTyping DropFull       [t]         = map (\notTok => DTFull {notTok}) (decBoolFalse (isReuseTokTy t))
decideDropTyping DropUniqueDeep [t]         = map (\notTok => DTUniqueDeep {notTok}) (decBoolFalse (isReuseTokTy t))
decideDropTyping DropUnshare    [t]         = map (\notLin => DTUnshare {notLin}) (decBoolFalse (isStrictlyLinearTy t))
decideDropTyping DropToken      [TReuseTok] = Just DTToken
decideDropTyping DropMaybeToken [TReuseTok] = Just DTMaybeToken
decideDropTyping _              _           = Nothing
