-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-source external runtime, foreign, and shard-fork symbol table.
module UOp.ExtSym

import UOp.Bits
import UOp.Effects
import UOp.Types

%default total

||| Per-argument ownership convention at call and region boundaries.
public export
data OwnershipMode = Borrow | Owned | Unique

public export
Eq OwnershipMode where
  Borrow == Borrow = True
  Owned  == Owned  = True
  Unique == Unique = True
  _      == _      = False

public export
Show OwnershipMode where
  show Borrow = "borrow"
  show Owned  = "own"
  show Unique = "uniq"

public export
ownershipCode : OwnershipMode -> Bits8
ownershipCode Borrow = 0
ownershipCode Owned  = 1
ownershipCode Unique = 2

public export
ownershipFromCode : Bits8 -> Maybe OwnershipMode
ownershipFromCode 0 = Just Borrow
ownershipFromCode 1 = Just Owned
ownershipFromCode 2 = Just Unique
ownershipFromCode _ = Nothing

||| LLVM memory effect summary for external symbols.
public export
data MemEffect = MemNone | MemRead | MemArgMemRead | MemWrite

public export
Eq MemEffect where
  MemNone       == MemNone       = True
  MemRead       == MemRead       = True
  MemArgMemRead == MemArgMemRead = True
  MemWrite      == MemWrite      = True
  _             == _             = False

public export
record ExtFlags where
  constructor MkExtFlags
  isFork            : Bool
  isAllocatorHelper : Bool
  foldable          : Bool
  writesRc          : Bool
  noReturn          : Bool
  cold              : Bool
  alwaysInline      : Bool

public export
defaultExtFlags : ExtFlags
defaultExtFlags = MkExtFlags False False False False False False False

public export
record ExtSym where
  constructor MkExtSym
  symId     : Nat
  name      : String
  params    : List (Ty, OwnershipMode)
  ret       : Ty
  effects   : Effects
  mem       : MemEffect
  allocates : Bool
  flags     : ExtFlags

||| An `OpExtCall` may enter the scoped pure hash-cons table ONLY when it is
||| effect-free, touches no memory, does not allocate, does not touch RC, and
||| is never a shard fork boundary.
public export
extCanHashCons : ExtSym -> Bool
extCanHashCons s =
     canEliminate s.effects
  && s.mem == MemNone
  && not s.allocates
  && not s.flags.writesRc
  && not s.flags.isFork

-- Core runtime ABI entries matching runtime/Tables/idris_rt_ops.h

public export
symIoPutStr : ExtSym
symIoPutStr = MkExtSym 0 "idris_rt_io_put_str" [(TStr, Borrow)] TUnit effIO MemWrite False defaultExtFlags

public export
symIoPutChar : ExtSym
symIoPutChar = MkExtSym 1 "idris_rt_io_put_char" [(TChar, Borrow)] TUnit effIO MemWrite False defaultExtFlags

public export
symIoPutS : ExtSym
symIoPutS = MkExtSym 2 "idris_rt_io_put_s" [(TInt W64 Signed, Borrow)] TUnit effIO MemWrite False defaultExtFlags

public export
symExit : ExtSym
symExit = MkExtSym 3 "idris_rt_exit" [(TInt W8 Unsigned, Borrow)] TUnit effExit MemWrite False
  ({ noReturn := True } defaultExtFlags)

public export
symStrLength : ExtSym
symStrLength = MkExtSym 4 "idris_rt_str_length" [(TStr, Borrow)] (TInt W64 Signed) pureEff MemArgMemRead False
  ({ foldable := True } defaultExtFlags)

public export
symStrBytesLength : ExtSym
symStrBytesLength = MkExtSym 5 "idris_rt_str_bytes_length" [(TStr, Borrow)] (TInt W64 Signed) pureEff MemArgMemRead False
  ({ foldable := True } defaultExtFlags)

public export
symStrScalarBytes : ExtSym
symStrScalarBytes = MkExtSym 6 "idris_rt_str_scalar_bytes" [(TChar, Borrow)] (TInt W64 Signed) pureEff MemNone False
  ({ foldable := True } defaultExtFlags)

public export
symStrFreeze : ExtSym
symStrFreeze = MkExtSym 7 "idris_rt_str_freeze" [(TBuilder, Owned)] TStr pureEff MemWrite False defaultExtFlags

public export
symBigAdd : ExtSym
symBigAdd = MkExtSym 8 "idris_rt_big_add" [(TBig, Borrow), (TBig, Borrow)] TBig pureEff MemWrite True
  ({ foldable := True, alwaysInline := True } defaultExtFlags)

public export
symBigCmp : ExtSym
symBigCmp = MkExtSym 9 "idris_rt_big_cmp" [(TBig, Borrow), (TBig, Borrow)] (TInt W32 Signed) pureEff MemRead False
  ({ foldable := True, alwaysInline := True } defaultExtFlags)

public export
symNatFromBig : ExtSym
symNatFromBig = MkExtSym 10 "idris_rt_nat_from_big" [(TBig, Borrow)] TBig pureEff MemWrite False
  ({ foldable := True, writesRc := True, alwaysInline := True } defaultExtFlags)

public export
symToInt : ExtSym
symToInt = MkExtSym 11 "idris_rt_to_int" [(TF64, Borrow)] (TInt W64 Signed) pureEff MemNone False
  ({ foldable := True } defaultExtFlags)

public export
symArenaOpen : ExtSym
symArenaOpen = MkExtSym 12 "idris_rt_arena_open" [(TInt W64 Signed, Borrow)] THandle pureEff MemWrite True defaultExtFlags

public export
symArenaClose : ExtSym
symArenaClose = MkExtSym 13 "idris_rt_arena_close" [(THandle, Owned)] TUnit pureEff MemWrite False defaultExtFlags

public export
symMemrefCopy : ExtSym
symMemrefCopy = MkExtSym 14 "idris_rt_memref_copy" [(TInt W64 Signed, Borrow), (TInt W32 Signed, Borrow), (THandle, Borrow), (THandle, Borrow)] TUnit pureEff MemWrite False defaultExtFlags

public export
symShardFork : ExtSym
symShardFork = MkExtSym 15 "idris_rt_shard_fork" [(TClosure 0, Owned)] THandle effIO MemWrite True
  ({ isFork := True } defaultExtFlags)

public export
coreExtSyms : List ExtSym
coreExtSyms =
  [ symIoPutStr, symIoPutChar, symIoPutS, symExit
  , symStrLength, symStrBytesLength, symStrScalarBytes, symStrFreeze
  , symBigAdd, symBigCmp, symNatFromBig, symToInt
  , symArenaOpen, symArenaClose, symMemrefCopy, symShardFork
  ]

public export
lookupExtSym : Nat -> List ExtSym -> Maybe ExtSym
lookupExtSym _ [] = Nothing
lookupExtSym k (s :: ss) = if s.symId == k then Just s else lookupExtSym k ss

public export
lookupExtSymByName : String -> List ExtSym -> Maybe ExtSym
lookupExtSymByName _ [] = Nothing
lookupExtSymByName nm (s :: ss) = if s.name == nm then Just s else lookupExtSymByName nm ss
