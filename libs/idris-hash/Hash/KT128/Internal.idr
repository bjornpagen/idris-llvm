-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Internal FFI boundary for RFC 9861 KT128 (32-byte XOF prefix).
|||
||| Callers use `Hash.KT128` for TTC build-input identities (`idris-llvm/ttc-input/v1`)
||| or `Hash.KT128.Raw` for raw RFC 9861 conformance and explicit customization tests.
module Hash.KT128.Internal

import Data.Bits
import Data.Buffer
import Data.Fin

%default total

export
stateBytes : Int
stateBytes = 512

export
digestBytes : Int
digestBytes = 32

%foreign "idris-llvm:idris_rt_kt128_init"
         "scheme,chez:(lambda (st dom) ((foreign-procedure \"idris_rt_chez_kt128_init\" (u8* uptr integer-64) void) st (bytevector-length st) dom))"
prim__kt128Init : Buffer -> Int -> PrimIO ()

%foreign "idris-llvm:idris_rt_kt128_update"
         "scheme,chez:(lambda (st src off len) ((foreign-procedure \"idris_rt_chez_kt128_update\" (u8* uptr u8* uptr integer-64 integer-64) void) st (bytevector-length st) src (bytevector-length src) off len))"
prim__kt128Update : Buffer -> Buffer -> Int -> Int -> PrimIO ()

%foreign "idris-llvm:idris_rt_kt128_finalize"
         "scheme,chez:(lambda (st out) ((foreign-procedure \"idris_rt_chez_kt128_finalize\" (u8* uptr u8* uptr) void) st (bytevector-length st) out (bytevector-length out)))"
prim__kt128Finalize : Buffer -> Buffer -> PrimIO ()

%foreign "idris-llvm:idris_rt_kt128_oneshot"
         "scheme,chez:(lambda (c coff clen s soff slen out) ((foreign-procedure \"idris_rt_chez_kt128_oneshot\" (u8* uptr integer-64 integer-64 u8* uptr integer-64 integer-64 u8* uptr) void) c (bytevector-length c) coff clen s (bytevector-length s) soff slen out (bytevector-length out)))"
prim__kt128Oneshot : Buffer -> Int -> Int -> Buffer -> Int -> Int -> Buffer -> PrimIO ()

public export
data Domain : Type where
  DomainRaw        : Domain
  DomainTtcInputV1 : Domain

domainCode : Domain -> Int
domainCode DomainRaw        = 0
domainCode DomainTtcInputV1 = 1

export
u64FromLE : Bits8 -> Bits8 -> Bits8 -> Bits8 -> Bits8 -> Bits8 -> Bits8 -> Bits8 -> Bits64
u64FromLE b0 b1 b2 b3 b4 b5 b6 b7 =
      cast b0
  .|. shiftL (cast b1) 8
  .|. shiftL (cast b2) 16
  .|. shiftL (cast b3) 24
  .|. shiftL (cast b4) 32
  .|. shiftL (cast b5) 40
  .|. shiftL (cast b6) 48
  .|. shiftL (cast b7) 56

export
readU64LE : HasIO io => Buffer -> Int -> io Bits64
readU64LE buf off = do
  b0 <- getBits8 buf off
  b1 <- getBits8 buf (off + 1)
  b2 <- getBits8 buf (off + 2)
  b3 <- getBits8 buf (off + 3)
  b4 <- getBits8 buf (off + 4)
  b5 <- getBits8 buf (off + 5)
  b6 <- getBits8 buf (off + 6)
  b7 <- getBits8 buf (off + 7)
  pure (u64FromLE b0 b1 b2 b3 b4 b5 b6 b7)

export
writeU64LE : HasIO io => Buffer -> Int -> Bits64 -> io ()
writeU64LE buf off x = do
  setBits8 buf off       (cast x)
  setBits8 buf (off + 1) (cast (shiftR x 8))
  setBits8 buf (off + 2) (cast (shiftR x 16))
  setBits8 buf (off + 3) (cast (shiftR x 24))
  setBits8 buf (off + 4) (cast (shiftR x 32))
  setBits8 buf (off + 5) (cast (shiftR x 40))
  setBits8 buf (off + 6) (cast (shiftR x 48))
  setBits8 buf (off + 7) (cast (shiftR x 56))

export
writeU32LE : HasIO io => Buffer -> Int -> Bits32 -> io ()
writeU32LE buf off x = do
  setBits8 buf off       (cast x)
  setBits8 buf (off + 1) (cast (shiftR x 8))
  setBits8 buf (off + 2) (cast (shiftR x 16))
  setBits8 buf (off + 3) (cast (shiftR x 24))

readWordsLE : HasIO io => Buffer -> io (Bits64, Bits64, Bits64, Bits64)
readWordsLE buf = do
  w0 <- readU64LE buf 0
  w1 <- readU64LE buf 8
  w2 <- readU64LE buf 16
  w3 <- readU64LE buf 24
  pure (w0, w1, w2, w3)

allocFixed : HasIO io => Int -> io Buffer
allocFixed n = do
  Just b <- newBuffer n | Nothing => emptyBuffer
  pure b

||| Incremental KT128 state bound to erased scope `s`.
export
data RawHasher : (0 s : Type) -> Type where
  MkRawHasher : (stateBuf : Buffer) -> (scratchBuf : Buffer) -> RawHasher s

export
updateBuf : HasIO io => RawHasher s -> Buffer -> Int -> Int -> io ()
updateBuf (MkRawHasher st _) src off len =
  primIO (prim__kt128Update st src off len)

export
updateByte : HasIO io => RawHasher s -> Bits8 -> io ()
updateByte (MkRawHasher st tmp) b = do
  setBits8 tmp 0 b
  primIO (prim__kt128Update st tmp 0 1)

export
updateWord32LE : HasIO io => RawHasher s -> Bits32 -> io ()
updateWord32LE (MkRawHasher st tmp) x = do
  writeU32LE tmp 0 x
  primIO (prim__kt128Update st tmp 0 4)

export
updateWord64LE : HasIO io => RawHasher s -> Bits64 -> io ()
updateWord64LE (MkRawHasher st tmp) x = do
  writeU64LE tmp 0 x
  primIO (prim__kt128Update st tmp 0 8)

export
withDomainWords : HasIO io => Domain -> ((0 s : Type) -> RawHasher s -> io a) ->
                  io (a, Bits64, Bits64, Bits64, Bits64)
withDomainWords dom body = do
  st  <- allocFixed stateBytes
  tmp <- allocFixed 8
  primIO (prim__kt128Init st (domainCode dom))
  res <- body () (MkRawHasher st tmp)
  out <- allocFixed digestBytes
  primIO (prim__kt128Finalize st out)
  (w0, w1, w2, w3) <- readWordsLE out
  pure (res, w0, w1, w2, w3)

export
oneshotWords : HasIO io => Buffer -> Int -> Int -> Buffer -> Int -> Int ->
               io (Bits64, Bits64, Bits64, Bits64)
oneshotWords cb coff clen sb soff slen = do
  out <- allocFixed digestBytes
  primIO (prim__kt128Oneshot cb coff clen sb soff slen out)
  readWordsLE out
