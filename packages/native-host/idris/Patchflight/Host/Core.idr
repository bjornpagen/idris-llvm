-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed Idris 2 interface to the separately verified Patchflight Tokio Host
||| Component (`patchflight/host-abi/v1`, matching `contracts/host-abi.v1.json`).
|||
||| Invariants enforced by representation:
||| - Opaque `HostHandle` constructed only after ABI revision + capability negotiation.
||| - Opaque `Ticket` binds `(ticketId, generation)` so retired generations cannot
|||   be forged or reused across calls.
||| - Closed `OperationTag` (1..10) and `ResultTag` (0..9) enums matching the
|||   versioned contract; no stringly-typed dispatch at the boundary.
||| - Zero foreign heap borrows: payloads are serialized into caller-owned
|||   `Buffer`s and copied synchronously by the host during admission.
||| - Zero Rust callbacks into Idris: completions are owner-pulled via `hostPoll`.
module Patchflight.Host.Core

import Data.Bits
import Data.Buffer
import Data.String
import Patchflight.Host.Internal.Native

%default total

------------------------------------------------------------------------------
-- Contract Identity & Capabilities (`contracts/host-abi.v1.json`)
------------------------------------------------------------------------------

public export
abiRevisionV1 : Bits64
abiRevisionV1 = 1

public export
expectedDigestPrefix : Bits64
expectedDigestPrefix = 0xbbef2850f7058540

public export
data HostCap
  = CapHttpHyperV1
  | CapPgPipelineV1
  | CapPijulNativeV1
  | CapAwsSdkV1
  | CapCheckerResidentV1

public export
capBit : HostCap -> Bits64
capBit CapHttpHyperV1       = 1
capBit CapPgPipelineV1      = 2
capBit CapPijulNativeV1     = 4
capBit CapAwsSdkV1          = 8
capBit CapCheckerResidentV1 = 16

public export
capMask : List HostCap -> Bits64
capMask = foldl (\acc, c => acc .|. capBit c) 0

public export
allCapsV1 : List HostCap
allCapsV1 =
  [ CapHttpHyperV1
  , CapPgPipelineV1
  , CapPijulNativeV1
  , CapAwsSdkV1
  , CapCheckerResidentV1
  ]

------------------------------------------------------------------------------
-- Limits, Operations & Result Algebra
------------------------------------------------------------------------------

public export
record HostLimits where
  constructor MkHostLimits
  maxInFlightRequests       : Bits64
  maxBufferedBytesPerStream : Bits64
  maxBlockingPoolThreads    : Bits64
  maxPayloadBytes           : Bits64
  reservedCancelCapacity    : Bits64

public export
defaultLimits : HostLimits
defaultLimits = MkHostLimits 1024 262144 8 16777216 64

public export
data OperationTag
  = OpHttpRequestAccept
  | OpHttpResponseSend
  | OpHttpSseEmit
  | OpPgPipelineExchange
  | OpPijulBlockingOp
  | OpAwsSqsOp
  | OpAwsS3Op
  | OpAwsEcsOp
  | OpCheckerSnapshotOp
  | OpCancelTicket

public export
operationCode : OperationTag -> Bits64
operationCode OpHttpRequestAccept  = 1
operationCode OpHttpResponseSend   = 2
operationCode OpHttpSseEmit        = 3
operationCode OpPgPipelineExchange = 4
operationCode OpPijulBlockingOp    = 5
operationCode OpAwsSqsOp           = 6
operationCode OpAwsS3Op            = 7
operationCode OpAwsEcsOp           = 8
operationCode OpCheckerSnapshotOp  = 9
operationCode OpCancelTicket       = 10

public export
data ResultTag
  = ResNone
  | ResOk
  | ResCredit
  | ResChunk
  | ResCancelled
  | ResRefusedOverload
  | ResRefusedBudgetExceeded
  | ResRefusedInvalidGeneration
  | ResTransportError
  | ResCommitUnknown

public export
Eq ResultTag where
  ResNone                     == ResNone                     = True
  ResOk                       == ResOk                       = True
  ResCredit                   == ResCredit                   = True
  ResChunk                    == ResChunk                    = True
  ResCancelled                == ResCancelled                = True
  ResRefusedOverload          == ResRefusedOverload          = True
  ResRefusedBudgetExceeded    == ResRefusedBudgetExceeded    = True
  ResRefusedInvalidGeneration == ResRefusedInvalidGeneration = True
  ResTransportError           == ResTransportError           = True
  ResCommitUnknown            == ResCommitUnknown            = True
  _                           == _                           = False

public export
Show ResultTag where
  show ResNone                     = "none"
  show ResOk                       = "ok"
  show ResCredit                   = "credit"
  show ResChunk                    = "chunk"
  show ResCancelled                = "cancelled"
  show ResRefusedOverload          = "refused_overload"
  show ResRefusedBudgetExceeded    = "refused_budget_exceeded"
  show ResRefusedInvalidGeneration = "refused_invalid_generation"
  show ResTransportError           = "transport_error"
  show ResCommitUnknown            = "commit_unknown"

decodeResultTag : Int64 -> ResultTag
decodeResultTag 0 = ResNone
decodeResultTag 1 = ResOk
decodeResultTag 2 = ResCredit
decodeResultTag 3 = ResChunk
decodeResultTag 4 = ResCancelled
decodeResultTag 5 = ResRefusedOverload
decodeResultTag 6 = ResRefusedBudgetExceeded
decodeResultTag 7 = ResRefusedInvalidGeneration
decodeResultTag 8 = ResTransportError
decodeResultTag 9 = ResCommitUnknown
decodeResultTag _ = ResTransportError

public export
data HostInitError
  = ErrAbiMismatch
  | ErrUnsupportedCapabilities
  | ErrInvalidLimits
  | ErrAlreadyInitialized
  | ErrRuntimeStartFailed
  | ErrAllocFailed

public export
Show HostInitError where
  show ErrAbiMismatch             = "abi_revision_mismatch"
  show ErrUnsupportedCapabilities = "unsupported_capabilities"
  show ErrInvalidLimits           = "invalid_limits"
  show ErrAlreadyInitialized      = "already_initialized_single_runtime_only"
  show ErrRuntimeStartFailed      = "tokio_runtime_start_failed"
  show ErrAllocFailed             = "buffer_alloc_failed"

------------------------------------------------------------------------------
-- Opaque Handles, Tickets, Completions & Stats
------------------------------------------------------------------------------

export
data HostHandle : Type where
  MkHostHandle : Bits64 -> HostHandle

public export
record RequestMeta where
  constructor MkRequestMeta
  operation          : OperationTag
  requestId          : Bits64
  ownerShard         : Bits64
  generation         : Bits64
  deadlineMs         : Bits64
  byteBudget         : Bits64
  t11ExchangeCeiling : Bits64

public export
record Ticket where
  constructor MkTicket
  ticketId   : Bits64
  generation : Bits64

public export
record Completion where
  constructor MkCompletion
  tag             : ResultTag
  ticketId        : Bits64
  generation      : Bits64
  requestId       : Bits64
  bodyLength      : Bits64
  pgExchangesUsed : Bits64
  detailCode      : Bits64
  body            : String

public export
record HostStats where
  constructor MkHostStats
  admitted                : Bits64
  inFlight                : Bits64
  completed               : Bits64
  cancelled               : Bits64
  retired                 : Bits64
  refusedOverload         : Bits64
  refusedBudget           : Bits64
  refusedGen              : Bits64
  pgWireExchanges         : Bits64
  unknownEffectsJournaled : Bits64

------------------------------------------------------------------------------
-- Exact Little-Endian Buffer Codecs (No Native-Word Endian Assumptions)
------------------------------------------------------------------------------

putU64LE : Buffer -> Int -> Bits64 -> IO ()
putU64LE buf off v = do
  setBits8 buf off       (cast (v .&. 0xFF))
  setBits8 buf (off + 1) (cast (shiftR v 8 .&. 0xFF))
  setBits8 buf (off + 2) (cast (shiftR v 16 .&. 0xFF))
  setBits8 buf (off + 3) (cast (shiftR v 24 .&. 0xFF))
  setBits8 buf (off + 4) (cast (shiftR v 32 .&. 0xFF))
  setBits8 buf (off + 5) (cast (shiftR v 40 .&. 0xFF))
  setBits8 buf (off + 6) (cast (shiftR v 48 .&. 0xFF))
  setBits8 buf (off + 7) (cast (shiftR v 56 .&. 0xFF))

getU64LE : Buffer -> Int -> IO Bits64
getU64LE buf off = do
  b0 <- getBits8 buf off
  b1 <- getBits8 buf (off + 1)
  b2 <- getBits8 buf (off + 2)
  b3 <- getBits8 buf (off + 3)
  b4 <- getBits8 buf (off + 4)
  b5 <- getBits8 buf (off + 5)
  b6 <- getBits8 buf (off + 6)
  b7 <- getBits8 buf (off + 7)
  pure (   cast b0
       .|. shiftL (cast b1) 8
       .|. shiftL (cast b2) 16
       .|. shiftL (cast b3) 24
       .|. shiftL (cast b4) 32
       .|. shiftL (cast b5) 40
       .|. shiftL (cast b6) 48
       .|. shiftL (cast b7) 56)

stringToBuffer : String -> IO (Maybe (Buffer, Int64))
stringToBuffer s = do
  let n = stringByteLength s
  Just b <- newBuffer (max 1 n) | Nothing => pure Nothing
  when (n > 0) (setString b 0 s)
  pure (Just (b, cast n))

------------------------------------------------------------------------------
-- Host Lifecycle & Operations
------------------------------------------------------------------------------

export
verifyLoadedContract : IO Bool
verifyLoadedContract = do
  got <- primIO prim__contractDigestPrefix
  pure (got == expectedDigestPrefix)

export
hostInit : Bits64 -> List HostCap -> HostLimits -> IO (Either HostInitError HostHandle)
hostInit rev caps lim = do
  Just buf <- newBuffer 40 | Nothing => pure (Left ErrAllocFailed)
  putU64LE buf 0  lim.maxInFlightRequests
  putU64LE buf 8  lim.maxBufferedBytesPerStream
  putU64LE buf 16 lim.maxBlockingPoolThreads
  putU64LE buf 24 lim.maxPayloadBytes
  putU64LE buf 32 lim.reservedCancelCapacity
  rc <- primIO (prim__hostInit rev (capMask caps) buf 40)
  pure $ if rc > 0 then Right (MkHostHandle (cast rc))
         else case rc of
                (-1) => Left ErrAbiMismatch
                (-2) => Left ErrUnsupportedCapabilities
                (-3) => Left ErrInvalidLimits
                (-4) => Left ErrAlreadyInitialized
                _    => Left ErrRuntimeStartFailed

export
hostAdmit : HostHandle -> RequestMeta -> String -> IO (Either ResultTag Ticket)
hostAdmit (MkHostHandle h) meta payload = do
  Just metaBuf <- newBuffer 56 | Nothing => pure (Left ResTransportError)
  putU64LE metaBuf 0  (operationCode meta.operation)
  putU64LE metaBuf 8  meta.requestId
  putU64LE metaBuf 16 meta.ownerShard
  putU64LE metaBuf 24 meta.generation
  putU64LE metaBuf 32 meta.deadlineMs
  putU64LE metaBuf 40 meta.byteBudget
  putU64LE metaBuf 48 meta.t11ExchangeCeiling
  Just (payBuf, payLen) <- stringToBuffer payload | Nothing => pure (Left ResTransportError)
  Just outBuf <- newBuffer 16 | Nothing => pure (Left ResTransportError)
  rc <- primIO (prim__hostAdmit h metaBuf 56 payBuf payLen outBuf 16)
  case decodeResultTag rc of
    ResOk => do
      tid <- getU64LE outBuf 0
      gen <- getU64LE outBuf 8
      pure (Right (MkTicket tid gen))
    refusal => pure (Left refusal)

export
hostCancel : HostHandle -> Ticket -> IO ResultTag
hostCancel (MkHostHandle h) t =
  decodeResultTag <$> primIO (prim__hostCancel h t.ticketId t.generation)

export
hostPoll : HostHandle -> (ownerShard : Bits64) -> (waitMs : Bits64) -> (maxBodyBytes : Int) -> IO (Maybe Completion)
hostPoll (MkHostHandle h) shard waitMs cap = do
  let bodyCap = max 64 cap
  Just hdrBuf  <- newBuffer 56      | Nothing => pure Nothing
  Just bodyBuf <- newBuffer bodyCap | Nothing => pure Nothing
  rc <- primIO (prim__hostPoll h shard waitMs hdrBuf 56 bodyBuf (cast bodyCap))
  case decodeResultTag rc of
    ResNone => pure Nothing
    tag => do
      tid    <- getU64LE hdrBuf 8
      gen    <- getU64LE hdrBuf 16
      reqId  <- getU64LE hdrBuf 24
      bLen   <- getU64LE hdrBuf 32
      pgUsed <- getU64LE hdrBuf 40
      detail <- getU64LE hdrBuf 48
      let takeLen : Int = min bodyCap (cast bLen)
      txt <- if takeLen > 0 then getString bodyBuf 0 takeLen else pure ""
      pure (Just (MkCompletion tag tid gen reqId bLen pgUsed detail txt))

export
hostStats : HostHandle -> IO (Maybe HostStats)
hostStats (MkHostHandle h) = do
  Just buf <- newBuffer 80 | Nothing => pure Nothing
  rc <- primIO (prim__hostStats h buf 80)
  if rc /= 1 then pure Nothing else do
    s0 <- getU64LE buf 0
    s1 <- getU64LE buf 8
    s2 <- getU64LE buf 16
    s3 <- getU64LE buf 24
    s4 <- getU64LE buf 32
    s5 <- getU64LE buf 40
    s6 <- getU64LE buf 48
    s7 <- getU64LE buf 56
    s8 <- getU64LE buf 64
    s9 <- getU64LE buf 72
    pure (Just (MkHostStats s0 s1 s2 s3 s4 s5 s6 s7 s8 s9))

export
hostShutdown : HostHandle -> (drainTimeoutMs : Bits64) -> IO Int64
hostShutdown (MkHostHandle h) drainMs = primIO (prim__hostShutdown h drainMs)
