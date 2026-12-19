-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed SQS Standard batch transport over `patchflight/host-abi/v1`
||| (`OpAwsSqsOp`, tag 6) matching Lane B (Grizzle/Den) and Lane C (`packages/aws`)
||| contracts (`SqsSendEntry`, `SqsReceivedMessage`, `SqsDeleteEntry`).
|||
||| Enforces the SQS batch cap (`<= 10` entries) at the Idris boundary, propagates
||| `requestId` and caller `deadlineMs` into `hostAdmit`, and never mutates any
||| durable watermark (PostgreSQL remains the sole authority).
module Patchflight.Host.SqsBatch

import Data.List
import Data.String
import Patchflight.Host.Core

%default total

public export
sqsMaxBatchSize : Nat
sqsMaxBatchSize = 10

public export
record SqsSendEntry where
  constructor MkSqsSendEntry
  entryId      : String
  body         : String
  delaySeconds : Nat

public export
record SqsReceivedMessage where
  constructor MkSqsReceivedMessage
  messageId     : String
  receiptHandle : String
  deliveryCount : Nat
  body          : String

public export
record SqsDeleteEntry where
  constructor MkSqsDeleteEntry
  entryId       : String
  receiptHandle : String

public export
record SqsBatchConfig where
  constructor MkSqsBatchConfig
  endpoint   : String
  queuePath  : String
  region     : String
  requestId  : Bits64
  ownerShard : Bits64
  generation : Bits64
  deadlineMs : Bits64
  byteBudget : Bits64

jsonEscape : String -> String
jsonEscape s = pack (go (unpack s))
  where
    go : List Char -> List Char
    go [] = []
    go ('"' :: cs)  = '\\' :: '"' :: go cs
    go ('\\' :: cs) = '\\' :: '\\' :: go cs
    go ('\n' :: cs) = '\\' :: 'n' :: go cs
    go ('\r' :: cs) = '\\' :: 'r' :: go cs
    go ('\t' :: cs) = '\\' :: 't' :: go cs
    go (c :: cs)    = c :: go cs

jsonStr : String -> String
jsonStr s = "\"" ++ jsonEscape s ++ "\""

encodeSendEntry : SqsSendEntry -> String
encodeSendEntry e =
  "{\"id\":" ++ jsonStr e.entryId
  ++ ",\"body\":" ++ jsonStr e.body
  ++ ",\"delay_seconds\":" ++ show e.delaySeconds ++ "}"

encodeDeleteEntry : SqsDeleteEntry -> String
encodeDeleteEntry e =
  "{\"id\":" ++ jsonStr e.entryId
  ++ ",\"receipt_handle\":" ++ jsonStr e.receiptHandle ++ "}"

encodeAwsEnvelope : SqsBatchConfig -> String -> String -> String
encodeAwsEnvelope cfg action innerBody =
  "{\"service\":\"sqs\",\"action\":" ++ jsonStr action
  ++ ",\"endpoint\":" ++ jsonStr cfg.endpoint
  ++ ",\"path\":" ++ jsonStr cfg.queuePath
  ++ ",\"region\":" ++ jsonStr cfg.region
  ++ ",\"body\":" ++ jsonStr innerBody ++ "}"

callSqs : HostHandle -> SqsBatchConfig -> String -> String -> IO (Either ResultTag Completion)
callSqs h cfg action innerBody =
  if cfg.deadlineMs == 0
    then pure (Left ResCancelled)
    else do
      let meta = MkRequestMeta OpAwsSqsOp cfg.requestId cfg.ownerShard cfg.generation cfg.deadlineMs cfg.byteBudget 0
          payload = encodeAwsEnvelope cfg action innerBody
      Right _ <- hostAdmit h meta payload | Left refusal => pure (Left refusal)
      Just comp <- hostPoll h cfg.ownerShard (max 1000 cfg.deadlineMs) (cast (min cfg.byteBudget 262144))
        | Nothing => pure (Left ResTransportError)
      case comp.tag of
        ResOk => pure (Right comp)
        other => pure (Left other)

||| Send up to 10 SQS Standard messages in one signed batch.
||| Refuses batches > 10 entries before crossing the C ABI.
export
sendSqsBatch : HostHandle -> SqsBatchConfig -> List SqsSendEntry -> IO (Either ResultTag Completion)
sendSqsBatch h cfg entries =
  if length entries > sqsMaxBatchSize
    then pure (Left ResRefusedBudgetExceeded)
    else callSqs h cfg "send_batch" ("[" ++ joinBy "," (map encodeSendEntry entries) ++ "]")

||| Receive up to 10 SQS Standard messages (clamped to 1..10) returning
||| `message_id`, latest `receipt_handle`, `delivery_count`, and `body`.
export
receiveSqsBatch : HostHandle -> SqsBatchConfig -> (maxMessages : Nat) -> IO (Either ResultTag Completion)
receiveSqsBatch h cfg maxMsgs =
  let cap = min sqsMaxBatchSize (max 1 maxMsgs) in
  callSqs h cfg "receive_batch" ("{\"max_messages\":" ++ show cap ++ "}")

||| Delete up to 10 SQS Standard messages by batch-local ID and latest receipt
||| handle, reporting per-entry ok / retryable_failure / permanent_failure.
export
deleteSqsBatch : HostHandle -> SqsBatchConfig -> List SqsDeleteEntry -> IO (Either ResultTag Completion)
deleteSqsBatch h cfg entries =
  if length entries > sqsMaxBatchSize
    then pure (Left ResRefusedBudgetExceeded)
    else callSqs h cfg "delete_batch" ("[" ++ joinBy "," (map encodeDeleteEntry entries) ++ "]")
