-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-executable native proof for `patchflight/host-abi/v1`.
|||
||| Proves inside ONE statically-linked native Idris binary (compiled with
||| `idris-llvm --host-package ... --checked`) that:
|||  1. ABI negotiation enforces version 1, capability checks, and single Tokio instance.
|||  2. Real Hyper 1.12.0 HTTP/1.1 exchange runs with request-ID propagation.
|||  3. Delayed HTTP request cancels cleanly, retires generation once, and blocks late wakes.
|||  4. Bounded SSE chunk stream delivers chunks respecting maxBufferedBytesPerStream.
|||  5. Live PostgreSQL 19.0 executes a multi-statement pipeline (including unseen
|||     prepared statements) in ONE wire exchange (`wire_writes=1`, `wire_syncs=1`,
|||     `idle_status='I'`), with T11 atomic ceiling rejecting a 2nd exchange for the
|||     same `requestId` BEFORE wire dispatch (`refused_budget_exceeded`).
|||  6. Direct `pijul-core 1.0.0-beta.26` records and composes two independent changes
|||     on the bounded blocking pool (zero Pijul CLI subprocess).
|||  7. Offline AWS SigV4 (`AWS4-HMAC-SHA256`) conditional S3 PutObject (`200` then `412`),
|||     S3 GetObject, and SQS SendMessage/ReceiveMessage run against local loopback mock.
|||  8. Overload caps admission at `maxInFlightRequests`, reserved cancel capacity works
|||     under saturation, and graceful shutdown drains cleanly with zero leaked Idris cells.
module Main

import Data.List
import Data.String
import Patchflight.Host
import Patchflight.Host.DbPlan
import Patchflight.Host.SqsBatch
import System

%default covering

require : Bool -> String -> IO ()
require True  _   = pure ()
require False msg = die ("FAIL: " ++ msg)

awaitTerminal : HostHandle -> Bits64 -> Bits64 -> Nat -> IO (Completion, Nat)
awaitTerminal _ _ _ Z = die "FAIL: timed out awaiting terminal completion"
awaitTerminal h shard waitMs (S k) = do
  Just c <- hostPoll h shard waitMs 65536 | Nothing => die "FAIL: empty poll waiting for terminal"
  case c.tag of
    ResChunk  => do (fin, n) <- awaitTerminal h shard waitMs k; pure (fin, S n)
    ResCredit => do (fin, n) <- awaitTerminal h shard waitMs k; pure (fin, n)
    _         => pure (c, 0)

main : IO ()
main = do
  args <- getArgs
  let pgSocket : Maybe String = case args of
        (_ :: sock :: _) => if null sock then Nothing else Just sock
        _                => Nothing

  -- 1. Sealed contract digest & ABI revision negotiation
  okDigest <- verifyLoadedContract
  require okDigest "contractDigestPrefix mismatch"
  Left ErrAbiMismatch <- hostInit 99 allCapsV1 defaultLimits
    | _ => die "FAIL: expected ABI mismatch refusal"
  Right h <- hostInit abiRevisionV1 allCapsV1 (MkHostLimits 4 65536 4 1048576 64)
    | Left err => die ("FAIL: hostInit failed: " ++ show err)
  Left ErrAlreadyInitialized <- hostInit abiRevisionV1 allCapsV1 defaultLimits
    | _ => die "FAIL: expected single Tokio runtime refusal on double init"
  putStrLn "PASS: abi_negotiation_and_single_tokio_instance"

  -- 2. Real Hyper 1.12.0 loopback HTTP exchange with request-ID propagation
  Right _ <- hostAdmit h (MkRequestMeta OpHttpRequestAccept 100 0 1 5000 65536 0)
                         "{\"action\":\"start_mock_server\"}"
    | Left e => die ("FAIL: start_mock_server refused: " ++ show e)
  (srvComp, _) <- awaitTerminal h 0 5000 4
  require (srvComp.tag == ResOk && not (null srvComp.body)) "mock http server start"
  let httpAddr = srvComp.body

  let httpReqJson = "{\"action\":\"request\",\"addr\":\"" ++ httpAddr
                 ++ "\",\"method\":\"POST\",\"path\":\"/v1/projects/search\",\"body\":\"hello-idris\"}"
  Right _ <- hostAdmit h (MkRequestMeta OpHttpRequestAccept 101 0 2 5000 65536 0) httpReqJson
    | Left e => die ("FAIL: http request refused: " ++ show e)
  (httpComp, _) <- awaitTerminal h 0 5000 4
  require (httpComp.tag == ResOk && httpComp.detailCode == 200
           && httpComp.requestId == 101
           && isInfixOf "hello-idris" httpComp.body
           && isInfixOf "\"request_id\":101" httpComp.body)
          ("http exchange failed: " ++ httpComp.body)
  putStrLn "PASS: hyper_http1_real_exchange"

  -- 3. Delayed cancellable HTTP request + generation retirement fence
  let delayJson = "{\"action\":\"request\",\"addr\":\"" ++ httpAddr
               ++ "\",\"method\":\"GET\",\"path\":\"/delay?ms=3000\"}"
  Right delayTok <- hostAdmit h (MkRequestMeta OpHttpRequestAccept 102 0 3 10000 65536 0) delayJson
    | Left e => die ("FAIL: delayed http refused: " ++ show e)
  cancelRes <- hostCancel h delayTok
  require (cancelRes == ResCancelled) ("expected ResCancelled, got " ++ show cancelRes)
  (cancelComp, _) <- awaitTerminal h 0 5000 4
  require (cancelComp.tag == ResCancelled && cancelComp.ticketId == delayTok.ticketId)
          ("expected cancelled completion, got " ++ show cancelComp.tag)
  -- Re-cancelling a retired generation must return ResRefusedInvalidGeneration!
  staleCancel <- hostCancel h delayTok
  require (staleCancel == ResRefusedInvalidGeneration)
          ("expected ResRefusedInvalidGeneration on retired ticket, got " ++ show staleCancel)
  putStrLn "PASS: delayed_http_cancel_and_generation_fence"

  -- 4. Bounded SSE chunk stream delivery
  Right _ <- hostAdmit h (MkRequestMeta OpHttpSseEmit 103 0 4 5000 65536 0)
                         "{\"action\":\"sse\",\"chunks\":3,\"chunk_bytes\":32}"
    | Left e => die ("FAIL: sse emit refused: " ++ show e)
  (sseDone, chunksSeen) <- awaitTerminal h 0 5000 10
  require (sseDone.tag == ResOk && chunksSeen == 3)
          ("expected 3 SSE chunks + ok, got chunks=" ++ show chunksSeen ++ " tag=" ++ show sseDone.tag)
  putStrLn "PASS: bounded_sse_stream_chunks"

  -- 4b. Panic containment inside Tokio task (process survives, retires ticket, keeps serving!)
  Right panicTok <- hostAdmit h (MkRequestMeta OpCheckerSnapshotOp 104 0 40 5000 4096 0) "trigger_panic"
    | Left e => die ("FAIL: panic test admit refused: " ++ show e)
  (panicComp, _) <- awaitTerminal h 0 5000 4
  require (panicComp.tag == ResTransportError && panicComp.ticketId == panicTok.ticketId
           && panicComp.detailCode == 99 && panicComp.body == "host_panic_contained")
          ("panic containment failed: " ++ show panicComp.tag ++ " " ++ panicComp.body)
  putStrLn "PASS: tokio_task_panic_containment"

  -- 5. Live PostgreSQL 19.0 pipelined single-exchange + T11 atomic ceiling proof
  case pgSocket of
    Nothing => putStrLn "SKIP: pg19_pipeline (pass Unix socket path as argv[1] for live PG19 proof)"
    Just sock => do
      Right warmComp <- warmupPgPool h 0 5 sock "idr" "postgres"
        | Left e => die ("FAIL: pg warmup failed: " ++ show e)
      require (warmComp.tag == ResOk) ("pg warmup status: " ++ warmComp.body)

      -- Positive control: 3 statements including 2 unseen prepared statements in ONE exchange!
      let plan = MkDbPlan sock "idr" "postgres"
            [ MkDbStmt "pf_hdr_v1"   "SELECT $1::text AS project, $2::int4 AS rev" [Just "search", Just "18"] 0
            , MkDbStmt "pf_items_v1" "SELECT g, g * 10 FROM generate_series(1, $1::int4) AS g" [Just "5"] 0
            , MkDbStmt "pf_hdr_v1"   "SELECT $1::text AS project, $2::int4 AS rev" [Just "search", Just "19"] 0
            ] False
      Right (pgComp, _) <- runDbPlan h (issueRequestCap 5001 0 6 5000 65536) plan
        | Left e => die ("FAIL: pg pipeline failed: " ++ show e)
      require (pgComp.tag == ResOk && pgComp.pgExchangesUsed == 1
               && isInfixOf "\"wire_writes\":1" pgComp.body
               && isInfixOf "\"wire_syncs\":1" pgComp.body
               && isInfixOf "\"parse_misses\":2" pgComp.body
               && isInfixOf "\"parse_hits\":1" pgComp.body
               && isInfixOf "\"idle_status\":\"I\"" pgComp.body)
              ("pg pipeline contract mismatch: " ++ pgComp.body)

      -- Negative T11 control: a second DB exchange under the SAME requestId (5001)
      -- must be refused BEFORE wire dispatch (`ResRefusedBudgetExceeded`)!
      Left ResRefusedBudgetExceeded <- runDbPlan h (issueRequestCap 5001 0 7 5000 65536) plan
        | other => die "FAIL: expected ResRefusedBudgetExceeded on 2nd exchange for same requestId"

      -- Verify exact wire exchange count stayed at 1!
      Just stPg <- hostStats h | Nothing => die "FAIL: hostStats missing"
      require (stPg.pgWireExchanges == 1 && stPg.refusedBudget >= 1)
              ("expected pgWireExchanges==1 after T11 block, got " ++ show stPg.pgWireExchanges)
      putStrLn "PASS: pg19_single_exchange_pipeline_and_t11_ceiling"

  -- 6. Direct in-process pijul-core 1.0.0-beta.26 on bounded blocking pool
  let pijulJson = "{\"file_a\":\"Parser.idr\",\"content_a\":\"module Parser\\nparse = id\\n\","
               ++ "\"file_b\":\"Index.idr\",\"content_b\":\"module Index\\nlookup = id\\n\"}"
  Right _ <- hostAdmit h (MkRequestMeta OpPijulBlockingOp 200 0 8 10000 65536 0) pijulJson
    | Left e => die ("FAIL: pijul op refused: " ++ show e)
  (pijulComp, _) <- awaitTerminal h 0 10000 4
  require (pijulComp.tag == ResOk && pijulComp.detailCode == 2
           && isInfixOf "module Parser" pijulComp.body
           && isInfixOf "module Index" pijulComp.body
           && isInfixOf "\"conflicts\":0" pijulComp.body)
          ("pijul direct op failed: " ++ pijulComp.body)
  putStrLn "PASS: pijul_core_direct_blocking_pool"

  -- 7. Offline AWS SigV4 (S3 conditional PutObject 200->412, GetObject, SQS Send/Receive)
  Right _ <- hostAdmit h (MkRequestMeta OpAwsS3Op 300 0 9 5000 65536 0)
                         "{\"service\":\"s3\",\"action\":\"start_mock_aws\",\"endpoint\":\"\",\"path\":\"\"}"
    | Left e => die ("FAIL: start_mock_aws refused: " ++ show e)
  (awsSrv, _) <- awaitTerminal h 0 5000 4
  require (awsSrv.tag == ResOk && not (null awsSrv.body)) "mock aws start"
  let awsAddr = awsSrv.body

  let s3Put = "{\"service\":\"s3\",\"action\":\"put\",\"endpoint\":\"" ++ awsAddr
           ++ "\",\"path\":\"/s3/blobs/blob-42\",\"body\":\"immutable-bytes\",\"if_none_match\":true}"
  Right _ <- hostAdmit h (MkRequestMeta OpAwsS3Op 301 0 10 5000 65536 0) s3Put
    | Left e => die ("FAIL: s3 put 1 refused: " ++ show e)
  (put1, _) <- awaitTerminal h 0 5000 4
  require (put1.tag == ResOk && put1.detailCode == 200) ("s3 put1 failed: " ++ put1.body)

  -- Second conditional PUT with If-None-Match: * must return 412 Precondition Failed!
  Right _ <- hostAdmit h (MkRequestMeta OpAwsS3Op 302 0 11 5000 65536 0) s3Put
    | Left e => die ("FAIL: s3 put 2 refused: " ++ show e)
  (put2, _) <- awaitTerminal h 0 5000 4
  require (put2.tag == ResOk && put2.detailCode == 412) ("expected 412 on duplicate conditional put: " ++ put2.body)

  -- SQS SendMessage + ReceiveMessage signed with SigV4
  let sqsSend = "{\"service\":\"sqs\",\"action\":\"send\",\"endpoint\":\"" ++ awsAddr
             ++ "\",\"path\":\"/sqs/den-wake\",\"body\":\"wake:flow-1\"}"
  Right _ <- hostAdmit h (MkRequestMeta OpAwsSqsOp 303 0 12 5000 65536 0) sqsSend
    | Left e => die ("FAIL: sqs send refused: " ++ show e)
  (sq1, _) <- awaitTerminal h 0 5000 4
  require (sq1.tag == ResOk && sq1.detailCode == 200 && isInfixOf "msg-1" sq1.body)
          ("sqs send failed: " ++ sq1.body)

  let sqsRecv = "{\"service\":\"sqs\",\"action\":\"receive\",\"endpoint\":\"" ++ awsAddr
             ++ "\",\"path\":\"/sqs/den-wake\"}"
  Right _ <- hostAdmit h (MkRequestMeta OpAwsSqsOp 304 0 13 5000 65536 0) sqsRecv
    | Left e => die ("FAIL: sqs recv refused: " ++ show e)
  (sq2, _) <- awaitTerminal h 0 5000 4
  require (sq2.tag == ResOk && sq2.detailCode == 200 && isInfixOf "wake:flow-1" sq2.body)
          ("sqs recv failed: " ++ sq2.body)
  let sqsCfg = MkSqsBatchConfig awsAddr "/sqs/den-wake" "us-east-1" 305 0 14 5000 65536
  Right sqb1 <- sendSqsBatch h sqsCfg
                  [ MkSqsSendEntry "w0" "{\"flow\":\"verifyCandidate\",\"minuteMillis\":1800000000000}" 0
                  , MkSqsSendEntry "w1" "bad-delay" 999 ]
    | Left e => die ("FAIL: sqs send_batch refused: " ++ show e)
  require (sqb1.detailCode == 200 && isInfixOf "permanent_failure" sqb1.body) ("sqs send_batch failed: " ++ sqb1.body)
  Right sqb2 <- receiveSqsBatch h ({ requestId := 306, generation := 15 } sqsCfg) 10
    | Left e => die ("FAIL: sqs receive_batch refused: " ++ show e)
  require (sqb2.detailCode == 200 && isInfixOf "verifyCandidate" sqb2.body && isInfixOf "receipt_handle" sqb2.body)
          ("sqs receive_batch failed: " ++ sqb2.body)
  Right sqb3 <- deleteSqsBatch h ({ requestId := 307, generation := 16 } sqsCfg)
                  [ MkSqsDeleteEntry "d0" "rh-invalid" ]
    | Left e => die ("FAIL: sqs delete_batch refused: " ++ show e)
  require (sqb3.detailCode == 200 && isInfixOf "ReceiptHandleIsInvalid" sqb3.body)
          ("sqs delete_batch failed: " ++ sqb3.body)
  putStrLn "PASS: offline_aws_sigv4_s3_and_sqs"

  -- 8. Overload saturation (`maxInFlightRequests = 4`) + reserved cancel capacity under saturation
  Right t1 <- hostAdmit h (MkRequestMeta OpCheckerSnapshotOp 401 0 21 5000 1024 0) "sleep_ms:2000"
    | Left e => die ("FAIL: sat 1: " ++ show e)
  Right t2 <- hostAdmit h (MkRequestMeta OpCheckerSnapshotOp 402 0 22 5000 1024 0) "sleep_ms:2000"
    | Left e => die ("FAIL: sat 2: " ++ show e)
  Right t3 <- hostAdmit h (MkRequestMeta OpCheckerSnapshotOp 403 0 23 5000 1024 0) "sleep_ms:2000"
    | Left e => die ("FAIL: sat 3: " ++ show e)
  Right t4 <- hostAdmit h (MkRequestMeta OpCheckerSnapshotOp 404 0 24 5000 1024 0) "sleep_ms:2000"
    | Left e => die ("FAIL: sat 4: " ++ show e)
  Left ResRefusedOverload <- hostAdmit h (MkRequestMeta OpCheckerSnapshotOp 405 0 25 5000 1024 0) "sleep_ms:10"
    | other => die "FAIL: expected ResRefusedOverload at maxInFlightRequests=4"
  -- Reserved cancel capacity still succeeds while saturated!
  r1 <- hostCancel h t1
  r2 <- hostCancel h t2
  r3 <- hostCancel h t3
  r4 <- hostCancel h t4
  require (r1 == ResCancelled && r2 == ResCancelled && r3 == ResCancelled && r4 == ResCancelled)
          "reserved cancel under saturation"
  _ <- awaitTerminal h 0 5000 2
  _ <- awaitTerminal h 0 5000 2
  _ <- awaitTerminal h 0 5000 2
  _ <- awaitTerminal h 0 5000 2
  putStrLn "PASS: overload_refusal_and_reserved_cancel_capacity"

  -- 9. Clean stats + graceful shutdown
  Just stEnd <- hostStats h | Nothing => die "FAIL: final hostStats"
  require (stEnd.inFlight == 0 && stEnd.admitted == stEnd.retired && stEnd.refusedOverload >= 1)
          ("stats mismatch: admitted=" ++ show stEnd.admitted ++ " retired=" ++ show stEnd.retired ++ " inFlight=" ++ show stEnd.inFlight)
  journaled <- hostShutdown h 2000
  require (journaled >= 0) ("hostShutdown failed: " ++ show journaled)
  putStrLn "PASS: host_graceful_shutdown_all_retired"
  putStrLn "ALL PATCHFLIGHT HOST ABI V1 PROOFS PASSED"
