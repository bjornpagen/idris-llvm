-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure T11 single-exchange database plan description and single-use opaque
||| request capability (`docs/database.md`, `contracts/db-budgets.json`).
|||
||| Handlers construct a pure `DbPlan` describing all statements to pipeline in
||| one PostgreSQL extended-query exchange. The single interpreter `runDbPlan`
||| consumes the linear `RequestCap` (carrying `requestId` and warm exchange
||| ceiling `1`) so a handler cannot issue a second warm exchange by type, while
||| the native host independently enforces the atomic per-request ceiling across
||| concurrent subtasks before wire dispatch.
module Patchflight.Host.DbPlan

import Data.List
import Data.String
import Patchflight.Host.Core

%default total

public export
record DbStmt where
  constructor MkDbStmt
  stmtName : String
  sql      : String
  params   : List (Maybe String)
  maxRows  : Int

public export
record DbPlan where
  constructor MkDbPlan
  socketPath : String
  user       : String
  database   : String
  statements : List DbStmt
  isWrite    : Bool

||| Opaque single-use capability granting at most one warm PostgreSQL pipeline
||| exchange for `requestId` on `ownerShard`.
export
data RequestCap : Type where
  MkRequestCap : (requestId, ownerShard, generation, deadlineMs, byteBudget : Bits64) -> RequestCap

export
issueRequestCap : (requestId, ownerShard, generation, deadlineMs, byteBudget : Bits64) -> RequestCap
issueRequestCap = MkRequestCap

export
data DbReceipt : Type where
  MkDbReceipt : (requestId : Bits64) -> (exchangesUsed : Bits64) -> DbReceipt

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

jsonParam : Maybe String -> String
jsonParam Nothing  = "null"
jsonParam (Just v) = jsonStr v

jsonStmt : DbStmt -> String
jsonStmt st =
  "{\"name\":" ++ jsonStr st.stmtName
  ++ ",\"sql\":" ++ jsonStr st.sql
  ++ ",\"params\":[" ++ joinBy "," (map jsonParam st.params) ++ "]"
  ++ ",\"max_rows\":" ++ show st.maxRows ++ "}"

encodePlanJson : String -> DbPlan -> String
encodePlanJson action plan =
  "{\"action\":" ++ jsonStr action
  ++ ",\"socket_path\":" ++ jsonStr plan.socketPath
  ++ ",\"user\":" ++ jsonStr plan.user
  ++ ",\"database\":" ++ jsonStr plan.database
  ++ ",\"is_write\":" ++ (if plan.isWrite then "true" else "false")
  ++ ",\"statements\":[" ++ joinBy "," (map jsonStmt plan.statements) ++ "]}"

export
warmupPgPool : HostHandle -> (ownerShard, generation : Bits64) ->
               (socketPath, user, database : String) -> IO (Either ResultTag Completion)
warmupPgPool h shard gen sock usr db = do
  let body = encodePlanJson "warmup" (MkDbPlan sock usr db [] False)
      meta = MkRequestMeta OpPgPipelineExchange 0 shard gen 5000 65536 0
  Right _ <- hostAdmit h meta body | Left refusal => pure (Left refusal)
  Just comp <- hostPoll h shard 5000 65536 | Nothing => pure (Left ResTransportError)
  pure (Right comp)

||| Execute a pure `DbPlan` in at most ONE PostgreSQL extended-query pipeline
||| exchange, consuming the linear `RequestCap` so ordinary handlers cannot
||| express a second exchange.
export
runDbPlan : HostHandle -> (1 cap : RequestCap) -> DbPlan ->
            IO (Either ResultTag (Completion, DbReceipt))
runDbPlan h (MkRequestCap reqId shard gen deadline budget) plan = do
  let body = encodePlanJson "pipeline" plan
      -- T11 warm exchange ceiling is fixed to 1 at the capability interpreter.
      meta = MkRequestMeta OpPgPipelineExchange reqId shard gen deadline budget 1
  Right _ <- hostAdmit h meta body | Left refusal => pure (Left refusal)
  Just comp <- hostPoll h shard (max 1000 deadline) (cast (min budget 262144))
    | Nothing => pure (Left ResTransportError)
  case comp.tag of
    ResOk => pure (Right (comp, MkDbReceipt reqId comp.pgExchangesUsed))
    other => pure (Left other)
