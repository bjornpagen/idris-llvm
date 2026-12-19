// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Real PostgreSQL 19.0 wire-level single-exchange pipelined extended-query
//! execution using `postgres-protocol 0.6.13` over Tokio async Unix sockets.
//!
//! On a warm leased connection, every statement in a `PgPipelineRequest`—including
//! previously unseen prepared statement names—is framed as `Parse` (on cache miss)
//! + `Bind` + `Execute`, followed by ONE `Sync`, flushed in ONE `write_all` call
//! with ZERO awaited `Parse`/`Describe` round trips. On cancellation or error
//! mid-exchange, the connection is dropped (never returned to the warm pool).

use bytes::{Buf, BytesMut};
use fallible_iterator::FallibleIterator;
use parking_lot::Mutex;
use postgres_protocol::message::backend::Message as BackendMsg;
use postgres_protocol::message::frontend;
use postgres_protocol::IsNull;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::UnixStream;

#[derive(Debug, Deserialize)]
pub struct PgStmtSpec {
    /// Prepared statement name (empty string for unnamed, or named for cache test).
    pub name: String,
    /// Parameterized SQL text ($1, $2, ... — never string-interpolated).
    pub sql: String,
    /// Text-encoded parameter values (`None` = SQL NULL).
    #[serde(default)]
    pub params: Vec<Option<String>>,
    /// Optional row cap (`0` = unlimited).
    #[serde(default)]
    pub max_rows: i32,
}

#[derive(Debug, Deserialize)]
pub struct PgPipelineRequest {
    /// Action: `"warmup"` (establish warm leased connection outside request budget)
    /// or `"pipeline"` (execute all statements in ONE wire exchange).
    pub action: String,
    /// Unix socket path (e.g., `/tmp/.../.s.PGSQL.57693`).
    pub socket_path: String,
    /// Database role name (e.g., `"idr"`).
    #[serde(default = "default_user")]
    pub user: String,
    /// Database name (e.g., `"postgres"`).
    #[serde(default = "default_db")]
    pub database: String,
    /// Ordered statements to ship in a single pipeline exchange.
    #[serde(default)]
    pub statements: Vec<PgStmtSpec>,
    /// True if the request performs a durable write (timeout/cancel yields `commit_unknown`).
    #[serde(default)]
    pub is_write: bool,
}

fn default_user() -> String {
    "idr".to_owned()
}
fn default_db() -> String {
    "postgres".to_owned()
}

#[derive(Debug, Serialize)]
pub struct PgStmtResult {
    pub name: String,
    pub cache_hit: bool,
    pub command_tag: String,
    pub rows: Vec<Vec<Option<String>>>,
}

#[derive(Debug, Serialize)]
pub struct PgPipelineReply {
    pub request_id: u64,
    pub wire_writes: u64,
    pub wire_syncs: u64,
    pub parse_misses: u64,
    pub parse_hits: u64,
    pub idle_status: char,
    pub results: Vec<PgStmtResult>,
}

struct WarmConn {
    stream: UnixStream,
    read_buf: BytesMut,
    prepared: HashSet<String>,
}

/// Bounded warm connection pool keyed by `(socket_path, user, database)`.
pub struct PgWarmPool {
    idle: Mutex<HashMap<(String, String, String), Vec<WarmConn>>>,
    max_per_key: usize,
}

impl PgWarmPool {
    pub fn new(max_per_key: usize) -> Self {
        Self {
            idle: Mutex::new(HashMap::new()),
            max_per_key,
        }
    }

    async fn lease(
        &self,
        socket_path: &str,
        user: &str,
        database: &str,
    ) -> Result<(WarmConn, bool), String> {
        let key = (
            socket_path.to_owned(),
            user.to_owned(),
            database.to_owned(),
        );
        if let Some(conn) = self.idle.lock().get_mut(&key).and_then(Vec::pop) {
            return Ok((conn, true));
        }
        let conn = connect_and_startup(socket_path, user, database).await?;
        Ok((conn, false))
    }

    fn release(&self, socket_path: &str, user: &str, database: &str, conn: WarmConn) {
        let key = (
            socket_path.to_owned(),
            user.to_owned(),
            database.to_owned(),
        );
        let mut guard = self.idle.lock();
        let slot = guard.entry(key).or_default();
        if slot.len() < self.max_per_key {
            slot.push(conn);
        }
    }

    pub async fn warmup(&self, req: &PgPipelineRequest) -> Result<bool, String> {
        let (conn, was_warm) = self
            .lease(&req.socket_path, &req.user, &req.database)
            .await?;
        self.release(&req.socket_path, &req.user, &req.database, conn);
        Ok(was_warm)
    }

    /// Execute all statements in `req.statements` in ONE PostgreSQL extended-query
    /// pipeline exchange (`write_all` + `flush`, one `Sync`). Never returns a
    /// dirty or cancelled connection to the pool.
    pub async fn execute_pipeline(
        &self,
        request_id: u64,
        req: &PgPipelineRequest,
    ) -> Result<PgPipelineReply, PgError> {
        let (mut conn, _was_warm) = self
            .lease(&req.socket_path, &req.user, &req.database)
            .await
            .map_err(PgError::Transport)?;

        let mut out = BytesMut::with_capacity(4096);
        let mut parse_misses: u64 = 0;
        let mut parse_hits: u64 = 0;
        let mut in_batch_prepared: HashSet<String> = HashSet::new();
        let mut pending_parses: VecDeque<String> = VecDeque::new();
        let mut plan_meta: Vec<(String, bool)> = Vec::with_capacity(req.statements.len());

        for stmt in &req.statements {
            let cache_hit = !stmt.name.is_empty()
                && (conn.prepared.contains(&stmt.name) || in_batch_prepared.contains(&stmt.name));
            if !cache_hit {
                parse_misses += 1;
                frontend::parse(&stmt.name, &stmt.sql, std::iter::empty::<u32>(), &mut out)
                    .map_err(|e| PgError::Transport(format!("pg parse encode: {e}")))?;
                if !stmt.name.is_empty() {
                    in_batch_prepared.insert(stmt.name.clone());
                }
                pending_parses.push_back(stmt.name.clone());
            } else {
                parse_hits += 1;
            }
            // Text format (0) for parameters and results so every scalar/text
            // value round-trips cleanly with zero SQL string interpolation.
            frontend::bind(
                "",
                &stmt.name,
                std::iter::repeat_n(0i16, stmt.params.len()),
                stmt.params.iter(),
                |p, buf| match p {
                    None => Ok::<IsNull, Box<dyn std::error::Error + Sync + Send>>(IsNull::Yes),
                    Some(s) => {
                        buf.extend_from_slice(s.as_bytes());
                        Ok(IsNull::No)
                    }
                },
                [0i16],
                &mut out,
            )
            .map_err(|e| match e {
                frontend::BindError::Conversion(err) => {
                    PgError::Transport(format!("pg bind convert: {err}"))
                }
                frontend::BindError::Serialization(err) => {
                    PgError::Transport(format!("pg bind serialize: {err}"))
                }
            })?;
            frontend::execute("", stmt.max_rows, &mut out)
                .map_err(|e| PgError::Transport(format!("pg execute encode: {e}")))?;
            plan_meta.push((stmt.name.clone(), cache_hit));
        }
        // Exactly ONE Sync closes the entire pipeline exchange.
        frontend::sync(&mut out);

        // Exactly ONE wire write + flush for the entire exchange!
        conn.stream
            .write_all(&out)
            .await
            .map_err(|e| PgError::Transport(format!("pg write_all: {e}")))?;
        conn.stream
            .flush()
            .await
            .map_err(|e| PgError::Transport(format!("pg flush: {e}")))?;

        let mut results: Vec<PgStmtResult> = Vec::with_capacity(plan_meta.len());
        let mut current_idx: usize = 0;
        let mut current_rows: Vec<Vec<Option<String>>> = Vec::new();
        let mut server_err: Option<String> = None;
        let idle_status: char;

        loop {
            let msg = read_backend_msg(&mut conn.stream, &mut conn.read_buf)
                .await
                .map_err(|e| {
                    if req.is_write {
                        PgError::CommitUnknown(format!("pg read lost during write: {e}"))
                    } else {
                        PgError::Transport(e)
                    }
                })?;

            match msg {
                BackendMsg::ParseComplete => {
                    if let Some(name) = pending_parses.pop_front() {
                        if !name.is_empty() {
                            conn.prepared.insert(name);
                        }
                    }
                }
                BackendMsg::BindComplete
                | BackendMsg::NoData
                | BackendMsg::ParameterDescription(_)
                | BackendMsg::RowDescription(_)
                | BackendMsg::NoticeResponse(_)
                | BackendMsg::ParameterStatus(_) => {}
                BackendMsg::DataRow(body) => {
                    let mut row = Vec::new();
                    let mut ranges = body.ranges();
                    while let Some(range) = ranges
                        .next()
                        .map_err(|e| PgError::Transport(format!("pg row decode: {e}")))?
                    {
                        match range {
                            None => row.push(None),
                            Some(r) => {
                                let bytes = &body.buffer()[r];
                                row.push(Some(String::from_utf8_lossy(bytes).into_owned()));
                            }
                        }
                    }
                    current_rows.push(row);
                }
                BackendMsg::CommandComplete(body) => {
                    let tag = body
                        .tag()
                        .map_err(|e| PgError::Transport(format!("pg command tag: {e}")))?
                        .to_owned();
                    let (name, cache_hit) = plan_meta
                        .get(current_idx)
                        .cloned()
                        .unwrap_or_else(|| (String::new(), false));
                    results.push(PgStmtResult {
                        name,
                        cache_hit,
                        command_tag: tag,
                        rows: std::mem::take(&mut current_rows),
                    });
                    current_idx += 1;
                }
                BackendMsg::EmptyQueryResponse => {
                    let (name, cache_hit) = plan_meta
                        .get(current_idx)
                        .cloned()
                        .unwrap_or_else(|| (String::new(), false));
                    results.push(PgStmtResult {
                        name,
                        cache_hit,
                        command_tag: "EMPTY".to_owned(),
                        rows: std::mem::take(&mut current_rows),
                    });
                    current_idx += 1;
                }
                BackendMsg::PortalSuspended => {
                    let (name, cache_hit) = plan_meta
                        .get(current_idx)
                        .cloned()
                        .unwrap_or_else(|| (String::new(), false));
                    results.push(PgStmtResult {
                        name,
                        cache_hit,
                        command_tag: "PORTAL_SUSPENDED".to_owned(),
                        rows: std::mem::take(&mut current_rows),
                    });
                    current_idx += 1;
                }
                BackendMsg::ErrorResponse(body) => {
                    let mut fields = body.fields();
                    let mut msg_txt = String::new();
                    while let Ok(Some(f)) = fields.next() {
                        if f.type_() == b'M' {
                            msg_txt = String::from_utf8_lossy(f.value_bytes()).into_owned();
                        }
                    }
                    server_err = Some(if msg_txt.is_empty() {
                        "PostgreSQL ErrorResponse".to_owned()
                    } else {
                        msg_txt
                    });
                }
                BackendMsg::ReadyForQuery(body) => {
                    idle_status = body.status() as char;
                    break;
                }
                _ => {}
            }
        }

        // Only return a cleanly idle ('I') connection to the warm pool.
        if idle_status == 'I' {
            self.release(&req.socket_path, &req.user, &req.database, conn);
        }

        if let Some(err) = server_err {
            return Err(PgError::Server(err));
        }

        Ok(PgPipelineReply {
            request_id,
            wire_writes: 1,
            wire_syncs: 1,
            parse_misses,
            parse_hits,
            idle_status,
            results,
        })
    }
}

pub enum PgError {
    Transport(String),
    Server(String),
    CommitUnknown(String),
}

async fn connect_and_startup(
    socket_path: &str,
    user: &str,
    database: &str,
) -> Result<WarmConn, String> {
    let mut stream = UnixStream::connect(socket_path)
        .await
        .map_err(|e| format!("pg connect {socket_path}: {e}"))?;
    let mut out = BytesMut::with_capacity(256);
    frontend::startup_message([("user", user), ("database", database)], &mut out)
        .map_err(|e| format!("pg startup encode: {e}"))?;
    stream
        .write_all(&out)
        .await
        .map_err(|e| format!("pg startup write: {e}"))?;
    stream
        .flush()
        .await
        .map_err(|e| format!("pg startup flush: {e}"))?;

    let mut read_buf = BytesMut::with_capacity(4096);
    loop {
        match read_backend_msg(&mut stream, &mut read_buf).await? {
            BackendMsg::AuthenticationOk
            | BackendMsg::ParameterStatus(_)
            | BackendMsg::BackendKeyData(_)
            | BackendMsg::NoticeResponse(_) => {}
            BackendMsg::ReadyForQuery(body) => {
                if body.status() != b'I' {
                    return Err(format!("pg startup non-idle status: {}", body.status() as char));
                }
                break;
            }
            BackendMsg::ErrorResponse(body) => {
                let mut msg_txt = String::from("pg startup error");
                let mut fields = body.fields();
                while let Ok(Some(f)) = fields.next() {
                    if f.type_() == b'M' {
                        msg_txt = String::from_utf8_lossy(f.value_bytes()).into_owned();
                    }
                }
                return Err(msg_txt);
            }
            other => {
                return Err(format!(
                    "pg startup unsupported auth/msg: {:?}",
                    std::mem::discriminant(&other)
                ));
            }
        }
    }

    Ok(WarmConn {
        stream,
        read_buf,
        prepared: HashSet::new(),
    })
}

async fn read_backend_msg(stream: &mut UnixStream, buf: &mut BytesMut) -> Result<BackendMsg, String> {
    loop {
        match BackendMsg::parse(buf) {
            Ok(Some(msg)) => return Ok(msg),
            Ok(None) => {
                let n = stream
                    .read_buf(buf)
                    .await
                    .map_err(|e| format!("pg socket read: {e}"))?;
                if n == 0 {
                    buf.clear();
                    return Err("pg unexpected EOF".to_owned());
                }
            }
            Err(e) => {
                buf.advance(buf.len());
                return Err(format!("pg protocol decode: {e}"));
            }
        }
    }
}

pub type SharedPgPool = Arc<PgWarmPool>;
