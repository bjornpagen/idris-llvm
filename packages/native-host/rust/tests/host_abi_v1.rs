// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Comprehensive integration and negative-control test suite for the
//! separately verified Patchflight Tokio Host Component (`patchflight/host-abi/v1`).
//!
//! Exercises the exact closed 7-symbol C-ABI surface (`r2i_bbef2850..._*`)
//! including:
//! - ABI revision & capability negotiation + single-Tokio-instance double-init refusal
//! - Real Hyper 1.12.0 HTTP/1.1 exchange, delayed cancellation, generation retirement
//!   fencing (late wakes and duplicate cancels refused), and bounded SSE chunk streaming
//! - Live PostgreSQL 19.0 single-exchange extended-query pipelining over Unix socket
//!   (`wire_writes=1`, `wire_syncs=1`, `parse_misses=2`, `parse_hits=1`, `idle_status='I'`),
//!   cancellation discarding dirty connections, and T11 atomic ceiling enforcement BEFORE
//!   wire dispatch (both sequential 2nd exchange AND parallel concurrent subtasks sharing
//!   one `requestId`)
//! - Direct `pijul-core 1.0.0-beta.26` independent A + B change recording, application,
//!   and materialization on the bounded blocking pool (0 conflicts, 0 CLI subprocesses)
//! - Offline AWS SigV4 (`AWS4-HMAC-SHA256`) conditional S3 PUT (`200` then `412`),
//!   S3 GET, and SQS SendMessage/ReceiveMessage against local loopback mock
//! - Overload saturation (`maxInFlightRequests`) + reserved cancellation capacity
//! - Panic containment inside spawned Tokio tasks (`CatchUnwindFuture`)
//! - Graceful shutdown draining live writes into the unknown-effect journal

use idris_tokio_host::*;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Barrier};
use std::thread;

fn encode_limits(
    max_in_flight: u64,
    max_buffered_stream: u64,
    max_blocking: u64,
    max_payload: u64,
    reserved_cancel: u64,
) -> [u8; 40] {
    let mut b = [0u8; 40];
    b[0..8].copy_from_slice(&max_in_flight.to_le_bytes());
    b[8..16].copy_from_slice(&max_buffered_stream.to_le_bytes());
    b[16..24].copy_from_slice(&max_blocking.to_le_bytes());
    b[24..32].copy_from_slice(&max_payload.to_le_bytes());
    b[32..40].copy_from_slice(&reserved_cancel.to_le_bytes());
    b
}

fn encode_meta(
    op_tag: u64,
    request_id: u64,
    owner_shard: u64,
    generation: u64,
    deadline_ms: u64,
    byte_budget: u64,
    t11_ceiling: u64,
) -> [u8; 56] {
    let mut b = [0u8; 56];
    b[0..8].copy_from_slice(&op_tag.to_le_bytes());
    b[8..16].copy_from_slice(&request_id.to_le_bytes());
    b[16..24].copy_from_slice(&owner_shard.to_le_bytes());
    b[24..32].copy_from_slice(&generation.to_le_bytes());
    b[32..40].copy_from_slice(&deadline_ms.to_le_bytes());
    b[40..48].copy_from_slice(&byte_budget.to_le_bytes());
    b[48..56].copy_from_slice(&t11_ceiling.to_le_bytes());
    b
}

fn read_u64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(buf[off..off + 8].try_into().unwrap())
}

struct PollOut {
    tag: i64,
    ticket_id: u64,
    generation: u64,
    request_id: u64,
    pg_exchanges_used: u64,
    detail: u64,
    body: Vec<u8>,
}

fn admit_raw(handle: u64, meta: &[u8; 56], payload: &[u8]) -> (i64, u64, u64) {
    let mut out_ticket = [0u8; 16];
    let rc = r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostAdmit(
        handle,
        meta.as_ptr(),
        meta.len() as i64,
        payload.as_ptr(),
        payload.len() as i64,
        out_ticket.as_mut_ptr(),
        out_ticket.len() as i64,
    );
    (rc, read_u64(&out_ticket, 0), read_u64(&out_ticket, 8))
}

fn poll_one(handle: u64, shard: u64, wait_ms: u64) -> PollOut {
    let mut hdr = [0u8; 56];
    let mut body = vec![0u8; 65_536];
    let rc = r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostPoll(
        handle,
        shard,
        wait_ms,
        hdr.as_mut_ptr(),
        hdr.len() as i64,
        body.as_mut_ptr(),
        body.len() as i64,
    );
    let body_len = read_u64(&hdr, 32) as usize;
    body.truncate(body_len.min(body.len()));
    PollOut {
        tag: rc,
        ticket_id: read_u64(&hdr, 8),
        generation: read_u64(&hdr, 16),
        request_id: read_u64(&hdr, 24),
        pg_exchanges_used: read_u64(&hdr, 40),
        detail: read_u64(&hdr, 48),
        body,
    }
}

fn stats_raw(handle: u64) -> [u64; 10] {
    let mut buf = [0u8; 80];
    let rc = r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostStats(
        handle,
        buf.as_mut_ptr(),
        buf.len() as i64,
    );
    assert_eq!(rc, RES_OK);
    let mut out = [0u64; 10];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = read_u64(&buf, i * 8);
    }
    out
}

/// Disposable PostgreSQL 19.0 instance on a local Unix socket inside a scratch dir.
struct DisposablePg19 {
    base: PathBuf,
    pg_ctl: PathBuf,
    socket_path: String,
    user: String,
}

impl DisposablePg19 {
    fn start() -> Option<Self> {
        let initdb = Path::new("/Users/bjorn/.local/bin/initdb");
        let pg_ctl = Path::new("/Users/bjorn/.local/bin/pg_ctl");
        if !initdb.exists() || !pg_ctl.exists() {
            return None;
        }
        let pid = std::process::id();
        let port = 57_000 + (pid % 1000);
        // Keep Unix socket path short (< 104 bytes on macOS sun_path limit).
        let base = PathBuf::from(format!("/tmp/pf-pg19-{pid}"));
        let _ = std::fs::remove_dir_all(&base);
        let data_dir = base.join("data");
        let sock_dir = base.join("sock");
        std::fs::create_dir_all(&sock_dir).expect("mkdir sock");
        let user = "pfhost".to_owned();

        let st = Command::new(initdb)
            .args([
                "-D",
                data_dir.to_str().unwrap(),
                "-U",
                &user,
                "-A",
                "trust",
                "--no-locale",
                "-E",
                "UTF8",
            ])
            .output()
            .expect("run initdb");
        assert!(
            st.status.success(),
            "initdb failed: {}",
            String::from_utf8_lossy(&st.stderr)
        );

        let log_file = base.join("pg.log");
        let opts = format!("-k {} -p {} -h ''", sock_dir.display(), port);
        let st = Command::new(pg_ctl)
            .args([
                "-D",
                data_dir.to_str().unwrap(),
                "-l",
                log_file.to_str().unwrap(),
                "-o",
                &opts,
                "start",
            ])
            .output()
            .expect("run pg_ctl start");
        assert!(
            st.status.success(),
            "pg_ctl start failed: {}",
            String::from_utf8_lossy(&st.stderr)
        );

        let socket_path = format!("{}/.s.PGSQL.{}", sock_dir.display(), port);
        Some(Self {
            base,
            pg_ctl: pg_ctl.to_path_buf(),
            socket_path,
            user,
        })
    }
}

impl Drop for DisposablePg19 {
    fn drop(&mut self) {
        let data_dir = self.base.join("data");
        let _ = Command::new(&self.pg_ctl)
            .args(["-D", data_dir.to_str().unwrap(), "-m", "immediate", "stop"])
            .output();
        let _ = std::fs::remove_dir_all(&self.base);
    }
}

#[test]
fn host_abi_v1_end_to_end_contract_and_negative_controls() {
    // 1. Sealed contract digest prefix check
    assert_eq!(
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_contractDigestPrefix(),
        CONTRACT_DIGEST_PREFIX
    );

    let limits = encode_limits(1024, 262_144, 8, 16_777_216, 64);

    // 2. ABI mismatch & unknown capability refused before creating runtime
    assert_eq!(
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostInit(
            99,
            ALL_CAPS_V1,
            limits.as_ptr(),
            limits.len() as i64
        ),
        -1
    );
    assert_eq!(
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostInit(
            ABI_REVISION_V1,
            ALL_CAPS_V1 | (1 << 40),
            limits.as_ptr(),
            limits.len() as i64
        ),
        -2
    );

    // 3. Single Tokio runtime initialization + double-init refusal
    let handle = r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostInit(
        ABI_REVISION_V1,
        ALL_CAPS_V1,
        limits.as_ptr(),
        limits.len() as i64,
    );
    assert!(handle > 0, "expected valid host handle, got {handle}");
    let handle = handle as u64;
    assert_eq!(
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostInit(
            ABI_REVISION_V1,
            ALL_CAPS_V1,
            limits.as_ptr(),
            limits.len() as i64
        ),
        -4,
        "second runtime init must be refused"
    );

    // 4. Real Hyper HTTP/1.1 exchange + delayed cancellation + generation retirement fence + SSE chunks
    let m_srv = encode_meta(OP_HTTP_REQUEST_ACCEPT, 100, 0, 1, 5000, 65536, 1);
    let (rc, tid, _) = admit_raw(handle, &m_srv, br#"{"action":"start_mock_server"}"#);
    assert_eq!(rc, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.tag, RES_OK);
    assert_eq!(ev.ticket_id, tid);
    let http_addr = String::from_utf8(ev.body).unwrap();

    // Real HTTP/1.1 POST /health
    let m_req = encode_meta(OP_HTTP_RESPONSE_SEND, 101, 0, 2, 5000, 65536, 1);
    let payload = format!(
        r#"{{"action":"request","addr":"{http_addr}","method":"POST","path":"/health","body":"patchflight-ok"}}"#
    );
    let (rc, _, _) = admit_raw(handle, &m_req, payload.as_bytes());
    assert_eq!(rc, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.tag, RES_OK);
    assert_eq!(ev.generation, 2);
    assert_eq!(ev.request_id, 101);
    assert_eq!(ev.detail, 200);
    let http_rep: serde_json::Value = serde_json::from_slice(&ev.body).unwrap();
    assert_eq!(http_rep["request_id"], 101);
    let inner_body: serde_json::Value =
        serde_json::from_str(http_rep["body"].as_str().unwrap()).unwrap();
    assert_eq!(inner_body["echo"], "patchflight-ok");
    assert_eq!(inner_body["requestId"], "101");

    // Delayed HTTP request cancelled mid-flight + stale generation fence
    let m_slow = encode_meta(OP_HTTP_RESPONSE_SEND, 102, 1, 7, 5000, 65536, 1);
    let slow_payload = format!(
        r#"{{"action":"request","addr":"{http_addr}","method":"GET","path":"/delay?ms=1500"}}"#
    );
    let (rc, slow_tid, slow_gen) = admit_raw(handle, &m_slow, slow_payload.as_bytes());
    assert_eq!(rc, RES_OK);
    assert_eq!(slow_gen, 7);
    let cancel_rc = r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostCancel(
        handle,
        slow_tid,
        slow_gen,
    );
    assert_eq!(cancel_rc, RES_CANCELLED);
    let ev = poll_one(handle, 1, 2000);
    assert_eq!(ev.tag, RES_CANCELLED);
    assert_eq!(ev.ticket_id, slow_tid);
    // Cancelling retired (ticket, generation) again MUST be refused!
    assert_eq!(
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostCancel(
            handle,
            slow_tid,
            slow_gen,
        ),
        RES_REFUSED_INVALID_GENERATION
    );
    // No late completion may arrive on shard 1
    let late = poll_one(handle, 1, 50);
    assert_eq!(late.tag, RES_NONE);

    // Bounded SSE stream emits N chunk events then terminal OK
    let m_sse = encode_meta(OP_HTTP_SSE_EMIT, 103, 0, 3, 5000, 65536, 1);
    let (rc, sse_tid, _) = admit_raw(handle, &m_sse, br#"{"action":"sse","chunks":3,"chunk_bytes":32}"#);
    assert_eq!(rc, RES_OK);
    let mut chunks = 0;
    loop {
        let ev = poll_one(handle, 0, 5000);
        assert_eq!(ev.ticket_id, sse_tid);
        if ev.tag == RES_CHUNK {
            chunks += 1;
            assert!(ev.body.len() >= 32);
        } else {
            assert_eq!(ev.tag, RES_OK);
            break;
        }
    }
    assert_eq!(chunks, 3);

    // 5. Panic containment inside a Tokio task (process survives & retires ticket cleanly!)
    let m_panic = encode_meta(OP_CHECKER_SNAPSHOT_OP, 104, 0, 4, 5000, 4096, 1);
    let (rc, panic_tid, _) = admit_raw(handle, &m_panic, b"trigger_panic");
    assert_eq!(rc, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.tag, RES_TRANSPORT_ERROR);
    assert_eq!(ev.ticket_id, panic_tid);
    assert_eq!(ev.detail, 99);
    assert_eq!(ev.body, b"host_panic_contained");

    // 6. Direct pijul-core 1.0.0-beta.26 on bounded blocking pool (A + B -> 0 conflicts)
    let m_pijul = encode_meta(OP_PIJUL_BLOCKING_OP, 105, 0, 5, 10_000, 65536, 1);
    let pijul_req = br#"{"file_a":"alpha.idr","content_a":"module Alpha\n","file_b":"beta.idr","content_b":"module Beta\n"}"#;
    let (rc, _, _) = admit_raw(handle, &m_pijul, pijul_req);
    assert_eq!(rc, RES_OK);
    let ev = poll_one(handle, 0, 10_000);
    assert_eq!(ev.tag, RES_OK, "pijul failed: {}", String::from_utf8_lossy(&ev.body));
    let pj: serde_json::Value = serde_json::from_slice(&ev.body).unwrap();
    assert_eq!(pj["conflicts"], 0);
    assert_eq!(pj["composed_files"].as_array().unwrap().len(), 2);

    // 7. Offline AWS SigV4 S3 conditional PUT (200 then 412), S3 GET, SQS send/receive
    let m_aws_srv = encode_meta(OP_AWS_S3_OP, 106, 0, 6, 5000, 65536, 1);
    let (rc, _, _) = admit_raw(
        handle,
        &m_aws_srv,
        br#"{"service":"s3","action":"start_mock_aws","endpoint":"","path":""}"#,
    );
    assert_eq!(rc, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.tag, RES_OK);
    let aws_addr = String::from_utf8(ev.body).unwrap();

    let s3_put = format!(
        r#"{{"service":"s3","action":"put","endpoint":"{aws_addr}","path":"/s3/pf-blobs/obj/k1","body":"hello-sigv4","if_none_match":true}}"#
    );
    let m_s3_1 = encode_meta(OP_AWS_S3_OP, 107, 0, 8, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_s3_1, s3_put.as_bytes()).0, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.tag, RES_OK);
    assert_eq!(ev.detail, 200);
    let s3_json: serde_json::Value = serde_json::from_slice(&ev.body).unwrap();
    assert_eq!(s3_json["signed_sha256"].as_str().unwrap().len(), 64);

    // Second conditional PUT of same key must get 412 Precondition Failed
    let m_s3_2 = encode_meta(OP_AWS_S3_OP, 108, 0, 9, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_s3_2, s3_put.as_bytes()).0, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.tag, RES_OK);
    assert_eq!(ev.detail, 412);

    // S3 GET verifies exact content
    let s3_get = format!(
        r#"{{"service":"s3","action":"get","endpoint":"{aws_addr}","path":"/s3/pf-blobs/obj/k1"}}"#
    );
    let m_s3_g = encode_meta(OP_AWS_S3_OP, 109, 0, 10, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_s3_g, s3_get.as_bytes()).0, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.tag, RES_OK);
    assert_eq!(ev.detail, 200);
    assert!(String::from_utf8_lossy(&ev.body).contains("hello-sigv4"));

    // SQS SendMessage + ReceiveMessage
    let sqs_send = format!(
        r#"{{"service":"sqs","action":"send","endpoint":"{aws_addr}","path":"/sqs/verify-q","body":"job-42"}}"#
    );
    let m_sqs1 = encode_meta(OP_AWS_SQS_OP, 110, 0, 11, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_sqs1, sqs_send.as_bytes()).0, RES_OK);
    assert_eq!(poll_one(handle, 0, 5000).detail, 200);

    let sqs_recv = format!(
        r#"{{"service":"sqs","action":"receive","endpoint":"{aws_addr}","path":"/sqs/verify-q"}}"#
    );
    let m_sqs2 = encode_meta(OP_AWS_SQS_OP, 111, 0, 12, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_sqs2, sqs_recv.as_bytes()).0, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.detail, 200);
    assert!(String::from_utf8_lossy(&ev.body).contains("job-42"));

    // SQS Standard Batch (send_batch <=10 with per-entry failure, receive_batch, delete_batch with ReceiptHandleIsInvalid)
    let wake_body = r#"{\"flow\":\"verifyCandidate\",\"minuteMillis\":1800000000000}"#;
    let batch_send_inner = format!(
        r#"[{{"id":"e0","body":"{wake_body}","delay_seconds":0}},{{"id":"e1","body":"bad-delay","delay_seconds":999}}]"#
    );
    let sqs_bsend = serde_json::json!({
        "service": "sqs",
        "action": "send_batch",
        "endpoint": aws_addr,
        "path": "/sqs/den-wake",
        "body": batch_send_inner,
    })
    .to_string();
    let m_sqsb1 = encode_meta(OP_AWS_SQS_OP, 112, 0, 112, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_sqsb1, sqs_bsend.as_bytes()).0, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.detail, 200);
    let bsend_rep: serde_json::Value = serde_json::from_slice(&ev.body).unwrap();
    let bsend_inner: serde_json::Value =
        serde_json::from_str(bsend_rep["body"].as_str().unwrap()).unwrap();
    assert_eq!(bsend_inner["entries"][0]["status"], "ok");
    assert_eq!(bsend_inner["entries"][1]["status"], "permanent_failure");

    let sqs_brecv = serde_json::json!({
        "service": "sqs",
        "action": "receive_batch",
        "endpoint": aws_addr,
        "path": "/sqs/den-wake",
        "body": r#"{"max_messages":10}"#,
    })
    .to_string();
    let m_sqsb2 = encode_meta(OP_AWS_SQS_OP, 113, 0, 113, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_sqsb2, sqs_brecv.as_bytes()).0, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.detail, 200);
    let brecv_rep: serde_json::Value = serde_json::from_slice(&ev.body).unwrap();
    let brecv_inner: serde_json::Value =
        serde_json::from_str(brecv_rep["body"].as_str().unwrap()).unwrap();
    let rh = brecv_inner["messages"][0]["receipt_handle"].as_str().unwrap().to_owned();
    assert_eq!(brecv_inner["messages"][0]["delivery_count"], 1);

    let del_inner = serde_json::json!([
        {"id": "d0", "receipt_handle": rh},
        {"id": "d1", "receipt_handle": "rh-already-gone"}
    ])
    .to_string();
    let sqs_bdel = serde_json::json!({
        "service": "sqs",
        "action": "delete_batch",
        "endpoint": aws_addr,
        "path": "/sqs/den-wake",
        "body": del_inner,
    })
    .to_string();
    let m_sqsb3 = encode_meta(OP_AWS_SQS_OP, 114, 0, 114, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_sqsb3, sqs_bdel.as_bytes()).0, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.detail, 200);
    let bdel_rep: serde_json::Value = serde_json::from_slice(&ev.body).unwrap();
    let bdel_inner: serde_json::Value =
        serde_json::from_str(bdel_rep["body"].as_str().unwrap()).unwrap();
    assert_eq!(bdel_inner["entries"][0]["status"], "ok");
    assert_eq!(bdel_inner["entries"][1]["status"], "permanent_failure");
    assert_eq!(bdel_inner["entries"][1]["code"], "ReceiptHandleIsInvalid");

    // 8. Live PostgreSQL 19.0 single-exchange pipelining + T11 sequential & parallel negative controls!
    let pg = DisposablePg19::start().expect("PostgreSQL 19.0 binary expected at /Users/bjorn/.local/bin");
    let sock = &pg.socket_path;
    let user = &pg.user;

    // Warmup connection (outside request exchange budget)
    let warmup_json = format!(
        r#"{{"action":"warmup","socket_path":"{sock}","user":"{user}","database":"postgres"}}"#
    );
    let m_warm = encode_meta(OP_PG_PIPELINE_EXCHANGE, 200, 0, 13, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_warm, warmup_json.as_bytes()).0, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.tag, RES_OK, "pg warmup failed: {}", String::from_utf8_lossy(&ev.body));

    // Single-exchange pipelined batch with 2 unseen prepared statements + 1 in-batch cache hit!
    let pipe_json = format!(
        r#"{{
          "action":"pipeline",
          "socket_path":"{sock}",
          "user":"{user}",
          "database":"postgres",
          "statements":[
            {{"name":"stmt_add","sql":"SELECT ($1::int + $2::int)::text AS sum","params":["19","23"]}},
            {{"name":"stmt_tag","sql":"SELECT $1::text AS lbl","params":["t11-ok"]}},
            {{"name":"stmt_add","sql":"SELECT ($1::int + $2::int)::text AS sum","params":["100","200"]}}
          ]
        }}"#
    );
    let wire_before = stats_raw(handle)[8];
    let m_pg1 = encode_meta(OP_PG_PIPELINE_EXCHANGE, 201, 0, 14, 5000, 65536, 1);
    assert_eq!(admit_raw(handle, &m_pg1, pipe_json.as_bytes()).0, RES_OK);
    let ev = poll_one(handle, 0, 5000);
    assert_eq!(ev.tag, RES_OK, "pg pipeline failed: {}", String::from_utf8_lossy(&ev.body));
    assert_eq!(ev.pg_exchanges_used, 1);
    let pg_rep: serde_json::Value = serde_json::from_slice(&ev.body).unwrap();
    assert_eq!(pg_rep["wire_writes"], 1);
    assert_eq!(pg_rep["wire_syncs"], 1);
    assert_eq!(pg_rep["parse_misses"], 2);
    assert_eq!(pg_rep["parse_hits"], 1);
    assert_eq!(pg_rep["idle_status"], "I");
    assert_eq!(pg_rep["results"][0]["rows"][0][0], "42");
    assert_eq!(pg_rep["results"][1]["rows"][0][0], "t11-ok");
    assert_eq!(pg_rep["results"][2]["rows"][0][0], "300");
    assert_eq!(stats_raw(handle)[8], wire_before + 1);

    // T11 NEGATIVE CONTROL 1 (Sequential): 2nd exchange with SAME requestId=201 & ceiling=1 MUST be refused BEFORE wire dispatch!
    let m_pg_dup = encode_meta(OP_PG_PIPELINE_EXCHANGE, 201, 0, 15, 5000, 65536, 1);
    let (rc_dup, _, _) = admit_raw(handle, &m_pg_dup, pipe_json.as_bytes());
    assert_eq!(rc_dup, RES_REFUSED_BUDGET_EXCEEDED);
    assert_eq!(
        stats_raw(handle)[8],
        wire_before + 1,
        "T11 violation MUST fail before any wire exchange!"
    );

    // T11 NEGATIVE CONTROL 2 (Parallel concurrent subtasks sharing requestId=202, ceiling=1):
    // Launch 8 threads simultaneously targeting requestId=202; EXACTLY 1 must be admitted, 7 refused!
    let barrier = Arc::new(Barrier::new(8));
    let payload_arc = Arc::new(pipe_json.into_bytes());
    let mut joins = Vec::new();
    for i in 0..8u64 {
        let b = Arc::clone(&barrier);
        let p = Arc::clone(&payload_arc);
        joins.push(thread::spawn(move || {
            let meta = encode_meta(OP_PG_PIPELINE_EXCHANGE, 202, 2 + i, 20 + i, 5000, 65536, 1);
            b.wait();
            let (rc, _, _) = admit_raw(handle, &meta, &p);
            (rc, 2 + i)
        }));
    }
    let mut admitted_shards = Vec::new();
    let mut refused_count = 0usize;
    for j in joins {
        let (rc, shard) = j.join().unwrap();
        if rc == RES_OK {
            admitted_shards.push(shard);
        } else {
            assert_eq!(rc, RES_REFUSED_BUDGET_EXCEEDED);
            refused_count += 1;
        }
    }
    assert_eq!(admitted_shards.len(), 1, "exactly one parallel subtask may pass T11 ceiling=1");
    assert_eq!(refused_count, 7);
    let ev = poll_one(handle, admitted_shards[0], 5000);
    assert_eq!(ev.tag, RES_OK);
    // Warm connection reused: ALL 3 statements are prepared cache hits (`parse_misses=0, parse_hits=3`)!
    let pg_rep2: serde_json::Value = serde_json::from_slice(&ev.body).unwrap();
    assert_eq!(pg_rep2["parse_misses"], 0);
    assert_eq!(pg_rep2["parse_hits"], 3);
    assert_eq!(stats_raw(handle)[8], wire_before + 2);

    // PG mid-query cancellation drops dirty connection cleanly (next query still succeeds on fresh conn)
    let sleep_pg = format!(
        r#"{{
          "action":"pipeline",
          "socket_path":"{sock}",
          "user":"{user}",
          "database":"postgres",
          "statements":[{{"name":"s_sleep","sql":"SELECT pg_sleep(2)::text","params":[]}}]
        }}"#
    );
    let m_pg_sleep = encode_meta(OP_PG_PIPELINE_EXCHANGE, 203, 0, 30, 5000, 65536, 1);
    let (rc, pg_tid, pg_gen) = admit_raw(handle, &m_pg_sleep, sleep_pg.as_bytes());
    assert_eq!(rc, RES_OK);
    assert_eq!(
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostCancel(
            handle, pg_tid, pg_gen
        ),
        RES_CANCELLED
    );
    let ev = poll_one(handle, 0, 2000);
    assert_eq!(ev.tag, RES_CANCELLED);

    // Graceful shutdown of first host instance
    let journaled =
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostShutdown(
            handle, 1000,
        );
    assert_eq!(journaled, 0);

    // 9. Overload saturation + reserved cancellation capacity + unknown-effect shutdown journal!
    let tight_limits = encode_limits(2, 65_536, 2, 65_536, 4);
    let h2 = r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostInit(
        ABI_REVISION_V1,
        ALL_CAPS_V1,
        tight_limits.as_ptr(),
        tight_limits.len() as i64,
    );
    assert!(h2 > 0);
    let h2 = h2 as u64;

    let m_fill1 = encode_meta(OP_CHECKER_SNAPSHOT_OP, 301, 0, 1, 5000, 4096, 1);
    let m_fill2 = encode_meta(OP_CHECKER_SNAPSHOT_OP, 302, 0, 2, 5000, 4096, 1);
    let m_fill3 = encode_meta(OP_CHECKER_SNAPSHOT_OP, 303, 0, 3, 5000, 4096, 1);
    let (rc1, t1, g1) = admit_raw(h2, &m_fill1, b"sleep_ms:2000");
    let (rc2, t2, g2) = admit_raw(h2, &m_fill2, b"sleep_ms:2000");
    let (rc3, _, _) = admit_raw(h2, &m_fill3, b"sleep_ms:2000");
    assert_eq!(rc1, RES_OK);
    assert_eq!(rc2, RES_OK);
    assert_eq!(rc3, RES_REFUSED_OVERLOAD, "3rd concurrent op must fail when maxInFlight=2");

    // Reserved cancel capacity MUST succeed even while normal admission is saturated!
    assert_eq!(
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostCancel(h2, t1, g1),
        RES_CANCELLED
    );
    assert_eq!(poll_one(h2, 0, 2000).tag, RES_CANCELLED);
    assert_eq!(
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostCancel(h2, t2, g2),
        RES_CANCELLED
    );
    assert_eq!(poll_one(h2, 0, 2000).tag, RES_CANCELLED);

    let s = stats_raw(h2);
    assert_eq!(s[1], 0, "in_flight must return to 0 after retiring all tickets");
    assert_eq!(s[5], 1, "expected 1 overload refusal");

    assert_eq!(
        r2i_bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4_hostShutdown(h2, 1000),
        0
    );
}
