// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Offline AWS SigV4 (`AWS4-HMAC-SHA256`) S3 and SQS transport over the host's
//! single shared Hyper HTTP/1.1 client, plus a local loopback mock AWS endpoint
//! for zero-cloud-spend verification inside the single native executable.

use crate::http_ops;
use bytes::Bytes;
use hmac::{Hmac, Mac};
use http::{Request, Response, StatusCode};
use http_body_util::{BodyExt, Full};
use hyper::body::Incoming;
use hyper::server::conn::http1 as server_http1;
use hyper::service::service_fn;
use hyper_util::rt::TokioIo;
use parking_lot::Mutex;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, VecDeque};
use std::convert::Infallible;
use std::net::SocketAddr;
use std::sync::Arc;
use tokio::net::TcpListener;
use tokio::sync::oneshot;

type HmacSha256 = Hmac<Sha256>;

struct StoredSqsMsg {
    message_id: String,
    receipt_handle: String,
    delivery_count: u32,
    body: String,
}

#[derive(Default)]
struct MockAwsState {
    s3_objects: HashMap<String, Vec<u8>>,
    sqs_messages: VecDeque<StoredSqsMsg>,
    sqs_inflight: HashMap<String, StoredSqsMsg>,
    next_msg_id: u64,
    next_receipt_id: u64,
}

pub struct LoopbackAwsMock {
    pub addr: SocketAddr,
    shutdown: Option<oneshot::Sender<()>>,
}

impl LoopbackAwsMock {
    pub async fn start() -> Result<Self, String> {
        let listener = TcpListener::bind("127.0.0.1:0")
            .await
            .map_err(|e| format!("mock aws bind failed: {e}"))?;
        let addr = listener
            .local_addr()
            .map_err(|e| format!("mock aws addr failed: {e}"))?;
        let state = Arc::new(Mutex::new(MockAwsState::default()));
        let (tx, mut rx) = oneshot::channel::<()>();

        tokio::spawn(async move {
            loop {
                tokio::select! {
                    _ = &mut rx => break,
                    accept = listener.accept() => {
                        let Ok((stream, _)) = accept else { break };
                        let st = Arc::clone(&state);
                        let io = TokioIo::new(stream);
                        tokio::spawn(async move {
                            let svc = service_fn(move |req| {
                                let st = Arc::clone(&st);
                                async move { handle_mock_aws(st, req).await }
                            });
                            let _ = server_http1::Builder::new().serve_connection(io, svc).await;
                        });
                    }
                }
            }
        });

        Ok(Self {
            addr,
            shutdown: Some(tx),
        })
    }

    pub fn stop(&mut self) {
        if let Some(tx) = self.shutdown.take() {
            let _ = tx.send(());
        }
    }
}

async fn handle_mock_aws(
    state: Arc<Mutex<MockAwsState>>,
    req: Request<Incoming>,
) -> Result<Response<Full<Bytes>>, Infallible> {
    let method = req.method().as_str().to_owned();
    let path = req.uri().path().to_owned();
    let auth = req
        .headers()
        .get("authorization")
        .and_then(|v| v.to_str().ok())
        .unwrap_or("")
        .to_owned();
    let payload_sha_hdr = req
        .headers()
        .get("x-amz-content-sha256")
        .and_then(|v| v.to_str().ok())
        .unwrap_or("")
        .to_owned();
    let if_none_match = req
        .headers()
        .get("if-none-match")
        .and_then(|v| v.to_str().ok())
        .map(str::to_owned);
    let body = match req.into_body().collect().await {
        Ok(c) => c.to_bytes(),
        Err(_) => Bytes::new(),
    };

    // Require genuine SigV4 header shape + exact payload SHA-256 verification.
    let actual_sha = sha256_hex(&body);
    if !auth.starts_with("AWS4-HMAC-SHA256 ") || payload_sha_hdr != actual_sha {
        return Ok(Response::builder()
            .status(StatusCode::FORBIDDEN)
            .body(Full::new(Bytes::from("invalid SigV4 authorization or payload digest")))
            .unwrap());
    }

    if path.starts_with("/s3/") {
        let key = path.trim_start_matches("/s3/").to_owned();
        let mut st = state.lock();
        match method.as_str() {
            "PUT" => {
                if if_none_match.as_deref() == Some("*") && st.s3_objects.contains_key(&key) {
                    return Ok(Response::builder()
                        .status(StatusCode::PRECONDITION_FAILED)
                        .body(Full::new(Bytes::from("PreconditionFailed")))
                        .unwrap());
                }
                st.s3_objects.insert(key, body.to_vec());
                return Ok(Response::builder()
                    .status(StatusCode::OK)
                    .header("etag", format!("\"{actual_sha}\""))
                    .body(Full::new(Bytes::from(format!(
                        "{{\"ok\":true,\"sha256\":\"{actual_sha}\"}}"
                    ))))
                    .unwrap());
            }
            "GET" => match st.s3_objects.get(&key) {
                Some(bytes) => {
                    return Ok(Response::builder()
                        .status(StatusCode::OK)
                        .body(Full::new(Bytes::copy_from_slice(bytes)))
                        .unwrap());
                }
                None => {
                    return Ok(Response::builder()
                        .status(StatusCode::NOT_FOUND)
                        .body(Full::new(Bytes::from("NoSuchKey")))
                        .unwrap());
                }
            },
            _ => {}
        }
    }

    if path.starts_with("/sqs/") {
        let mut st = state.lock();
        if path.ends_with("/send-batch") && method == "POST" {
            let entries: Vec<SqsSendEntry> = match serde_json::from_slice(&body) {
                Ok(v) => v,
                Err(e) => {
                    return Ok(Response::builder()
                        .status(StatusCode::BAD_REQUEST)
                        .body(Full::new(Bytes::from(format!("bad send-batch json: {e}"))))
                        .unwrap());
                }
            };
            if entries.len() > 10 {
                return Ok(Response::builder()
                    .status(StatusCode::BAD_REQUEST)
                    .body(Full::new(Bytes::from("TooManyEntriesInBatchRequest")))
                    .unwrap());
            }
            let mut outcomes = Vec::with_capacity(entries.len());
            for entry in entries {
                if entry.delay_seconds > 900 {
                    outcomes.push(SqsBatchOutcome {
                        id: entry.id,
                        status: "permanent_failure".to_owned(),
                        message_id: None,
                        code: Some("InvalidParameterValue".to_owned()),
                        message: Some("delay_seconds exceeds 900".to_owned()),
                    });
                    continue;
                }
                st.next_msg_id += 1;
                let mid = format!("msg-{}", st.next_msg_id);
                st.sqs_messages.push_back(StoredSqsMsg {
                    message_id: mid.clone(),
                    receipt_handle: String::new(),
                    delivery_count: 0,
                    body: entry.body,
                });
                outcomes.push(SqsBatchOutcome {
                    id: entry.id,
                    status: "ok".to_owned(),
                    message_id: Some(mid),
                    code: None,
                    message: None,
                });
            }
            let resp = serde_json::json!({ "entries": outcomes }).to_string();
            return Ok(Response::builder()
                .status(StatusCode::OK)
                .header("content-type", "application/json")
                .body(Full::new(Bytes::from(resp)))
                .unwrap());
        }
        if path.ends_with("/receive-batch") && method == "POST" {
            #[derive(Deserialize)]
            struct RecvReq {
                #[serde(default = "default_max_msgs")]
                max_messages: usize,
            }
            fn default_max_msgs() -> usize {
                10
            }
            let req: RecvReq = serde_json::from_slice(&body).unwrap_or(RecvReq { max_messages: 10 });
            let cap = req.max_messages.clamp(1, 10);
            let mut out = Vec::new();
            while out.len() < cap {
                let Some(mut msg) = st.sqs_messages.pop_front() else {
                    break;
                };
                st.next_receipt_id += 1;
                msg.delivery_count += 1;
                msg.receipt_handle = format!("rh-{}-{}", msg.message_id, st.next_receipt_id);
                let rec = SqsReceivedMessage {
                    message_id: msg.message_id.clone(),
                    receipt_handle: msg.receipt_handle.clone(),
                    delivery_count: msg.delivery_count,
                    body: msg.body.clone(),
                };
                st.sqs_inflight.insert(msg.receipt_handle.clone(), msg);
                out.push(rec);
            }
            let resp = serde_json::json!({ "messages": out }).to_string();
            return Ok(Response::builder()
                .status(StatusCode::OK)
                .header("content-type", "application/json")
                .body(Full::new(Bytes::from(resp)))
                .unwrap());
        }
        if path.ends_with("/delete-batch") && method == "POST" {
            let entries: Vec<SqsDeleteEntry> = match serde_json::from_slice(&body) {
                Ok(v) => v,
                Err(e) => {
                    return Ok(Response::builder()
                        .status(StatusCode::BAD_REQUEST)
                        .body(Full::new(Bytes::from(format!("bad delete-batch json: {e}"))))
                        .unwrap());
                }
            };
            if entries.len() > 10 {
                return Ok(Response::builder()
                    .status(StatusCode::BAD_REQUEST)
                    .body(Full::new(Bytes::from("TooManyEntriesInBatchRequest")))
                    .unwrap());
            }
            let mut outcomes = Vec::with_capacity(entries.len());
            for entry in entries {
                if st.sqs_inflight.remove(&entry.receipt_handle).is_some() {
                    outcomes.push(SqsBatchOutcome {
                        id: entry.id,
                        status: "ok".to_owned(),
                        message_id: None,
                        code: None,
                        message: None,
                    });
                } else {
                    outcomes.push(SqsBatchOutcome {
                        id: entry.id,
                        status: "permanent_failure".to_owned(),
                        message_id: None,
                        code: Some("ReceiptHandleIsInvalid".to_owned()),
                        message: Some("receipt handle unknown or already deleted".to_owned()),
                    });
                }
            }
            let resp = serde_json::json!({ "entries": outcomes }).to_string();
            return Ok(Response::builder()
                .status(StatusCode::OK)
                .header("content-type", "application/json")
                .body(Full::new(Bytes::from(resp)))
                .unwrap());
        }
        match method.as_str() {
            "POST" => {
                st.next_msg_id += 1;
                let id = format!("msg-{}", st.next_msg_id);
                st.sqs_messages.push_back(StoredSqsMsg {
                    message_id: id.clone(),
                    receipt_handle: String::new(),
                    delivery_count: 0,
                    body: String::from_utf8_lossy(&body).into_owned(),
                });
                return Ok(Response::builder()
                    .status(StatusCode::OK)
                    .header("content-type", "application/json")
                    .body(Full::new(Bytes::from(format!(
                        "{{\"messageId\":\"{id}\"}}"
                    ))))
                    .unwrap());
            }
            "GET" => {
                let popped = st.sqs_messages.pop_front();
                let resp = match popped {
                    Some(msg) => {
                        serde_json::json!({"messageId": msg.message_id, "body": msg.body}).to_string()
                    }
                    None => serde_json::json!({"empty": true}).to_string(),
                };
                return Ok(Response::builder()
                    .status(StatusCode::OK)
                    .header("content-type", "application/json")
                    .body(Full::new(Bytes::from(resp)))
                    .unwrap());
            }
            _ => {}
        }
    }

    Ok(Response::builder()
        .status(StatusCode::NOT_FOUND)
        .body(Full::new(Bytes::from("NotFound")))
        .unwrap())
}

#[derive(Debug, Deserialize, Serialize)]
pub struct SqsSendEntry {
    pub id: String,
    pub body: String,
    #[serde(default)]
    pub delay_seconds: u32,
}

#[derive(Debug, Deserialize, Serialize)]
pub struct SqsReceivedMessage {
    pub message_id: String,
    pub receipt_handle: String,
    pub delivery_count: u32,
    pub body: String,
}

#[derive(Debug, Deserialize, Serialize)]
pub struct SqsDeleteEntry {
    pub id: String,
    pub receipt_handle: String,
}

#[derive(Debug, Serialize)]
pub struct SqsBatchOutcome {
    pub id: String,
    pub status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub code: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
}

#[derive(Debug, Deserialize)]
pub struct AwsOpPayload {
    pub service: String,
    pub action: String,
    pub endpoint: String,
    pub path: String,
    #[serde(default)]
    pub body: String,
    #[serde(default)]
    pub if_none_match: bool,
    #[serde(default = "default_region")]
    pub region: String,
}

fn default_region() -> String {
    "us-east-1".to_owned()
}

#[derive(Debug, Serialize)]
pub struct AwsOpReply {
    pub status: u16,
    pub body: String,
    pub signed_sha256: String,
    pub request_id: u64,
}

fn sha256_hex(data: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(data);
    hex::encode(h.finalize())
}

fn hmac_sha256(key: &[u8], msg: &[u8]) -> Vec<u8> {
    let mut mac = HmacSha256::new_from_slice(key).expect("HMAC accepts any key size");
    mac.update(msg);
    mac.finalize().into_bytes().to_vec()
}

fn sigv4_headers(
    host: &str,
    method: &str,
    path: &str,
    service: &str,
    region: &str,
    payload: &[u8],
    if_none_match: bool,
) -> (Vec<(String, String)>, String) {
    let amz_date = "20261219T170000Z";
    let date_stamp = "20261219";
    let access_key = "AKIAOFFLINETEST00001";
    let secret_key = "offline-test-secret-key-no-cloud-spend";
    let payload_hash = sha256_hex(payload);

    let canonical_headers = format!(
        "host:{host}\nx-amz-content-sha256:{payload_hash}\nx-amz-date:{amz_date}\n"
    );
    let signed_headers = "host;x-amz-content-sha256;x-amz-date";
    let canonical_req = format!(
        "{method}\n{path}\n\n{canonical_headers}\n{signed_headers}\n{payload_hash}"
    );
    let scope = format!("{date_stamp}/{region}/{service}/aws4_request");
    let string_to_sign = format!(
        "AWS4-HMAC-SHA256\n{amz_date}\n{scope}\n{}",
        sha256_hex(canonical_req.as_bytes())
    );

    let k_date = hmac_sha256(format!("AWS4{secret_key}").as_bytes(), date_stamp.as_bytes());
    let k_region = hmac_sha256(&k_date, region.as_bytes());
    let k_service = hmac_sha256(&k_region, service.as_bytes());
    let k_signing = hmac_sha256(&k_service, b"aws4_request");
    let sig = hex::encode(hmac_sha256(&k_signing, string_to_sign.as_bytes()));

    let auth = format!(
        "AWS4-HMAC-SHA256 Credential={access_key}/{scope}, SignedHeaders={signed_headers}, Signature={sig}"
    );

    let mut hdrs = vec![
        ("x-amz-date".to_owned(), amz_date.to_owned()),
        ("x-amz-content-sha256".to_owned(), payload_hash.clone()),
        ("authorization".to_owned(), auth),
    ];
    if if_none_match {
        hdrs.push(("if-none-match".to_owned(), "*".to_owned()));
    }
    (hdrs, payload_hash)
}

pub async fn execute_aws_op(
    req: &AwsOpPayload,
    request_id: u64,
    byte_budget: usize,
) -> Result<AwsOpReply, String> {
    let (method, effective_path) = match (req.service.as_str(), req.action.as_str()) {
        ("s3", "put") => ("PUT", req.path.clone()),
        ("s3", "get") => ("GET", req.path.clone()),
        ("sqs", "send") => ("POST", req.path.clone()),
        ("sqs", "receive") => ("GET", req.path.clone()),
        ("sqs", "send_batch") => ("POST", format!("{}/send-batch", req.path.trim_end_matches('/'))),
        ("sqs", "receive_batch") => ("POST", format!("{}/receive-batch", req.path.trim_end_matches('/'))),
        ("sqs", "delete_batch") => ("POST", format!("{}/delete-batch", req.path.trim_end_matches('/'))),
        _ => return Err(format!("unsupported aws op {}/{}", req.service, req.action)),
    };
    let body_bytes = req.body.as_bytes();
    let (headers, payload_hash) = sigv4_headers(
        &req.endpoint,
        method,
        &effective_path,
        &req.service,
        &req.region,
        body_bytes,
        req.if_none_match,
    );
    let reply = http_ops::send_http1(
        &req.endpoint,
        method,
        &effective_path,
        &headers,
        body_bytes,
        request_id,
        byte_budget,
    )
    .await?;
    Ok(AwsOpReply {
        status: reply.status,
        body: reply.body,
        signed_sha256: payload_hash,
        request_id,
    })
}

pub type SharedAwsMock = Arc<Mutex<Option<LoopbackAwsMock>>>;
