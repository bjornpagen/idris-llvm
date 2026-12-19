// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Real Hyper 1.12.0 HTTP/1.1 client, local loopback HTTP/SSE mock server,
//! delayed cancellable request, and bounded streaming chunk/credit delivery
//! running on the host's single shared Tokio runtime.

use bytes::Bytes;
use http::{Request, Response, StatusCode};
use http_body_util::{BodyExt, Full};
use hyper::body::Incoming;
use hyper::server::conn::http1 as server_http1;
use hyper::service::service_fn;
use hyper_util::rt::TokioIo;
use serde::{Deserialize, Serialize};
use std::convert::Infallible;
use std::net::SocketAddr;
use std::sync::Arc;
use std::time::Duration;
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::oneshot;

/// Ephemeral loopback HTTP server for self-contained HTTP/SSE and delayed
/// cancellation proofs inside the single native executable.
pub struct LoopbackHttpServer {
    pub addr: SocketAddr,
    shutdown: Option<oneshot::Sender<()>>,
}

impl LoopbackHttpServer {
    pub async fn start() -> Result<Self, String> {
        let listener = TcpListener::bind("127.0.0.1:0")
            .await
            .map_err(|e| format!("http bind failed: {e}"))?;
        let addr = listener
            .local_addr()
            .map_err(|e| format!("http local_addr failed: {e}"))?;
        let (tx, mut rx) = oneshot::channel::<()>();

        tokio::spawn(async move {
            loop {
                tokio::select! {
                    _ = &mut rx => break,
                    accept = listener.accept() => {
                        let Ok((stream, _)) = accept else { break };
                        let io = TokioIo::new(stream);
                        tokio::spawn(async move {
                            let svc = service_fn(handle_test_http);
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

async fn handle_test_http(req: Request<Incoming>) -> Result<Response<Full<Bytes>>, Infallible> {
    let method = req.method().as_str().to_owned();
    let path = req.uri().path().to_owned();
    let query = req.uri().query().unwrap_or("").to_owned();
    let req_id = req
        .headers()
        .get("x-request-id")
        .and_then(|v| v.to_str().ok())
        .unwrap_or("")
        .to_owned();
    let body_bytes = match req.into_body().collect().await {
        Ok(c) => c.to_bytes(),
        Err(_) => Bytes::new(),
    };

    if path == "/delay" {
        let delay_ms: u64 = query
            .strip_prefix("ms=")
            .and_then(|s| s.parse().ok())
            .unwrap_or(250);
        tokio::time::sleep(Duration::from_millis(delay_ms)).await;
    }

    let payload = serde_json::json!({
        "method": method,
        "path": path,
        "requestId": req_id,
        "echo": String::from_utf8_lossy(&body_bytes),
    })
    .to_string();

    let resp = Response::builder()
        .status(StatusCode::OK)
        .header("content-type", "application/json")
        .header("x-request-id", req_id)
        .body(Full::new(Bytes::from(payload)))
        .unwrap();
    Ok(resp)
}

#[derive(Debug, Deserialize)]
pub struct HttpOpPayload {
    pub action: String,
    #[serde(default)]
    pub addr: String,
    #[serde(default)]
    pub method: String,
    #[serde(default)]
    pub path: String,
    #[serde(default)]
    pub body: String,
    #[serde(default)]
    pub headers: Vec<(String, String)>,
    #[serde(default)]
    pub chunks: u32,
    #[serde(default)]
    pub chunk_bytes: usize,
}

#[derive(Debug, Serialize)]
pub struct HttpOpReply {
    pub status: u16,
    pub body: String,
    pub request_id: u64,
    pub headers: Vec<(String, String)>,
}

/// Perform a real Hyper 1.12.0 HTTP/1.1 client exchange on the shared Tokio
/// runtime, propagating `x-request-id` and honoring the response byte budget.
pub async fn send_http1(
    addr: &str,
    method: &str,
    path: &str,
    headers: &[(String, String)],
    body: &[u8],
    request_id: u64,
    byte_budget: usize,
) -> Result<HttpOpReply, String> {
    let stream = TcpStream::connect(addr)
        .await
        .map_err(|e| format!("http connect {addr}: {e}"))?;
    let io = TokioIo::new(stream);
    let (mut sender, conn) = hyper::client::conn::http1::handshake(io)
        .await
        .map_err(|e| format!("http1 handshake: {e}"))?;
    let conn_task = tokio::spawn(async move {
        let _ = conn.await;
    });

    let mut builder = Request::builder()
        .method(method)
        .uri(path)
        .header("host", addr)
        .header("x-request-id", request_id.to_string());
    for (k, v) in headers {
        builder = builder.header(k.as_str(), v.as_str());
    }
    let req = builder
        .body(Full::new(Bytes::copy_from_slice(body)))
        .map_err(|e| format!("http request build: {e}"))?;

    let resp = sender
        .send_request(req)
        .await
        .map_err(|e| format!("http send: {e}"))?;
    let status = resp.status().as_u16();
    let resp_headers: Vec<(String, String)> = resp
        .headers()
        .iter()
        .map(|(k, v)| (k.as_str().to_owned(), v.to_str().unwrap_or("").to_owned()))
        .collect();
    let collected = resp
        .into_body()
        .collect()
        .await
        .map_err(|e| format!("http body read: {e}"))?;
    conn_task.abort();

    let raw = collected.to_bytes();
    if raw.len() > byte_budget {
        return Err(format!(
            "http response {} bytes exceeds byte_budget {}",
            raw.len(),
            byte_budget
        ));
    }

    Ok(HttpOpReply {
        status,
        body: String::from_utf8_lossy(&raw).into_owned(),
        request_id,
        headers: resp_headers,
    })
}

/// Emit bounded SSE chunks respecting `max_buffered_bytes_per_stream`.
pub async fn run_sse_stream<F>(
    chunks: u32,
    chunk_bytes: usize,
    max_buffered_bytes: usize,
    mut emit: F,
) -> Result<u64, String>
where
    F: FnMut(Vec<u8>) -> Result<(), String>,
{
    let capped_chunk = chunk_bytes.min(max_buffered_bytes);
    let mut total: u64 = 0;
    for i in 0..chunks {
        let frame = format!("id: {i}\nevent: diagnostics\ndata: {}\n\n", "x".repeat(capped_chunk));
        if frame.len() > max_buffered_bytes {
            return Err("sse frame exceeds maxBufferedBytesPerStream".into());
        }
        total += frame.len() as u64;
        emit(frame.into_bytes())?;
        tokio::task::yield_now().await;
    }
    Ok(total)
}

pub type SharedLoopbackHttp = Arc<parking_lot::Mutex<Option<LoopbackHttpServer>>>;
