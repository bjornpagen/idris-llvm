// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! One typed, read-only transaction over a private PostgreSQL Unix socket.
//! The portal receives one unit of demand per Execute. No background reads.
#![no_std]

use core::{
    future::{Future, poll_fn},
    pin::pin,
    sync::atomic::{AtomicU32, Ordering},
    task::Poll,
};
use idris_rt_reactor::{Socket, sleep_ns};

const PROTOCOL: i32 = -1;
const DISCONNECTED: i32 = -2;
const SERVER_ERROR: i32 = -3;
const DEADLINE: i32 = -4;

static LIVE: AtomicU32 = AtomicU32::new(0);

pub fn live() -> u32 {
    LIVE.load(Ordering::Relaxed)
}

struct Credit;

impl Credit {
    fn acquire() -> Self {
        LIVE.fetch_add(1, Ordering::Relaxed);
        Self
    }
}

impl Drop for Credit {
    fn drop(&mut self) {
        LIVE.fetch_sub(1, Ordering::Relaxed);
    }
}

pub struct Session {
    socket: Socket,
    _owner: Credit,
    state: State,
}

#[derive(PartialEq)]
enum State {
    CanExecute,
    Complete,
    Closed,
}

impl Session {
    async fn send(&mut self, mut bytes: &[u8]) -> Result<(), i32> {
        while !bytes.is_empty() {
            let n = self.socket.send(bytes).await?;
            if n == 0 {
                return Err(DISCONNECTED);
            }
            bytes = bytes.get(n..).ok_or(PROTOCOL)?;
        }
        Ok(())
    }

    async fn read(&mut self, mut bytes: &mut [u8]) -> Result<(), i32> {
        while !bytes.is_empty() {
            let n = self.socket.recv(bytes).await?;
            if n == 0 {
                return Err(DISCONNECTED);
            }
            bytes = bytes.get_mut(n..).ok_or(PROTOCOL)?;
        }
        Ok(())
    }

    async fn send_frame(&mut self, tag: u8, payload: &[u8]) -> Result<(), i32> {
        let len = u32::try_from(payload.len() + 4).map_err(|_| PROTOCOL)?;
        if tag != 0 {
            self.send(&[tag]).await?;
        }
        self.send(&len.to_be_bytes()).await?;
        self.send(payload).await
    }

    async fn header(&mut self) -> Result<(u8, usize), i32> {
        let mut header = [0; 5];
        self.read(&mut header).await?;
        let [tag, a, b, c, d] = header;
        let n = i32::from_be_bytes([a, b, c, d]);
        if n < 4 {
            return Err(PROTOCOL);
        }
        if tag == b'E' {
            return Err(SERVER_ERROR);
        }
        Ok((tag, n as usize - 4))
    }

    async fn discard(&mut self, mut n: usize) -> Result<(), i32> {
        let mut part = [0; 64];
        while n != 0 {
            let take = n.min(part.len());
            self.read(part.get_mut(..take).ok_or(PROTOCOL)?).await?;
            n -= take;
        }
        Ok(())
    }

    async fn expect(&mut self, tag: u8, expected: &[u8]) -> Result<(), i32> {
        if self.header().await? != (tag, expected.len()) {
            return Err(PROTOCOL);
        }
        let mut bytes = [0; 32];
        let payload = bytes.get_mut(..expected.len()).ok_or(PROTOCOL)?;
        self.read(payload).await?;
        if payload != expected {
            return Err(PROTOCOL);
        }
        Ok(())
    }

    /// The fixed statement has two binary parameters and one int8 column.
    pub async fn open(path: &str, count: i64, pause_seconds: f64) -> Result<Self, i32> {
        let mut pg = Self {
            socket: Socket::connect_local(path.as_bytes()).await?,
            _owner: Credit::acquire(),
            state: State::CanExecute,
        };
        pg.send_frame(0, b"\0\x03\0\0user\0idr\0database\0postgres\0\0")
            .await?;
        pg.expect(b'R', &[0; 4]).await?;
        loop {
            match pg.header().await? {
                (b'S' | b'K' | b'N', len) => pg.discard(len).await?,
                (b'Z', 1) => break,
                _ => return Err(PROTOCOL),
            }
        }
        let mut status = [0];
        pg.read(&mut status).await?;
        if status != *b"I" {
            return Err(PROTOCOL);
        }
        pg.send_frame(b'Q', b"BEGIN READ ONLY\0").await?;
        pg.expect(b'C', b"BEGIN\0").await?;
        pg.expect(b'Z', b"T").await?;
        pg.send_frame(b'P', b"\0SELECT n FROM generate_series(1::int8,$1::int8) AS g(n), pg_sleep($2::float8)\0\0\0").await?;
        // Unnamed portal and statement, one binary format for both inputs.
        pg.send(b"B\0\0\0\x28\0\0\0\x01\0\x01\0\x02\0\0\0\x08")
            .await?;
        pg.send(&count.to_be_bytes()).await?;
        pg.send(&8u32.to_be_bytes()).await?;
        pg.send(&pause_seconds.to_be_bytes()).await?;
        pg.send(b"\0\x01\0\x01").await?;
        pg.send_frame(b'D', b"P\0").await?;
        pg.send_frame(b'H', b"").await?;
        pg.expect(b'1', b"").await?;
        pg.expect(b'2', b"").await?;
        // Column name, source, int8 OID and width, typmod, binary format.
        pg.expect(
            b'T',
            b"\0\x01n\0\0\0\0\0\0\0\0\0\0\x14\0\x08\xff\xff\xff\xff\0\x01",
        )
        .await?;
        Ok(pg)
    }

    async fn execute(&mut self) -> Result<Option<i64>, i32> {
        if self.state != State::CanExecute {
            return Err(PROTOCOL);
        }
        let _credit = Credit::acquire();
        // Until an entire response is consumed, no subsequent call can
        // reuse this portal after an error, partial transfer or timeout.
        self.state = State::Closed;
        self.send_frame(b'E', b"\0\0\0\0\x01").await?;
        self.send_frame(b'H', b"").await?;
        let mut row = None;
        loop {
            match self.header().await? {
                (b'D', 14) if row.is_none() => {
                    let mut payload = [0; 14];
                    self.read(&mut payload).await?;
                    let [0, 1, 0, 0, 0, 8, value @ ..] = payload else {
                        return Err(PROTOCOL);
                    };
                    row = Some(i64::from_be_bytes(value));
                }
                (b's', 0) if row.is_some() => {
                    self.state = State::CanExecute;
                    return Ok(row);
                }
                (b'C', len) => {
                    self.discard(len).await?;
                    self.state = State::Complete;
                    return Ok(row);
                }
                _ => return Err(PROTOCOL),
            }
        }
    }

    /// If both operations are ready on one turn, the complete row wins.
    pub async fn row(&mut self, timeout_ns: u64) -> Result<i64, i32> {
        let mut next = pin!(self.execute());
        let mut timeout = pin!(sleep_ns(timeout_ns));
        poll_fn(|cx| {
            if let Poll::Ready(result) = next.as_mut().poll(cx) {
                return Poll::Ready(result?.ok_or(PROTOCOL));
            }
            timeout
                .as_mut()
                .poll(cx)
                .map(|result| result.and(Err(DEADLINE)))
        })
        .await
    }

    pub async fn commit(&mut self) -> Result<(), i32> {
        if self.state == State::CanExecute && self.execute().await?.is_some() {
            return Err(PROTOCOL);
        }
        if self.state != State::Complete {
            return Err(PROTOCOL);
        }
        self.state = State::Closed;
        self.send_frame(b'S', b"").await?;
        self.expect(b'Z', b"T").await?;
        self.send_frame(b'Q', b"COMMIT\0").await?;
        self.expect(b'C', b"COMMIT\0").await?;
        self.expect(b'Z', b"I").await?;
        self.send_frame(b'X', b"").await
    }
}
