// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

extern crate std;

use super::{Error, decode_header, poll_row};
use core::task::Poll::{Pending, Ready};
use std::string::ToString;

#[test]
fn errors_retain_operation_context_before_the_idris_boundary() {
    for (error, message, code) in [
        (
            Error::Connect(2),
            "connecting to PostgreSQL failed with OS error 2",
            2,
        ),
        (
            Error::Send(5),
            "sending to PostgreSQL failed with OS error 5",
            5,
        ),
        (
            Error::Receive(5),
            "receiving from PostgreSQL failed with OS error 5",
            5,
        ),
        (Error::Timer(5), "row timer failed with OS error 5", 5),
        (
            Error::Protocol,
            "unexpected PostgreSQL message or portal state",
            -1,
        ),
        (
            Error::Disconnected,
            "PostgreSQL connection closed during transfer",
            -2,
        ),
        (Error::Server, "PostgreSQL returned an ErrorResponse", -3),
        (Error::Deadline, "row deadline expired", -4),
    ] {
        let diagnostic: &dyn core::error::Error = &error;
        assert_eq!(diagnostic.to_string(), message);
        assert!(diagnostic.source().is_none());
        assert_eq!(i32::from(error), code);
    }
}

#[test]
fn header_length_includes_its_own_four_bytes_even_for_errors() {
    for tag in u8::MIN..=u8::MAX {
        for length in (-8i32..=256).chain([i32::MIN, i32::MAX]) {
            let [a, b, c, d] = length.to_be_bytes();
            let result = decode_header([tag, a, b, c, d]).map_err(i32::from);
            match result {
                Ok((kind, bytes)) => {
                    assert!(length >= 4);
                    assert_eq!(kind, tag);
                    assert_ne!(kind, b'E');
                    assert_eq!(bytes + 4, length as usize);
                }
                Err(-1) => assert!(length < 4),
                Err(-3) => assert!(length >= 4 && tag == b'E'),
                other => panic!("unexpected header result {other:?}"),
            }
        }
    }
}

#[test]
fn a_finished_read_wins_over_every_timer_outcome() {
    for timer in [Pending, Ready(Ok(())), Ready(Err(5))] {
        for (read, expected) in [
            (Ok(Some(i64::MIN)), Ok(i64::MIN)),
            (Ok(Some(i64::MAX)), Ok(i64::MAX)),
            (Ok(None), Err(-1)),
            (Err(Error::Disconnected), Err(-2)),
            (Err(Error::Server), Err(-3)),
            (Err(Error::Receive(5)), Err(5)),
        ] {
            let result = poll_row(Ready(read), || timer);
            assert_eq!(result.map_err(i32::from), Ready(expected));
        }
    }
}

#[test]
fn a_pending_read_distinguishes_timer_failure_from_expiry() {
    assert!(poll_row(Pending, || Pending).is_pending());
    let elapsed = poll_row(Pending, || Ready(Ok(())));
    assert_eq!(elapsed.map_err(i32::from), Ready(Err(-4)));
    for errno in (1..=4095).chain([i32::MAX]) {
        let failed = poll_row(Pending, || Ready(Err(errno)));
        assert_eq!(failed.map_err(i32::from), Ready(Err(errno)));
        for error in [
            Error::Connect(errno),
            Error::Send(errno),
            Error::Receive(errno),
        ] {
            assert_eq!(i32::from(error), errno);
        }
    }
}
