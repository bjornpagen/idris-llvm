// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Direct `pijul-core 1.0.0-beta.26` repository operations executed strictly on
//! the host's bounded blocking pool (never on Tokio reactor threads, zero CLI
//! subprocesses).

use jiff::Timestamp;
use pijul_core::change::{Change, ChangeHeader};
use pijul_core::changestore::ChangeStore;
use pijul_core::pristine::{self, Base32, Hash, MutTxnT};
use pijul_core::MutTxnTExt;
use pijul_core::record::{Algorithm, Builder};
use pijul_core::small_string::SmallString;
use pijul_core::working_copy::WorkingCopyRead;
use serde::{Deserialize, Serialize};

#[derive(Debug, Deserialize)]
pub struct PijulOpPayload {
    pub file_a: String,
    pub content_a: String,
    pub file_b: String,
    pub content_b: String,
}

#[derive(Debug, Serialize)]
pub struct PijulOpReply {
    pub change_a: String,
    pub change_b: String,
    pub composed_files: Vec<(String, String)>,
    pub conflicts: usize,
}

/// Record two independent changes in an in-memory `pijul-core` pristine, apply
/// both onto a clean verification channel, and materialize both files directly
/// through `pijul_core::output::output_repository_no_pending`.
pub fn run_direct_pijul(req: PijulOpPayload) -> Result<PijulOpReply, String> {
    let repo = pijul_core::working_copy::memory::Memory::new();
    let store = pijul_core::changestore::memory::Memory::new();
    let pristine = pristine::sanakirja::Pristine::new_anon()
        .map_err(|e| format!("pijul pristine init: {e}"))?;

    // Record change A on channel "view-a"
    repo.add_file(&req.file_a, req.content_a.as_bytes().to_vec());
    let hash_a = {
        let txn = pristine
            .arc_txn_begin()
            .map_err(|e| format!("pijul txn a: {e}"))?;
        txn.write()
            .add_file(&req.file_a, 0)
            .map_err(|e| format!("pijul add_file a: {e}"))?;
        let ch = txn
            .write()
            .open_or_create_channel(&SmallString::from_str("view-a"))
            .map_err(|e| format!("pijul channel a: {e}"))?;
        let h = record_one(&repo, &store, &txn, &ch, "change-a", 1_700_000_001)?;
        txn.commit().map_err(|e| format!("pijul commit a: {e}"))?;
        h
    };

    // Record change B on independent channel "view-b"
    let repo_b = pijul_core::working_copy::memory::Memory::new();
    repo_b.add_file(&req.file_b, req.content_b.as_bytes().to_vec());
    let hash_b = {
        let txn = pristine
            .arc_txn_begin()
            .map_err(|e| format!("pijul txn b: {e}"))?;
        txn.write()
            .add_file(&req.file_b, 0)
            .map_err(|e| format!("pijul add_file b: {e}"))?;
        let ch = txn
            .write()
            .open_or_create_channel(&SmallString::from_str("view-b"))
            .map_err(|e| format!("pijul channel b: {e}"))?;
        let h = record_one(&repo_b, &store, &txn, &ch, "change-b", 1_700_000_002)?;
        txn.commit().map_err(|e| format!("pijul commit b: {e}"))?;
        h
    };

    // Compose A + B onto a fresh clean channel "verify" and materialize
    let out_wc = pijul_core::working_copy::memory::Memory::new();
    let conflicts = {
        let txn = pristine
            .arc_txn_begin()
            .map_err(|e| format!("pijul txn compose: {e}"))?;
        let ch = txn
            .write()
            .open_or_create_channel(&SmallString::from_str("verify"))
            .map_err(|e| format!("pijul channel verify: {e}"))?;
        pijul_core::apply::apply_change_rec(&store, &mut *txn.write(), &mut ch.write(), &hash_a, false)
            .map_err(|e| format!("pijul apply a: {e}"))?;
        pijul_core::apply::apply_change_rec(&store, &mut *txn.write(), &mut ch.write(), &hash_b, false)
            .map_err(|e| format!("pijul apply b: {e}"))?;
        let c = pijul_core::output::output_repository_no_pending(
            &out_wc,
            &store,
            &txn,
            &ch,
            "",
            true,
            None,
            1,
            0,
        )
        .map_err(|e| format!("pijul materialize: {e}"))?;
        txn.commit()
            .map_err(|e| format!("pijul commit verify: {e}"))?;
        c.len()
    };

    let mut composed_files = Vec::new();
    for path in [&req.file_a, &req.file_b] {
        let mut buf = Vec::new();
        out_wc
            .read_file(path, &mut buf)
            .map_err(|e| format!("pijul read materialized {path}: {e}"))?;
        composed_files.push((path.clone(), String::from_utf8_lossy(&buf).into_owned()));
    }

    Ok(PijulOpReply {
        change_a: hash_a.to_base32(),
        change_b: hash_b.to_base32(),
        composed_files,
        conflicts,
    })
}

fn record_one(
    repo: &pijul_core::working_copy::memory::Memory,
    store: &pijul_core::changestore::memory::Memory,
    txn: &pristine::ArcTxn<pristine::sanakirja::MutTxn0>,
    channel: &pristine::ChannelRef<pristine::sanakirja::MutTxn0>,
    message: &str,
    ts_secs: i64,
) -> Result<Hash, String> {
    let mut state = Builder::new();
    state
        .record(
            txn.clone(),
            Algorithm::default(),
            false,
            &pijul_core::DEFAULT_SEPARATOR,
            channel.clone(),
            repo,
            store,
            "",
            1,
        )
        .map_err(|e| format!("pijul record: {e}"))?;
    let rec = state.finish();
    let actions = rec
        .actions
        .into_iter()
        .map(|a| a.globalize(&*txn.read()).unwrap())
        .collect();
    let mut change = Change::make_change(
        &*txn.read(),
        channel,
        actions,
        std::mem::take(&mut *rec.contents.lock()),
        ChangeHeader {
            message: message.to_owned(),
            authors: vec![],
            description: None,
            timestamp: Timestamp::from_second(ts_secs).unwrap(),
        },
        Vec::new(),
    )
    .map_err(|e| format!("pijul make_change: {e}"))?;
    enum SaveErr {
        Store(pijul_core::changestore::memory::Error),
        Change(pijul_core::change::ChangeError),
    }
    impl std::fmt::Display for SaveErr {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Self::Store(e) => write!(f, "{e}"),
                Self::Change(e) => write!(f, "{e}"),
            }
        }
    }
    impl From<pijul_core::changestore::memory::Error> for SaveErr {
        fn from(e: pijul_core::changestore::memory::Error) -> Self {
            Self::Store(e)
        }
    }
    impl From<pijul_core::change::ChangeError> for SaveErr {
        fn from(e: pijul_core::change::ChangeError) -> Self {
            Self::Change(e)
        }
    }
    let hash = store
        .save_change(&mut change, |_, _| Ok::<_, SaveErr>(()))
        .map_err(|e| format!("pijul save_change: {e}"))?;
    pijul_core::apply::apply_local_change(&mut *txn.write(), channel, &change, &hash, &rec.updatables)
        .map_err(|e| format!("pijul apply_local: {e}"))?;
    Ok(hash)
}
