// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Compact compiler projection of the measured native wrapper ABI.

use crate::{
    AbiScalar, FrameObservation, FutureOutput, NativeDescriptor, NativeOperand, NativeResult,
    NativeScalar, ParamContract, ReturnContract, ScalarTy, SealedContract, VerifiedOperation,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Entry {
    Digest,
    Direct,
    Start,
    Poll,
    Wait,
    Request,
    Cancel,
    Close,
}

impl Entry {
    pub fn writes_receipt(self) -> bool {
        matches!(self, Self::Poll | Self::Wait | Self::Request | Self::Cancel)
    }

    fn suffix(self) -> &'static str {
        match self {
            Self::Digest | Self::Direct => "",
            Self::Start => "_start",
            Self::Poll => "_poll",
            Self::Wait => "_wait",
            Self::Request => "_request",
            Self::Cancel => "_cancel",
            Self::Close => "_close",
        }
    }

    pub fn idris(self, op: &VerifiedOperation) -> String {
        format!("{}{}", op.as_name, self.suffix())
    }
    pub fn symbol(self, op: &VerifiedOperation) -> String {
        format!("{}{}", op.symbol_name, self.suffix())
    }
}

/// One C transport used to check the measured ABI and name both adapters.
pub struct Leaf<'a> {
    pub entry: Entry,
    pub idris: String,
    pub symbol: String,
    pub op_hash: &'a str,
    pub params: &'a [ParamContract],
    pub returns: ReturnContract,
}

impl<'a> Leaf<'a> {
    pub fn digest(contract: &'a SealedContract) -> Self {
        Self {
            entry: Entry::Digest,
            idris: "contractDigestPrefix".into(),
            symbol: format!(
                "r2i_{}_contractDigestPrefix",
                &contract.contract_sha256[..12]
            ),
            op_hash: &contract.contract_sha256,
            params: &[],
            returns: ReturnContract::Scalar(ScalarTy::U64),
        }
    }

    pub fn operation(op: &'a VerifiedOperation) -> impl Iterator<Item = Self> + 'a {
        use Entry::*;
        static KEY: [ParamContract; 1] = [ParamContract::Scalar {
            index: 0,
            label: String::new(),
            ty: ScalarTy::U64,
        }];
        let entries: &[Entry] = match op.returns {
            ReturnContract::Owner(FutureOutput::Open { .. }) => {
                &[Start, Poll, Wait, Request, Cancel, Close]
            }
            ReturnContract::Owner(_) => &[Start, Poll, Wait, Request, Cancel],
            _ => &[Direct],
        };
        entries.iter().copied().map(move |entry| Self {
            entry,
            idris: entry.idris(op),
            symbol: entry.symbol(op),
            op_hash: &op.op_hash,
            params: if matches!(entry, Direct | Start) {
                &op.params
            } else {
                &KEY
            },
            returns: if entry == Direct {
                op.returns.clone()
            } else {
                ReturnContract::Scalar(ScalarTy::U64)
            },
        })
    }
}

#[derive(Clone, Copy)]
pub enum Transport {
    Unit,
    Buffer,
    Scalar(AbiScalar),
}

impl From<NativeScalar> for Transport {
    fn from(pass: NativeScalar) -> Self {
        use NativeScalar::*;
        Self::Scalar(match pass {
            Plain(s) => s,
            ZeroExt8 => AbiScalar::U8,
            SignExt8 => AbiScalar::I8,
            ZeroExt16 => AbiScalar::U16,
            SignExt16 => AbiScalar::I16,
            ZeroExt32 => AbiScalar::U32,
            SignExt32 => AbiScalar::I32,
        })
    }
}

impl Transport {
    pub fn idris(self) -> &'static str {
        match self {
            Self::Unit => "()",
            Self::Buffer => "Buffer",
            Self::Scalar(s) => s.idris_name(),
        }
    }

    fn tag(self) -> u8 {
        use AbiScalar::*;
        match self {
            Self::Unit => 0,
            Self::Scalar(U8) => 1,
            Self::Scalar(I64) => 2,
            Self::Scalar(U64) => 3,
            Self::Buffer => 4,
            Self::Scalar(I32) => 5,
            Self::Scalar(U32) => 6,
            Self::Scalar(I8) => 7,
            Self::Scalar(I16) => 8,
            Self::Scalar(U16) => 9,
            Self::Scalar(F64) => 10,
        }
    }
}

impl NativeDescriptor {
    pub fn args(&self) -> Vec<Transport> {
        let mut args = Vec::new();
        for arg in &self.operands {
            match *arg {
                NativeOperand::Copy(s) => args.push(s.into()),
                NativeOperand::BorrowedSlice | NativeOperand::Receipt => {
                    args.extend([Transport::Buffer, Transport::Scalar(AbiScalar::I64)]);
                }
            }
        }
        args
    }

    pub fn output(&self) -> Transport {
        match self.result {
            NativeResult::Unit => Transport::Unit,
            NativeResult::Scalar(s) => s.into(),
        }
    }

    pub fn primitive(&self) -> String {
        format!("prim__{}", self.idris_name)
    }
}

pub fn imports(
    contract: &SealedContract,
    archive: &str,
    rows: &[NativeDescriptor],
    reactor: bool,
    internal: &BTreeMap<String, FrameObservation>,
) -> Vec<u8> {
    fn nat(dst: &mut Vec<u8>, mut n: usize) {
        while n >= 128 {
            dst.push((n as u8) | 128);
            n >>= 7;
        }
        dst.push(n as u8);
    }
    fn text(dst: &mut Vec<u8>, s: &str) {
        nat(dst, s.len());
        dst.extend_from_slice(s.as_bytes());
    }
    fn frame(dst: &mut Vec<u8>, f: FrameObservation) {
        nat(dst, f.fixed_bytes as usize);
        dst.push(
            u8::from(f.has_opaque_sp_adjustment)
                | (u8::from(f.has_calls) << 1)
                | (u8::from(f.has_tail_call) << 2),
        );
    }
    let mut out = b"R2I\x02".to_vec();
    text(&mut out, &contract.target.llvm_target);
    text(&mut out, &contract.contract_sha256);
    text(&mut out, archive);
    text(&mut out, &contract.module);
    nat(&mut out, rows.len());
    for row in rows {
        text(
            &mut out,
            &format!("{}.Internal.Native.{}", contract.module, row.primitive()),
        );
        text(&mut out, &row.symbol_name);
        out.push(row.output().tag());
        let args = row.args();
        nat(&mut out, args.len());
        out.extend(args.into_iter().map(Transport::tag));
        frame(&mut out, row.local_frame);
    }
    out.push(u8::from(reactor));
    nat(&mut out, internal.len());
    for (name, f) in internal {
        text(&mut out, name);
        frame(&mut out, *f);
    }
    out
}
