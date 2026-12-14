// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Compact compiler projection of the measured native wrapper ABI.

use crate::{
    AbiScalar, ExtractedAbi, ExtractedArgAbi, FrameObservation, FutureOutput, NativeDescriptor,
    NativeOperand, NativeResult, NativeScalar, ParamContract, Passing, Refusal, RefusalReason,
    ReturnContract, ScalarTy, SealedContract, VerifiedOperation, WrapperVerifyReport,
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
    fn tag(self) -> u8 {
        match self {
            Self::Digest => 0,
            Self::Direct => 1,
            Self::Start => 2,
            Self::Poll => 3,
            Self::Wait => 4,
            Self::Request => 5,
            Self::Cancel => 6,
            Self::Close => 7,
        }
    }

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
    pub fn symbol(self, contract: &SealedContract, op: &VerifiedOperation) -> String {
        contract.symbol(&self.idris(op))
    }
}

/// One C transport used to check the measured ABI and name both adapters.
pub struct Leaf<'a> {
    pub entry: Entry,
    pub idris: String,
    pub symbol: String,
    pub params: &'a [ParamContract],
    pub returns: ReturnContract,
}

impl<'a> Leaf<'a> {
    pub fn digest(contract: &'a SealedContract) -> Self {
        Self {
            entry: Entry::Digest,
            idris: "contractDigestPrefix".into(),
            symbol: contract.symbol("contractDigestPrefix"),

            params: &[],
            returns: ReturnContract::Scalar(ScalarTy::U64),
        }
    }

    fn operation(contract: &'a SealedContract, op: &'a VerifiedOperation) -> impl Iterator<Item = Self> + 'a {
        use Entry::*;
        static KEY: [ParamContract; 1] =
            [ParamContract::Scalar { index: 0, label: String::new(), ty: ScalarTy::U64 }];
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
            symbol: entry.symbol(contract, op),

            params: if matches!(entry, Direct | Start) { &op.params } else { &KEY },
            returns: if entry == Direct {
                op.returns.clone()
            } else {
                ReturnContract::Scalar(ScalarTy::U64)
            },
        })
    }
}

// A buffer and its signed extent are one argument. Only the host boundary
// flattens them. A result area has the opposite borrow direction.
#[derive(Clone, Copy)]
pub enum Transport<S = AbiScalar> {
    Buffer,
    Receipt,
    Shared,
    Owned,
    Scalar(S),
}

#[derive(Clone, Copy)]
pub enum Output<S = AbiScalar> {
    Unit,
    Scalar(S),
    Owned,
}

impl Output {
    pub fn idris(self) -> &'static str {
        match self {
            Self::Unit => "()",
            Self::Scalar(s) => s.idris_name(),
            Self::Owned => "AnyPtr",
        }
    }

    fn measure(self, arg: &ExtractedArgAbi) -> Option<Output<NativeScalar>> {
        Some(match self {
            Self::Unit if arg.passing == Passing::Unit && arg.size_bytes == 0 => Output::Unit,
            Self::Scalar(ty) => Output::Scalar(arg.native_scalar(ty)?),
            Self::Owned if arg.pointer(Passing::MutVoid) => Output::Owned,
            _ => return None,
        })
    }
}

impl ReturnContract {
    pub fn transport(&self) -> Output {
        use Output::*;
        match self {
            Self::Unit => Unit,
            Self::Scalar(s) => Scalar(s.transport()),
            Self::Owner(_) => Scalar(AbiScalar::U64),
            Self::OptionScalar(_) | Self::OptionIndex { .. } | Self::OptionPrefix { .. } => {
                Scalar(AbiScalar::I64)
            }
            Self::OwnedCopyBytes { .. }
            | Self::OwnedString
            | Self::OwnedBytes
            | Self::ResultOwnedBytes { .. }
            | Self::ResultOwnedString { .. }
            | Self::ResultScalar { .. }
            | Self::OpaqueHandle { .. }
            | Self::ResultOpaqueHandle { .. } => Owned,
        }
    }
}

pub struct Call {
    pub name: String,
    pub symbol: String,
    pub args: Vec<Transport>,
    pub result: Output,
}

impl Leaf<'_> {
    pub fn call(&self) -> Call {
        use Transport::*;
        let mut args: Vec<_> = self
            .params
            .iter()
            .map(|p| match p {
                ParamContract::Scalar { ty, .. } => Scalar(ty.transport()),
                ParamContract::OpaqueHandle { .. } if self.entry == Entry::Start => {
                    Scalar(AbiScalar::U64)
                }
                ParamContract::OpaqueHandle { .. } => Shared,
                ParamContract::SharedByteSlice { .. }
                | ParamContract::SharedStr { .. }
                | ParamContract::OwnedCopyMutSlice { .. } => Buffer,
            })
            .collect();
        if self.entry.writes_receipt() {
            args.push(Receipt);
        }
        Call {
            name: self.idris.clone(),
            symbol: self.symbol.clone(),
            args,
            result: self.returns.transport(),
        }
    }
}

impl SealedContract {
    pub fn needs_owned_result(&self) -> bool {
        self.operations.iter().any(|op| matches!(op.returns.transport(), Output::Owned))
    }

    // Private entry names are meaningful only within a sealed contract.
    // Every exported operation, destructor and helper uses that same namespace.
    pub fn symbol(&self, name: &str) -> String {
        format!("r2i_{}_{name}", self.contract_sha256)
    }

    pub fn leaves(&self) -> impl Iterator<Item = Leaf<'_>> {
        std::iter::once(Leaf::digest(self))
            .chain(self.operations.iter().flat_map(|op| Leaf::operation(self, op)))
    }

    pub(crate) fn validate_names(&self) -> Result<(), Refusal> {
        let mut names = std::collections::BTreeSet::new();
        for call in self.chez_calls() {
            if !names.insert(call.name.clone()) {
                return Err(Refusal::new(
                    format!("multiple generated bindings for {}", call.name),
                    &self.module,
                    RefusalReason::InvalidIdentifier,
                    "choose a distinct import name, including generated owner and result methods",
                ));
            }
        }
        Ok(())
    }

    fn owned_helpers(&self) -> impl Iterator<Item = Call> {
        use Transport::*;
        let i = Output::Scalar(AbiScalar::I64);
        [
            ("resStatus", vec![Shared], i),
            ("resLen", vec![Shared], i),
            ("resCopy", vec![Shared, Receipt], i),
            ("resScalarBits", vec![Shared], Output::Scalar(AbiScalar::U64)),
            ("resScalarDouble", vec![Shared], Output::Scalar(AbiScalar::F64)),
            ("resTakeHandle", vec![Owned], Output::Owned),
            ("resFree", vec![Owned], Output::Unit),
        ]
        .into_iter()
        .map(move |(name, args, result)| Call {
            name: name.into(),
            symbol: self.symbol(name),
            args,
            result,
        })
    }

    pub fn chez_calls(&self) -> Vec<Call> {
        let mut calls: Vec<_> = self.leaves().map(|leaf| leaf.call()).collect();
        if self.needs_owned_result() {
            calls.extend(self.owned_helpers());
        }
        for h in self.handles.iter().filter(|h| h.owner_type.is_none()) {
            let name = format!("drop{}", h.name);
            calls.push(Call {
                symbol: self.symbol(&name),
                name,
                args: vec![Transport::Owned],
                result: Output::Scalar(AbiScalar::I64),
            });
        }
        calls
    }
}

fn mismatch(symbol: &str, what: &str) -> Refusal {
    Refusal::new(
        what,
        symbol,
        RefusalReason::AbiMismatch,
        "regenerate the adapter with the pinned compiler and its matching transport",
    )
}

pub struct Wrappers<'a>(BTreeMap<&'a str, &'a ExtractedAbi>);

impl WrapperVerifyReport {
    pub fn exports(&self) -> Result<Wrappers<'_>, Refusal> {
        let mut exports = BTreeMap::new();
        for w in &self.wrappers {
            if exports.insert(w.symbol_name.as_str(), &w.abi).is_some() {
                return Err(mismatch(&w.symbol_name, "duplicate wrapper definition"));
            }
        }
        Ok(Wrappers(exports))
    }
}

impl ExtractedArgAbi {
    fn pointer(&self, passing: Passing) -> bool {
        self.passing == passing && self.size_bytes == 8 && self.align_bytes == 8
    }
}

impl Transport {
    fn measure(
        self,
        args: &mut std::slice::Iter<'_, ExtractedArgAbi>,
    ) -> Option<Transport<NativeScalar>> {
        use Transport::*;
        let arg = args.next()?;
        Some(match self {
            Scalar(ty) => Scalar(arg.native_scalar(ty)?),
            Shared if arg.pointer(Passing::ConstVoid) => Shared,
            Owned if arg.pointer(Passing::MutVoid) => Owned,
            Buffer if arg.pointer(Passing::ConstBytes) => {
                args.next()?.native_scalar(AbiScalar::I64)?;
                Buffer
            }
            Receipt if arg.pointer(Passing::MutBytes) => {
                args.next()?.native_scalar(AbiScalar::I64)?;
                Receipt
            }
            _ => return None,
        })
    }
}

impl Wrappers<'_> {
    pub fn finish(self) -> Result<(), Refusal> {
        match self.0.first_key_value() {
            None => Ok(()),
            Some((symbol, _)) => Err(mismatch(symbol, "unexpected wrapper definition")),
        }
    }

    fn take(
        &mut self,
        call: &Call,
    ) -> Result<(Vec<Transport<NativeScalar>>, Output<NativeScalar>), Refusal> {
        let symbol = &call.symbol;
        let abi = self
            .0
            .remove(symbol.as_str())
            .ok_or_else(|| mismatch(symbol, "missing wrapper definition"))?;
        if !abi.fixed_c || abi.can_unwind || abi.fixed_count != abi.args.len() {
            return Err(mismatch(symbol, "wrapper must use a fixed non-unwinding C ABI"));
        }
        let mut args = abi.args.iter();
        let inputs = call
            .args
            .iter()
            .map(|a| a.measure(&mut args))
            .collect::<Option<Vec<_>>>()
            .filter(|_| args.len() == 0)
            .ok_or_else(|| mismatch(symbol, "wrapper operands disagree with the contract"))?;
        let output = call
            .result
            .measure(&abi.ret)
            .ok_or_else(|| mismatch(symbol, "wrapper result disagrees with the contract"))?;
        Ok((inputs, output))
    }

    pub fn check_chez(mut self, contract: &SealedContract) -> Result<(), Refusal> {
        for call in contract.chez_calls() {
            self.take(&call)?;
        }
        self.finish()
    }

    pub fn native(&mut self, op: &Leaf<'_>) -> Result<(Vec<NativeOperand>, NativeResult), Refusal> {
        use Transport::*;
        let (args, ret) = self.take(&op.call())?;
        let operands = args
            .into_iter()
            .map(|a| match a {
                Scalar(pass) => Ok(NativeOperand::Copy(pass)),
                Buffer => Ok(NativeOperand::BorrowedSlice),
                Receipt => Ok(NativeOperand::Receipt),
                _ => Err(mismatch(&op.symbol, "operand requires a Chez owner")),
            })
            .collect::<Result<_, _>>()?;
        let result = match ret {
            Output::Unit => NativeResult::Unit,
            Output::Scalar(pass) => NativeResult::Scalar(pass),
            _ => return Err(mismatch(&op.symbol, "result requires a Chez owner")),
        };
        Ok((operands, result))
    }
}

impl From<NativeScalar> for AbiScalar {
    fn from(pass: NativeScalar) -> Self {
        use NativeScalar::*;
        match pass {
            Plain(s) => s,
            ZeroExt8 => AbiScalar::U8,
            SignExt8 => AbiScalar::I8,
            ZeroExt16 => AbiScalar::U16,
            SignExt16 => AbiScalar::I16,
            ZeroExt32 => AbiScalar::U32,
            SignExt32 => AbiScalar::I32,
        }
    }
}

impl Transport {
    pub fn idris(self) -> &'static str {
        match self {
            Self::Buffer | Self::Receipt => "Buffer",
            Self::Shared | Self::Owned => "AnyPtr",
            Self::Scalar(s) => s.idris_name(),
        }
    }
}

// A machine signature retains rustc's extension decision. Flattening
// through the Idris type would silently identify distinct C ABIs.
impl NativeScalar {
    fn tag(self) -> u8 {
        use AbiScalar::*;
        match self {
            Self::Plain(U8) => 1,
            Self::Plain(I64) => 2,
            Self::Plain(U64) => 3,
            Self::Plain(I32) => 5,
            Self::Plain(U32) => 6,
            Self::Plain(I8) => 7,
            Self::Plain(I16) => 8,
            Self::Plain(U16) => 9,
            Self::Plain(F64) => 10,
            Self::ZeroExt8 => 12,
            Self::SignExt8 => 13,
            Self::ZeroExt16 => 14,
            Self::SignExt16 => 15,
            Self::ZeroExt32 => 16,
            Self::SignExt32 => 17,
        }
    }
}

impl NativeDescriptor {
    pub fn args(&self) -> Vec<Transport> {
        let mut args = Vec::new();
        for arg in &self.operands {
            match *arg {
                NativeOperand::Copy(s) => args.push(Transport::Scalar(s.into())),
                NativeOperand::BorrowedSlice | NativeOperand::Receipt => {
                    args.extend([Transport::Buffer, Transport::Scalar(AbiScalar::I64)]);
                }
            }
        }
        args
    }

    pub fn output(&self) -> Output {
        match self.result {
            NativeResult::Unit => Output::Unit,
            NativeResult::Scalar(s) => Output::Scalar(s.into()),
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
    let mut out = b"R2I\x05".to_vec();
    text(&mut out, &contract.target.llvm_target);
    text(&mut out, &contract.contract_sha256);
    text(&mut out, archive);
    text(&mut out, &contract.module);
    nat(&mut out, rows.len());
    for row in rows {
        text(&mut out, &row.idris_name);
        out.push(row.entry.tag());
        out.push(match row.result {
            NativeResult::Unit => 0,
            NativeResult::Scalar(s) => s.tag(),
        });
        nat(&mut out, row.operands.len());
        out.extend(row.operands.iter().map(|arg| match *arg {
            NativeOperand::Copy(s) => s.tag(),
            NativeOperand::BorrowedSlice => 4,
            NativeOperand::Receipt => 11,
        }));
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
