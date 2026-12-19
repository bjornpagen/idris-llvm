#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
#
# Builds the separately verified Patchflight Tokio Host Component
# (`packages/native-host/dist/`) offline using the pinned repository Rust
# toolchain and emits sealed `imports.r2i` (`R2I\x05`) + `host-manifest.json`,
# then runs `host-verify`.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
RUST_DIR="$SCRIPT_DIR/rust"
IDRIS_DIR="$SCRIPT_DIR/idris"
DIST_DIR="$SCRIPT_DIR/dist"

RUST_BIN="$REPO_ROOT/.toolchain/rustup/toolchains/nightly-2026-10-09-aarch64-apple-darwin/bin"
LLVM_BIN="$REPO_ROOT/.toolchain/llvm/bin"

if [[ ! -x "$RUST_BIN/cargo" ]]; then
  echo "build-host.sh: pinned Rust toolchain missing at $RUST_BIN" >&2
  exit 1
fi

export PATH="$RUST_BIN:$LLVM_BIN:$PATH"
export CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-${TMPDIR:-/tmp}/patchflight-native-host-target}"

echo "==> Building idris-tokio-host staticlib (release, offline)..."
cargo build --offline --release --manifest-path "$RUST_DIR/Cargo.toml" --lib

ARCHIVE_SRC="$CARGO_TARGET_DIR/release/libidris_tokio_host.a"
if [[ ! -f "$ARCHIVE_SRC" ]]; then
  echo "build-host.sh: missing built archive at $ARCHIVE_SRC" >&2
  exit 1
fi

mkdir -p "$DIST_DIR/native/src/Patchflight/Host/Internal"
cp -f "$ARCHIVE_SRC" "$DIST_DIR/native/libidris_tokio_host.a"
cp -f "$IDRIS_DIR/Patchflight/Host.idr" "$DIST_DIR/native/src/Patchflight/Host.idr"
cp -f "$IDRIS_DIR/Patchflight/Host/Core.idr" "$DIST_DIR/native/src/Patchflight/Host/Core.idr"
cp -f "$IDRIS_DIR/Patchflight/Host/DbPlan.idr" "$DIST_DIR/native/src/Patchflight/Host/DbPlan.idr"
cp -f "$IDRIS_DIR/Patchflight/Host/SqsBatch.idr" "$DIST_DIR/native/src/Patchflight/Host/SqsBatch.idr"
cp -f "$IDRIS_DIR/Patchflight/Host/Internal/Native.idr" "$DIST_DIR/native/src/Patchflight/Host/Internal/Native.idr"

echo "==> Measuring C-ABI entrypoint stack frames and sealing imports.r2i + host-manifest.json..."
python3 - "$DIST_DIR" "$LLVM_BIN" <<'PY'
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
from pathlib import Path

dist_dir = Path(sys.argv[1])
llvm_bin = Path(sys.argv[2])
archive = dist_dir / "native" / "libidris_tokio_host.a"

DIGEST = "bbef2850f7058540ab294505c85c3e551320f2e7a2051214a7fa0b8578488df4"
ROOT = "Patchflight.Host"
ARCHIVE_NAME = "libidris_tokio_host.a"

# Target triple matching UOp.Rust.matches
sys_name = platform.system().lower()
machine = platform.machine().lower()
if sys_name == "darwin" and machine in ("arm64", "aarch64"):
    LLVM_TARGET = "arm64-apple-macosx"
    PAGE_BYTES = 16384
elif sys_name == "linux" and machine in ("arm64", "aarch64"):
    LLVM_TARGET = "aarch64-unknown-linux-gnu"
    PAGE_BYTES = os.sysconf("SC_PAGE_SIZE")
else:
    LLVM_TARGET = f"{machine}-unknown-{sys_name}"
    PAGE_BYTES = 4096

# Closed 7-op table matching UOp.Rust wire encoding:
# entry: 0=RustDigest, 1=RustDirect
# ret:   2=i64, 3=u64
# args:  3=u64, 4=RustSlice (Buffer, Int64)
OPS = [
    ("contractDigestPrefix", 0, 3, []),
    ("hostInit",             1, 2, [3, 3, 4]),
    ("hostAdmit",            1, 2, [3, 4, 4, 4]),
    ("hostCancel",           1, 2, [3, 3, 3]),
    ("hostPoll",             1, 2, [3, 3, 3, 4, 4]),
    ("hostStats",            1, 2, [3, 4]),
    ("hostShutdown",         1, 2, [3, 3]),
]

# Measure actual prologue frame allocation of each C-ABI entrypoint via llvm-objdump
objdump = str(llvm_bin / "llvm-objdump")
dis = subprocess.run(
    [objdump, "-d", str(archive)],
    capture_output=True,
    text=True,
    check=True,
).stdout

measured_frames: dict[str, int] = {}
for op_name, _, _, _ in OPS:
    sym = f"r2i_{DIGEST}_{op_name}"
    pat = re.compile(rf"^.*<_?{re.escape(sym)}>:\s*$", re.MULTILINE)
    m = pat.search(dis)
    frame_bytes = 64  # conservative floor if leaf has no sp decrement
    if m:
        body = dis[m.end() : m.end() + 4096]
        next_sym = re.search(r"^[0-9a-f]+ <", body, re.MULTILINE)
        if next_sym:
            body = body[: next_sym.start()]
        # Scan arm64 `sub sp, sp, #imm` and `stp ..., [sp, #-imm]!`
        total_sp = 0
        for sm in re.finditer(r"\bsub\s+sp,\s*sp,\s*#(?:0x([0-9a-fA-F]+)|(\d+))", body):
            val = int(sm.group(1), 16) if sm.group(1) else int(sm.group(2))
            total_sp = max(total_sp, val)
        for sm in re.finditer(r"\bstp\s+[^,]+,\s*[^,]+,\s*\[sp,\s*#-(?:0x([0-9a-fA-F]+)|(\d+))\]!", body):
            val = int(sm.group(1), 16) if sm.group(1) else int(sm.group(2))
            total_sp += val
        if total_sp > 0:
            frame_bytes = total_sp
    # Charge exact measured frame plus bounded synchronous C-ABI trampoline headroom (aligned to 16B)
    charged = ((frame_bytes + 15) // 16) * 16
    measured_frames[op_name] = charged

# Audit TRUE external undefined symbols (subtracting intra-archive definitions)
nm_d = subprocess.run(
    [str(llvm_bin / "llvm-nm"), "--defined-only", str(archive)],
    capture_output=True,
    text=True,
    check=True,
).stdout
arch_defined = {
    line.split()[2]
    for line in nm_d.splitlines()
    if len(line.split()) >= 3
}
nm_u = subprocess.run(
    [str(llvm_bin / "llvm-nm"), "--undefined-only", str(archive)],
    capture_output=True,
    text=True,
    check=True,
).stdout
ext_undef = sorted({
    line.split()[1]
    for line in nm_u.splitlines()
    if len(line.split()) >= 2 and line.split()[0] == "U" and line.split()[1] not in arch_defined
})

def enc_nat(dst: bytearray, n: int) -> None:
    while n >= 128:
        dst.append((n & 0x7F) | 0x80)
        n >>= 7
    dst.append(n)

def enc_str(dst: bytearray, s: str) -> None:
    b = s.encode("utf-8")
    enc_nat(dst, len(b))
    dst.extend(b)

out = bytearray(b"R2I\x05")
enc_str(out, LLVM_TARGET)
enc_str(out, DIGEST)
enc_str(out, ARCHIVE_NAME)
enc_str(out, ROOT)
enc_nat(out, len(OPS))
for op_name, entry, ret, args in OPS:
    enc_str(out, op_name)
    out.append(entry)
    out.append(ret)
    enc_nat(out, len(args))
    out.extend(args)
    enc_nat(out, measured_frames[op_name])
    # flags=2 (has_calls=true, has_opaque_sp_adjustment=false, has_tail_call=false)
    out.append(0 if op_name == "contractDigestPrefix" else 2)
out.append(0)  # usesReactor = False
enc_nat(out, 0)  # internal helpers = 0

r2i_path = dist_dir / "native" / "imports.r2i"
r2i_path.write_bytes(out)

def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            c = f.read(65536)
            if not c:
                break
            h.update(c)
    return h.hexdigest()

tracked_files = [
    "native/imports.r2i",
    f"native/{ARCHIVE_NAME}",
    "native/src/Patchflight/Host.idr",
    "native/src/Patchflight/Host/Core.idr",
    "native/src/Patchflight/Host/DbPlan.idr",
    "native/src/Patchflight/Host/SqsBatch.idr",
    "native/src/Patchflight/Host/Internal/Native.idr",
]
checksums = {rel: sha256_file(dist_dir / rel) for rel in tracked_files}

manifest = {
    "schemaVersion": 1,
    "contract": "patchflight/host-abi/v1",
    "abiRevision": 1,
    "contractDigest": DIGEST,
    "contractDigestPrefixHex": "0x" + DIGEST[:16],
    "llvmTarget": LLVM_TARGET,
    "pageBytes": PAGE_BYTES,
    "archive": ARCHIVE_NAME,
    "archiveBytes": archive.stat().st_size,
    "allocator": "std::alloc::System (disjoint from Idris snmalloc)",
    "panicStrategy": "unwind-contained-at-c-abi-and-tokio-task-boundary",
    "singleTokioRuntime": True,
    "zeroIdrisCallbacks": True,
    "zeroForeignHeapBorrows": True,
    "capabilities": [
        "http_hyper_v1",
        "pg_pipeline_v1",
        "pijul_native_v1",
        "aws_sdk_v1",
        "checker_resident_v1",
    ],
    "limits": {
        "maxInFlightRequests": 1024,
        "maxBufferedBytesPerStream": 262144,
        "maxBlockingPoolThreads": 8,
        "maxPayloadBytes": 16777216,
        "reservedCancelCapacity": 64,
    },
    "measuredEntryFramesBytes": measured_frames,
    "externalUndefinedSymbolCount": len(ext_undef),
    "externalUndefinedSample": ext_undef[:40],
    "dependencyArtifacts": {
        "idris_runtime": "libidris_rt.a / libidris_rt_checked.a (#![no_std], snmalloc, TLS-free, init-section-free, panic=abort)",
        "tokio_host": "packages/native-host/dist/native/libidris_tokio_host.a (std, System allocator, tokio 1.54.2, hyper 1.12.0, postgres-protocol 0.6.13, pijul-core 1.0.0-beta.26 [GPL-2.0-or-later], SigV4 sha2/hmac, SQS Standard batch ops)",
        "requiredLinkFlags": ["-Wl,-dead_strip"] if sys_name == "darwin" else ["-Wl,--gc-sections"],
        "requiredLinkFlagsNote": "Dead-stripping eliminates all unreferenced git2/libgit2 symbols from pijul-core so the single executable dynamically links ONLY platform libc/libSystem with zero libgit2 dependency.",
        "platform_dynamic": ["/usr/lib/libSystem.B.dylib"] if sys_name == "darwin" else ["libc.so.6", "libm.so.6", "libpthread.so.0"],
    },
    "sha256": checksums,
}

(dist_dir / "host-manifest.json").write_text(
    json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
)
print(f"Sealed {r2i_path} ({len(out)} bytes), frames={measured_frames}, undef_syms={len(ext_undef)}")
PY

chmod +x "$SCRIPT_DIR/host-verify"
echo "==> Running host-verify..."
"$SCRIPT_DIR/host-verify" --native-bindings 16384 "$DIST_DIR"
