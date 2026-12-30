<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Third parties in what we ship

Every program this compiler makes is statically linked,
so distribution is the act that matters: this file names every
third party whose code reaches a shipped binary, its license, and
where its text lives. It is updated alongside `toolchain.lock.json`
whenever a third-party dependency changes.

| Part | Used as | License (SPDX) | Text |
| --- | --- | --- | --- |
| snmalloc | the runtime's allocator | MIT | `third_party/snmalloc/LICENSE` |
| dtolnay/ryu | Rust float printing in the runtime | Apache-2.0 OR BSL-1.0 | [LICENSE-APACHE](https://github.com/dtolnay/ryu/blob/1.0.23/LICENSE-APACHE), [LICENSE-BOOST](https://github.com/dtolnay/ryu/blob/1.0.23/LICENSE-BOOST) |
| simdutf | UTF work in the runtime | Apache-2.0 OR MIT | `third_party/simdutf/LICENSE-*` |
| LLVM 24 (`clang`, `lld`, `libc++`, `compiler-rt`) | toolchain compiler/linker and runtime bitcode | Apache-2.0 WITH LLVM-exception | `LICENSES/Apache-2.0.txt`, `LICENSES/LLVM-exception.txt` |
| Idris 2 (`third_party/Idris2`, unmodified pin) | host side only: builds the checker and the frontend | BSD-3-Clause | `third_party/Idris2/LICENSE` |
| Chez Scheme (pinned toolchain) | host side only: runs Idris 2 and the test runner | Apache-2.0 | the pin's tree under `.toolchain/` |

**Every component reaching a shipped binary is 100% permissive.**
Both native and freestanding Wasm64 `Integer` / `Nat` arbitrary-precision
arithmetic use the repository's own `0BSD` pure-Rust 64-bit limbs in
`runtime/rust/numeric/limbs.rs` (0 GMP symbols in `libidris_rt.a`,
`libidris_rt_checked.a`, `idris_rt.thin.o`, `wasm64-unknown-unknown/libidris_rt.a`,
the self-hosted `idris-llvm` compiler, or any compiled program).

### Host-only test and benchmark oracle (never shipped)

`third_party/gmp` (`LGPL-3.0-or-later OR GPL-2.0-or-later`, text in
`third_party/gmp/COPYING*`) is retained in `.toolchain/sysroot/` **solely**
as an independent mathematical reference oracle for C++ property tests
(`tests/runtime-{bigs,doubles,text,shard}` via `tools/prop/bigmodel.h`) and
the C `bench/pidigits/main.c` comparison benchmark. It is never linked into
`libidris_rt.a`, `libidris_rt_checked.a`, `idris-llvm`, or any program built
by `idris-llvm`.
