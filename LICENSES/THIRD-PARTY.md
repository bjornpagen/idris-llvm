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
| GMP | native big integers (`Integer` in `runtime/rust/numeric/` and `runtime/rust/memory/heap.rs`) | LGPL-3.0-or-later OR GPL-2.0-or-later | `third_party/gmp/COPYING*` |
| LLVM 24 (`clang`, `lld`, `libc++`, `compiler-rt`) | toolchain compiler/linker and runtime bitcode | Apache-2.0 WITH LLVM-exception | `LICENSES/Apache-2.0.txt`, `LICENSES/LLVM-exception.txt` |
| Idris 2 (`third_party/Idris2`, unmodified pin) | host side only: builds the checker and the frontend | BSD-3-Clause | `third_party/Idris2/LICENSE` |
| Chez Scheme (pinned toolchain) | host side only: runs Idris 2 and the test runner | Apache-2.0 | the pin's tree under `.toolchain/` |

One entry is not permissive: **GMP**, which we take under
LGPL-3.0, not GPL-2.0. The native runtime calls it for `Integer` (24 entry
points: 23 `__gmpz_*`/`__gmpn_*` declarations in `runtime/rust/numeric/gmp.rs`
called from `runtime/rust/numeric.rs`, `runtime/rust/numeric/arithmetic.rs` and
`runtime/rust/numeric/text.rs`, plus `__gmp_set_memory_functions` in
`runtime/rust/memory/heap.rs`; freestanding Wasm64 uses
`runtime/rust/wasm/integer.rs` without GMP). GMP enters every native link as a
static archive, never as bitcode, so a shipped compiler carries it, and so does
every native program that uses `Integer`.
LGPL-3.0 §4 lets such a combined work go out under our terms with its
notice and the GPL and LGPL texts, and one of: the application in a
form the user can relink against a modified GMP (§4(d)(0)), or a shared
library (§4(d)(1)), which AGENTS.md's static linking rules out.

The default, until the owner decides with counsel: GMP stays, statically
linked, and a shipped binary meets §4(d)(0) with a relink kit. For a
program, the kit is the native object file `idris-llvm --emit=obj` writes, the
runtime archive (`libidris_rt.a` or `libidris_rt_checked.a`, plus
`idris_rt.thin.o` for ThinLTO links, built by `./dev runtime` and published
with the native compiler by `./dev self`), the rest of the link line with GMP
in it (`idris-llvm --print-link-flags`), and GMP's source at the pin. For a
compiler release, it is the static libraries and the final link command its
build already writes. The notice and both license texts travel beside
the binary. Nothing is owed while the repository ships source alone:
`./dev bootstrap` (`tools/bootstrap.sh`) and `./dev build` / `./dev self` build
every binary on the user's machine.

Open, for the owner with counsel: whether that kit is acceptable for the
binaries he means to ship (a compiler release, programs, and the
programs users build and ship), or whether GMP must go. If it goes, a
permissive bignum takes its place behind `runtime/rust/numeric/`'s interface
(removing the allocator hook in `runtime/rust/memory/heap.rs`), the only code
that calls GMP, chosen in a proposal of its own.
