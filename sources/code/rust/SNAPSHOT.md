# Snapshot: Rust's core library, the moves of a place (swap, replace, take)

- **Upstream:** `rust-lang/rust`, https://github.com/rust-lang/rust.
- **Revision:** `main` at `2d20b42b883dcfc014f3c2c56081eeb6091c2179`
  (`git ls-remote https://github.com/rust-lang/rust.git HEAD`, 2026-11-04).
- **Fetched:** 2026-11-04, from
  `https://raw.githubusercontent.com/rust-lang/rust/2d20b42b883dcfc014f3c2c56081eeb6091c2179/<path>`.
- **Paths:** relative to the repository root. Both files are excerpts, suffixed so.
- **Licence:** MIT OR Apache-2.0 (the repository's `LICENSE-MIT` and `LICENSE-APACHE`, not
  copied here).
- **Threads:** moves (proposal 0026, `proposals/0026-move.md`).

**What is here and why.**
- `library/core/src/slice/mod.rs.swap-excerpt`: lines 885-962 of `library/core/src/slice/mod.rs`
  (220,235 bytes, SHA-256 `8ccdeddf5f67451fe48b4ef882facb831b9f0c37b1d732e5993f5839ec55a738`):
  `<[T]>::swap` and `swap_unchecked`. A slice's two elements trade places through
  `ptr::swap`; "If `a` equals `b`, it's guaranteed that elements won't change value."
- `library/core/src/mem/mod.rs.swap-excerpt`: lines 810-981 of `library/core/src/mem/mod.rs`
  (63,460 bytes, SHA-256 `c23727c64d58d0303c92e7771bfd211c4454922bc298a6fadaf0217f789d3315`):
  `mem::swap`, `mem::take` and `mem::replace`. `replace`'s documentation shows the read of
  `self.buf[i]` followed by its write refused (`E0507`, "cannot move out"), and its body
  states when a hole between a read and a write is sound: "We read from `dest` but directly
  write `src` into it afterwards, such that the old value is not duplicated. Nothing is
  dropped and nothing here can panic."

**Not taken.** The rest of both files; `ptr::swap` and the `typed_swap_nonoverlapping`
intrinsic (their contracts are restated in the comments taken).

## File manifest

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `library/core/src/slice/mod.rs.swap-excerpt` | 2482 | `07169f300b72db9e5297777cabefd8b609bf83be0c2b380dddc38485a03453a2` |
| `library/core/src/mem/mod.rs.swap-excerpt` | 5424 | `9ae38d18d29bdcbbd86aee500c9ddfd45a89d5e408a4d21984e01bf3449c754b` |
