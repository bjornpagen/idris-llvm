# Snapshot addendum: rustc-dev-guide, move paths and drop elaboration (moves)

Files added to `docs/rustc-dev-guide/` at the snapshot's own pin, for proposal 0026
(`proposals/0026-move.md`); to be merged into `SNAPSHOT.md`.

- **Upstream:** `rust-lang/rustc-dev-guide`, https://github.com/rust-lang/rustc-dev-guide.
- **Revision:** `20a4fdd79ed91d0e04f7d48919423d799e3375f0` (the snapshot's pin).
- **Fetched:** 2026-11-04, from
  `https://raw.githubusercontent.com/rust-lang/rustc-dev-guide/20a4fdd79ed91d0e04f7d48919423d799e3375f0/<path>`
  (HTTP 200 each).
- **Paths:** relative to the repository root.
- **Licence:** MIT OR Apache-2.0 (as the snapshot's).

**What is here and why.**
- `src/borrow-check/moves-and-initialization/move-paths.md`: which places the borrow
  checker tracks as moved or initialized. "You cannot move an individual element of an
  array, so if we have e.g. `foo: [String; 3]`, there would be no move-path for `foo[1]`";
  only slice patterns give constant-index subpaths.
- `src/mir/drop-elaboration.md`: what a place that may be moved from costs: a drop flag
  per path whose initialization is known only at run time, and an `Open` drop that drops
  field by field.

## File manifest

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `src/borrow-check/moves-and-initialization/move-paths.md` | 7186 | `d23f201b1d4a4ee493ab079be75413027b2c215aefcc69a707fb20053061c350` |
| `src/mir/drop-elaboration.md` | 9081 | `8ce0a7b93d26c98cbcc5d59bd46ca65f7a0708a78bc7dcef4b099c735266457e` |
