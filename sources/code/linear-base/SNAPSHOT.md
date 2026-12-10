# Snapshot: linear-base, the linear mutable array

- **Upstream:** `tweag/linear-base`, https://github.com/tweag/linear-base.
- **Revision:** `master` at `abbb74f45f7dc395436159b9c12fe26ed5c30259`
  (`git ls-remote https://github.com/tweag/linear-base.git HEAD`, 2026-11-04).
- **Fetched:** 2026-11-04, from
  `https://raw.githubusercontent.com/tweag/linear-base/abbb74f45f7dc395436159b9c12fe26ed5c30259/src/Data/Array/Mutable/Linear/Internal.hs`.
- **Paths:** relative to the repository root.
- **Licence:** MIT (the repository's `LICENSE`, "Copyright (c) Tweag Holding and its
  affiliates", not copied here).
- **Threads:** moves (proposal 0026, `proposals/0026-move.md`).

**What is here and why.** `src/Data/Array/Mutable/Linear/Internal.hs`, whole: Linear
Haskell's own linear array (`bernardy-2018-linear-haskell`'s interface, built). A read gives
the element unrestricted with the array back (`get :: Int -> Array a %1 -> (Ur a, Array a)`)
and a write discards what it overwrites (`set`); there is no swap. Under GHC's tracing
collector neither copies nor releases anything, so nothing asks for one; under reference
counting each read and overwrite costs a count, which is why the counted systems of 0026
give the swap.

## File manifest

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `src/Data/Array/Mutable/Linear/Internal.hs` | 8143 | `d39a4646b1f9397191c1ce1529466977ac9b62500b412209f3bc4fcfb2c6c824` |
