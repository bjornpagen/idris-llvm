# A New Numerical Abstract Domain Based on Difference-Bound Matrices

- **Authors:** Antoine Miné (École Normale Supérieure)
- **Venue / year:** Programs as Data Objects II (PADO 2001), LNCS 2053, pp. 155–172, Springer,
  2001. DOI 10.1007/3-540-44978-7_10 (checked against Crossref, 2026-11-04).
- **Canonical link:** https://doi.org/10.1007/3-540-44978-7_10; the author's copy on arXiv,
  cs/0703073v2 (2007-03-16).
- **License:** arXiv's assumed licence for submissions of 1991–2003
  (`http://arxiv.org/licenses/assumed-1991-2003/`), which grants arXiv a licence to distribute,
  not others. So the copy carries no grant to redistribute.
- **Thread(s):** proofs-kept (proposal 0000, stage 2: a family's index invariant, the zone)
- **Storage form:** none. The copy was fetched, read and verified, and is linked, not stored,
  since this repository is public.
- **Status:** link-only

## The copy, to fetch again and check

| Copy | URL | Bytes | SHA-256 |
| --- | --- | --- | --- |
| arXiv v2, 18 pages, PDF 1.4 | https://arxiv.org/pdf/cs/0703073v2 | 241,205 | `458e3cc38a704eee62c20be0ed51f6f09c7b32b7b1bf43dda01371879d06fc48` |

## Provenance

Fetched 2026-11-04 with `curl -sSL` (HTTP 200). Title, author and venue were read from the
first page and the arXiv record, and checked against Crossref.

## What the design record reads in it

- **Constraints and matrices** (§2): `v_j − v_i ≤ c` and `±v_i ≤ c`, the latter as differences
  with a variable fixed to 0; a DBM `m_ij = c` for `v_j − v_i ≤ c`, `+∞` elsewhere.
- **Emptiness and normal form** (§3, Thm 1–3): empty iff a strictly negative cycle; the
  shortest-path closure (Floyd–Warshall, O(n³)) is the smallest DBM of the same domain, a normal
  form, so equality and inclusion are tests on closed DBMs; projection reads the closure
  (Thm 4).
- **Operators** (§4): intersection pointwise min, exact but not closed (Thm 5); union pointwise
  max, the best upper bound only on closed arguments (Thm 6); widening pointwise, keeping an
  entry that did not grow, else `+∞` (Thm 7), whose finite-chain property is lost if the left
  argument is closed (Fig. 3), the right may be; narrowing (Thm 9); forget (Thm 10); guards
  (Def 12) and assignments (Def 14): exact for `x ← y + c` and `x ← c`, an interval otherwise.
- **Lattices** (§5): DBMs with ⊥ form a lattice, complete over ℤ (Thm 15); closed DBMs give a
  Galois insertion (Thm 16), but fixpoints with widening run over unclosed DBMs.

Read for proposal 0000's R6, a family member's zone derived by Kleene iteration over its
constructors (`proposals/0000-proofs-kept.md` §2.3, §3 R6).

## Related

`mine-2001-octagon` (link-only), which extends it to `±x ± y ≤ c`.
