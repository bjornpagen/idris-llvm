# The Octagon Abstract Domain

- **Authors:** Antoine Miné (École Normale Supérieure)
- **Venue / year:** Analysis, Slicing and Transformation (AST 2001), in Proceedings of the Eighth
  Working Conference on Reverse Engineering (WCRE 2001), pp. 310–319, IEEE, 2001.
  DOI 10.1109/WCRE.2001.957836 (checked against Crossref, 2026-11-04; the record holds no year,
  which the event, WCRE-01, gives).
- **Canonical link:** https://doi.org/10.1109/WCRE.2001.957836; the author's copy on arXiv,
  cs/0703084v2 (2007-03-16).
- **License:** arXiv's assumed licence for submissions of 1991–2003
  (`http://arxiv.org/licenses/assumed-1991-2003/`), which grants arXiv a licence to distribute,
  not others. So the copy carries no grant to redistribute.
- **Thread(s):** proofs-kept (proposal 0000, stage 2)
- **Storage form:** none. The copy was fetched, read and verified, and is linked, not stored,
  since this repository is public.
- **Status:** link-only

## The copy, to fetch again and check

| Copy | URL | Bytes | SHA-256 |
| --- | --- | --- | --- |
| arXiv v2, PDF 1.4 | https://arxiv.org/pdf/cs/0703084v2 | 212,016 | `cab127983caad8dde79f1a6e8f7743080be02c35f4eb15e341fee1ea2e7096b7` |

## Provenance

Fetched 2026-11-04 with `curl -sSL` (HTTP 200). Title, author and venue were read from the
first page and the arXiv record, and checked against Crossref. Read §I–V.

## What the design record reads in it

- **Octagons** (§IV): `±x ± y ≤ c` as a DBM over each variable's positive and negative forms
  (Fig. 5), coherent by its index involution (Thm 1).
- **Normal form needs a strong closure** (§V.C, Def 1, Thm 4), and **over ℤ neither the
  emptiness test nor the strong closure is exact** (§V.A Thm 2.3 and Fig. 6; §V.D): a DBM with
  integer coefficients can state half-integer bounds, and a tightening that keeps O(N³) was not
  known to the author then. Plain DBMs work equally well over ℤ, ℚ and ℝ (§V.D).

Why proposal 0000 keeps differences: a family's constructors give `i0 − i1 ≤ 0` and
`v − n ≤ −1` (§2.3, A8); its instantiation at a ghost's index terms, which may sum several
binders (`lo + gap + 1 ≤ n`), goes to the exact integer polyhedra of value bounds, not to an
octagon, whose integer closure this paper leaves inexact.

## Related

`mine-2001-dbm` (link-only), the domain it extends.
