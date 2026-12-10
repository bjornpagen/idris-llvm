# Secrets of the Glasgow Haskell Compiler inliner

- **Authors:** Simon Peyton Jones, Simon Marlow
- **Venue / year:** Journal of Functional Programming 12(4–5), pp. 393–434, July 2002
- **Canonical link:** https://doi.org/10.1017/S0956796802004331
- **License:** CUP © (Crossref points to Cambridge Core's terms,
  `https://www.cambridge.org/core/terms`); the authors' copy states none, so it carries no
  grant to redistribute
- **Thread(s):** cross-cutting (the stock Idris's inliner, upstream/127)
- **Storage form:** none: the authors' copy was fetched and read, and is linked, not stored,
  since this repository is public and it grants no redistribution
- **Status:** link-only

## Abstract

Higher-order languages such as Haskell encourage the programmer to build abstractions by
composing functions. A good compiler must inline many of these calls to recover an efficiently
executable program. In principle, inlining is dead simple: just replace the call of a function by
an instance of its body. But any compiler-writer will tell you that inlining is a black art, full
of delicate compromises that work together to give good performance without unnecessary code
bloat. The purpose of this paper is, therefore, to articulate the key lessons we learned from a
full-scale "production" inliner, the one used in the Glasgow Haskell compiler. We focus mainly on
the algorithmic aspects, but we also provide some indicative measurements to substantiate the
importance of various aspects of the inliner.

## The copy, to fetch again and check

| Copy | URL | Bytes | SHA-256 |
| --- | --- | --- | --- |
| the authors' copy, 10 pages (the journal's version has 42) | https://www.microsoft.com/en-us/research/wp-content/uploads/2002/07/inline.pdf | 274,754 | `1aa0cd530e4ca6c220782b8b5fc603b95e1004cc0a25eef6f946adb1918211a5` |

## Provenance

Fetched 2026-10-29 from Microsoft Research, HTTP 200 `application/pdf`. Title, authors and
abstract read from the copy's text layer; venue, pages and licence from Crossref
(`api.crossref.org/works/10.1017/S0956796802004331`).

## Why it is here

The stock Idris's inliner copied an argument to every use; upstream/127 binds a value used more
than once by a `let` and substitutes only what occurs once or is trivial, the rule of §2.3 (work
duplication), §5.2 (the occurrence analyser's `OnceSafe`) and §6 (pre-inline-unconditionally in
the three-phase strategy).
