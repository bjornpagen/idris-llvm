# Implementation Strategies for Mutable Value Semantics

- **Authors:** Dimitri Racordon, Denys Shabalin, Daniel Zheng, Dave Abrahams, Brennan Saeta.
- **Venue:** Journal of Object Technology 21(2), 2022, pp. 2:1-11.
- **DOI:** 10.5381/jot.2022.21.2.a2 (https://doi.org/10.5381/jot.2022.21.2.a2).
- **Source:** the journal's PDF, https://www.jot.fm/issues/issue_2022_02/article2.pdf,
  fetched 2026-11-04 (HTTP 200).
- **Licence:** CC BY 4.0 ("Licensed under Attribution 4.0 International (CC BY 4.0)", on
  the article's first page).
- **Status:** stored; identifier resolved (the journal's own listing).
- **Threads:** moves (proposal 0026, `proposals/0026-move.md`); Hylo (formerly Val) and
  Swiftlet, mutable value semantics.

**Why it is here.** Swiftlet's type system admits two `inout` paths into one array only
where it can prove the indices apart (§3, p. 5): "the expression `swap(&x[0], &x[1])` is
well-typed, but `swap(&x[f(0)], &x[1])` is not", since `f(0)` "could be evaluated as any
value, including 1". It is the one design in the library that moves out of two indexed
slots of one array without a swap primitive, and it pays for it with a static proof that
the indices differ.

## File manifest

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `paper.pdf` | 614889 | `d461d0f2d5eaf9753b25233ead1f1963052b1d53ac8be1e828c9dce046899261` |
