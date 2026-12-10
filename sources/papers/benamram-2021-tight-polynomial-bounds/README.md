# Tight Polynomial Bounds for Loop Programs in Polynomial Space

- **Authors:** Amir M. Ben-Amram, Geoff W. Hamilton
- **Venue / year:** Logical Methods in Computer Science 17(4:7), 2021 (published 11 November 2021)
- **DOI:** 10.46298/lmcs-17(4:7)2021
- **Canonical link:** https://doi.org/10.46298/lmcs-17(4:7)2021
- **Open-access URL:** https://arxiv.org/abs/2010.02823 (v4, 10 November 2021); source fetched from https://arxiv.org/e-print/2010.02823v4
- **Host:** arXiv
- **License:** CC BY 4.0 (http://creativecommons.org/licenses/by/4.0/), as the arXiv listing states
- **Storage form:** TeX (the arXiv e-print, `e-print.tgz` of 145,560 bytes, SHA-256 `7fa6311c52145469685ad5c4f4d14af4d60b79b8d90072464f8823866c563bd1`, unpacked with `tar xzf`; it held no generated files, and `main.bbl` is kept beside its `.bib` files as shipped)
- **Status:** stored
- **Fetched:** 2026-11-06

The growth check's sum of heights (W4) follows its account of the core language of Ben-Amram,
Jones and Kristiansen (CiE 2008, `benamram-2008-linear-polynomial-exponential`, link-only).
That language has assignments `X := Y`, `X := Y + Z` and `X := Y * Z` under bounded loops and
non-deterministic choice (`intro.tex`, §2.2, Figure 1). Whether its computed values are
polynomially bounded is decided from data flow alone (BJK08, recalled in `intro.tex` §5,
"Algorithmic ideas"), and the case that matters here is the one given there: a loop body setting
`x1' = 2 x1`, which depends on `x1` twice, grows exponentially, where `x1' = x1 + x2` grows
polynomially. `main-algorithm.tex` §6 states it as the closure algorithm's premise: a
polynomially bounded self-dependent variable is linearly self-dependent (`x_i + q`, `q` free of
`x_i`), every loop transition then doubling-free (Definition `def:dublin-free`), and any other
self-dependence grows exponentially on iteration. The growth graph's rings iterate
without bound, so for the check any increase per round is unbounded. A sum inside a component
with two summands from that component is the doubling case. A sum with one summand from the
component and the rest outside it adds a constant per round, and so reads as a single-source
arc whose gain is that constant.

## File manifest

- `00README.XXX`: 8 bytes, SHA-256 `33fd7b05a660a0ac5e8a4fc73afbab3411c8e2a1002b80a46764f82ffdc292eb`
- `appendix.tex`: 22723 bytes, SHA-256 `711717569eb816ca6da10036815839a6182da81478d0429fb6c419f1d2e93006`
- `complexity-lb.tex`: 7950 bytes, SHA-256 `22dcdc3d24e060c94ea568443f451157ad9f59f58cead7ca00ed76c69a98b256`
- `ev-multivariate.tex`: 16644 bytes, SHA-256 `68f3804be66fe5404e29783f4d36a42f39eb932f51be465c3a38fac03c5b41df`
- `fig-multipath.tex`: 1204 bytes, SHA-256 `eeb640c3e492ed0517e17d7248142ef5cd76f209615f527419604fbd69402178`
- `fig-polytope.tex`: 2720 bytes, SHA-256 `4510519f217ee9c505bb49c3be95ba620c6dccb17e8f18aef57ab06fdc25369c`
- `final-matters.tex`: 2049 bytes, SHA-256 `341d0a3f587d9e3d37942d9f3805323400b0df7463eed20cf2750fcb97b86de4`
- `icc.bib`: 67799 bytes, SHA-256 `1daec9d7e2b9ec7117e007c8b08600e675345949829482b858c08540729bb39d`
- `integer-loops.bib`: 61402 bytes, SHA-256 `876185eed0539431bcb6f348871ee2884a1b0ef5c5a3ca64cd32e37cf91f5f90`
- `intro.tex`: 46536 bytes, SHA-256 `e3b27f1cfcbac1a8e451896a3a9af1673deccdf32218f304239196efdf0820ee`
- `LMCS-logo.mf`: 1533 bytes, SHA-256 `dace1b0988cbdcefc4c8925fe9f391557936cc6a1cb2e657705b60016a5fbf20`
- `LMCS-logo.tfm`: 264 bytes, SHA-256 `82f00d6f590c7abceb1434f437ab1a253b5ff949c4a18200ad70618ed33ad2ac`
- `lmcs.cls`: 25685 bytes, SHA-256 `157f1e813de7e5a1332e3d9b440a451940e50ebbd88331d0c4713fee318e4e51`
- `main-algorithm.tex`: 47374 bytes, SHA-256 `289467cbb734ad541ea0af575657a7aa9efaa3da25b071ccee61110cf689d17a`
- `main.bbl`: 7777 bytes, SHA-256 `e9a080bbb1ef8bf161d34daefd5234f3f194d3d75de3fdb45743cc87f3d869cd`
- `main.tex`: 9636 bytes, SHA-256 `3bacd0a0203639a3f7ffd1a3899da9601321bf3403c5160b66a720b7faf46516`
- `maxdegree.tex`: 9403 bytes, SHA-256 `ffae0201565fdb6e29d425ad6341037eef7ea5617da241f9b6a84ddc208fb7ee`
- `multivariate.tex`: 15162 bytes, SHA-256 `739a8bf5c8c03813ca2a7baa62639840f31ec9bede7d870fa7428a8973d46fd0`
- `proof.tex`: 21481 bytes, SHA-256 `ea80a2824961e680b9658cba9a05fa9f8575b1adea498f55041fd47065f73bd6`
- `related-work.tex`: 3329 bytes, SHA-256 `3bb9718fbc90ee95b81df273638fc5025aebce1abb57ba6cd80cca413db55a15`
- `removed-example.tex`: 1434 bytes, SHA-256 `0e7f32fe6b2a60bd3feaf762bad957e8622126ed8d858595da7997e0428f3b35`
- `resets.tex`: 5652 bytes, SHA-256 `a62ce53f3b8d4dd59ef11a0735b3fde98936115a2419c3840092e9de96986025`
- `sct.bib`: 90048 bytes, SHA-256 `a98423a9185184f46434abf61b24e63f2882bf0835425b5f8ef3ccbbddea7a92`
