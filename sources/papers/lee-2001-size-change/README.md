# The Size-Change Principle for Program Termination

- **Authors:** Chin Soon Lee, Neil D. Jones, Amir M. Ben-Amram
- **Venue / year:** POPL 2001
- **DOI:** 10.1145/360204.360210
- **Canonical link:** https://doi.org/10.1145/360204.360210
- **Open-access URL:** http://www.ccs.neu.edu/home/pete/courses/Formal-methods/2008-Fall/readings/lee01sizechange.pdf
- **Host:** Northeastern University, a course's reading list (the conference paper, with the authors' affiliations)
- **License:** ACM © unknown–verify; none stated on the copy
- **Storage form:** PDF (its pages after the first are typeset in bitmap glyphs, so a text extraction holds only the first page)
- **Status:** stored
- **Fetched:** 2026-10-29
- **File:** `paper.pdf`
- **SHA-256:** `4a9b199763a970bb9f22ea37f2160652123ac9566c0a50c36182c955b3ba794c`

The checker's termination check (`compiler/checker/src/Core/Termination/SizeChange.idr`)
follows it: a call's size-change graph is the set of its arcs, each from an argument of the
caller to one of the callee, labelled strictly smaller or no larger, and the graphs of a
call sequence compose arc by arc.
