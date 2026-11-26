# The Cereceda (2007) conjecture holds for bipartite 2-degenerate graphs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate).

Theorem 1.2 proves that any two proper four-colourings of a bipartite 2-degenerate graph on n vertices can be joined in at most 2n(n+1) single-vertex recolourings. Proposition 1.3 gives two families showing that quadratic growth is attainable, including a family of girth six. Both proofs use only Lean’s three standard axioms. The title’s conclusion for the other palette sizes takes Cereceda’s published large-palette theorem as an explicit hypothesis. The planar deductions also take their applicable graph-class and literature hypotheses. The [reading guide](WHAT_TO_READ.md) identifies the statements, hypotheses and proofs, including the three moves in the worked example.

## How to verify

On Linux, install Git, Python 3, ripgrep and [elan](https://lean-lang.org/install/). From a checkout of the paper’s tag, run:

```sh
cd lean && ./check.sh
```

The last lines are:

```text
stmt_diff: 96 pairs, 0 not allowed
PASS: project builds; source policy passes; audit OPEN 0 / VIOLATION 0; all statement-pair differences are documented.
```

The [comparator instructions](../comparator/README.md) give commands for all 139 statements and for the two results named in the paper’s footnote.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
