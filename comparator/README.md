# Comparing the statements with the proofs

The challenge restates the public theorems of `Cereceda.Paper.Statements`. It imports the graph definitions and the four propositions used as explicit literature premises. It gives no proofs of its own. The solution is the library rooted at `Cereceda`. The full roster and the three allowed standard axioms are in [comparator.json](comparator.json). An empty `definition_names` list requires comparison of the bodies of definitions used by the statements.

On Linux, install elan, Git, Python 3, ripgrep and bubblewrap. From the repository root run:

```sh
bash comparator/check.sh
```

For just Theorem 1.2 and Proposition 1.3, run `bash comparator/check.sh --headlines`. Its [configuration](comparator-headlines.json) uses the same modules, proof sources and three permitted axioms. The 139-target configuration also checks the ten conditional statements with their explicit literature proof parameters.

The script checks the challenge roster, stages the committed source in a temporary directory, fetches the pinned Mathlib cache and runs Lake’s standard comparison followed by its paranoid comparison. Each successful comparison ends with `Your solution is okay!`. The statement-by-statement axiom audit is produced separately by the [proof reader](../lean/README.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
