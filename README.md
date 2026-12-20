# The Cereceda (2007) conjecture holds for bipartite 2-degenerate graphs

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version (Focused Preprint):** v6 (December 20, 2026; Lean wording standardized, mathematics and cited `v5.66` proof unchanged; `lean/` and `comparator/` unchanged from `v5.66`)  
**First Version:** October 23, 2026 (v4.24, October 30, 2026, 23:07 UTC; v5.44, November 26, 2026, 13:03 UTC; v5.64, December 1, 2026, 21:49 UTC; v5.66, December 2, 2026, 03:57 UTC)  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.23731059](https://doi.org/10.5281/zenodo.23731059)  
**Preprint (Zenodo, v6):** [https://doi.org/10.5281/zenodo.25463702](https://doi.org/10.5281/zenodo.25463702)  
**Prior Zenodo Editions:** [v5.66](https://doi.org/10.5281/zenodo.24737253) · [v5.64](https://doi.org/10.5281/zenodo.24731490) · [v5.44](https://doi.org/10.5281/zenodo.24561111) · [v4.24](https://doi.org/10.5281/zenodo.23731060)  
**Expanded Version (with further results):** [https://hexagonmath.org/2611.00520](https://hexagonmath.org/2611.00520) ([https://doi.org/10.5281/zenodo.23603237](https://doi.org/10.5281/zenodo.23603237))  
**Lean 4 Formalization (tag `v5.66`, 139 checked targets):** [https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/v5.66/lean](https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/v5.66/lean)  
**Palomar Registration (the two main results on tag `v5.46`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000142&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000142&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/main/timestamps](https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/main/timestamps)

## Summary

For a graph G and a positive integer k, the k-recolouring graph R_k(G) has the proper k-colourings of G as vertices, two of them adjacent when they differ at exactly one vertex. The Cereceda (2007) conjecture states that for fixed d and k >= d + 2, the diameter of R_k(G) is O(n^2) for every d-degenerate graph G on n vertices. We prove that the diameter of R_4(G) is at most 2n(n + 1) for every bipartite 2-degenerate graph G on n vertices, settling the conjecture for this class and, together with earlier results, completing it for all planar bipartite graphs. We also show that the order n^2 cannot be improved for this class, even at girth 6.

## Lean 4 Formalization

The main results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at [PALOMAR-2026-11-29-000142 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000142&version=1) for the two main results.

- **Lean source (tag `v5.66`):** [tree/v5.66/lean](https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/v5.66/lean)
- **Scope details:** Theorem 1.2 and both lower bounds in Proposition 1.3 are unconditional and are registered on tag `v5.46`. The standalone `lake comparator` comparison on tag `v5.66` covers 137 paper statements and two auxiliary results; eleven paper statements use explicit inputs: the extension to larger palettes uses Cereceda's Theorem 5.22, and the planar bipartite deduction also uses the degeneracy bound from Euler's formula and Theorems 1 and 2 of Bousquet and Heinrich.

## Contents

- `paper/Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v6.pdf` — Focused preprint (v6, 20 pages; mathematics unchanged from v5.66).
- `paper/Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v6.tex` and `paper/figures/` — Complete LaTeX source and TikZ figures.
- `lean/` — Lean 4 formalization (unchanged from tag `v5.66`; see `lean/README.md` for details and verification instructions).
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (unchanged from tag `v5.66`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](timestamps/v6/SHA256SUMS.txt) (107 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 21:22:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980983** (`2026-12-20 21:32:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
