# The Cereceda (2007) conjecture holds for bipartite 2-degenerate graphs

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v7  
**Permanent record:** https://mathpreprints.org/DHNZB.NZUKM  
**Preprint (Zenodo, v7):** https://doi.org/10.5281/zenodo.25551190  
**Hexagon Math:** https://hexagonmath.org/2611.00260  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.23731059  
**Expanded Version (with further results):** https://hexagonmath.org/2611.00520 (https://doi.org/10.5281/zenodo.23603237)  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/main/timestamps

## Summary

For a graph G and a positive integer k, the k-recolouring graph R_k(G) has the proper k-colourings of G as vertices, two of them adjacent when they differ at exactly one vertex. The Cereceda (2007) conjecture states that for fixed d and k >= d + 2, the diameter of R_k(G) is O(n^2) for every d-degenerate graph G on n vertices. We prove that the diameter of R_4(G) is at most 2n(n + 1) for every bipartite 2-degenerate graph G on n vertices, settling the conjecture for this class and, together with earlier results, completing it for all planar bipartite graphs. We also show that the order n^2 cannot be improved for this class, even at girth 6.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/v5.66/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000142` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000142&version=1 registers 2 selected statements, covering Theorem 1.2 and both lower bounds in Proposition 1.3, on tag https://github.com/david44hello/paper_cereceda-2007-conjecture-bipartite-2-degenerate/tree/v5.46/lean ). 128 of 139 checked statements are proved unconditionally (Theorem 1.2, both lower bounds in Proposition 1.3, the supporting lemmas, propositions, remarks, and worked examples of Sections 2–4, and two Lean-only formulation equivalences), and 11 (the larger-palette extensions, planar bipartite deductions, and Remark 4.9 subclass inclusions) are proved from Cereceda's Theorem 5.22, Bousquet and Heinrich's Theorems 1 and 2, Theorems 8 and 10 of Bonamy, Johnson, Lignos, Patel, and Paulusma, and Euler's degeneracy bound for planar bipartite graphs, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Two running-text assertions (the semi-false class membership of H_l and the 13-move sequence for the 8-vertex example), open Conjecture 1.1, and the companion expanded paper are not formalized in Lean.

## Contents

- `paper/Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7.pdf` — Focused preprint (v7, 20 pages; mathematics unchanged from v5.66).
- `paper/Goel_Cereceda_2007_conjecture_bipartite_2-degenerate_v7.tex` and `paper/figures/` — Complete LaTeX source and TikZ figures.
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
- **`v7`** — [`timestamps/v7/TIMESTAMP_PROOF.md`](timestamps/v7/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v7/SHA256SUMS.txt`](timestamps/v7/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:10:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
