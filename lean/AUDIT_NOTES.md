# Formalization notes for the Cereceda paper

The [claim map](CLAIM_MAP.tsv) indexes all 139 Lean statements against the public short TeX of v5.66 (`cereceda_bipartite_short.tex`, SHA-256 `46a24a5072d8db1df16801c67b8464f60bb2a33928ba0638c1e7710bb37f5a5a`; frozen PDF MD5 `5feb5cdd0d3e7f1dfef4de19d3adf015`, 20 pages). The [generated audit](AUDIT.md) gives each statement’s axiom list and any explicit planar inputs. The [reading guide](WHAT_TO_READ.md) covers the two unconditional main results, the title deduction and the planar applications.

## Edition crosswalk

| Printed passage | Coverage |
|---|---|
| Abstract, comparison table and Figure 1 | `thm_1_2` gives the uniform bound 2n(n+1); `prop_1_3` supplies the worst-case quadratic lower bounds, including graphs of girth six. The earlier cubic estimate is cited from Bousquet and Heinrich, Theorem 1. The planar bipartite completion clause in the abstract, Section 1 and Figure 1(b) ("together with earlier results") maps to `intro_planar_bipartite_deduction` and `intro_planar_known_cases` (given the four inputs below); Section 1’s `k ≥ 2d + 1` remark maps to `intro_cereceda_range`, `intro_settles_d1` and `intro_only_k4_open`. |
| Section 2 cone reduction and Figure 2 | `def_2_1_cones`, `sec2_cone_outside_nbrs`, `sec2_cone_lists`, `lem_2_3_zero_full`, `lem_2_3_forest`, `lem_2_3_E_bound` and `lem_2_4` cover the cone reduction and non-zero-target tree height lift illustrated in Figure 2. |
| Lemma 3.2 and its proof | `lem_3_2` bounds the two greedy endpoint colours separately. In each colouring at least one of the three low colours is free. The available colour can depend on the colouring. |
| Lemma 3.5, Remark 3.9 and Figure 4 | `lem_3_5` gives the patterns on the two sides for vertices other than the sink. At the sink, `Instance.IsGreedy` fixes the two endpoint colours to x and g, with g = 0 in this lemma. `lem_3_6`, `prop_3_8` and `rem_3_9` cover the bipartition argument and triangle obstruction illustrated in Figure 4. |
| Example after Lemma 3.4 and Figure 3 | `sec3_example_two` gives the list-valid, proper dominating colouring and the legal sequence. With coordinates (u,s) the states are (0,1), (2,1), (2,0), (1,0). |
| Lower-bound families and Figure 5 | `sec4_Hgraph` at 7 proves planarity of the drawn H₇ (with 4-cycle `sec4_Hgraph_four_cycle`). `sec4_Jgraph` at 9 gives girth six, `sec4_J_from_H` describes the vertex splitting, and `lem_4_2`–`lem_4_4`, `lem_4_7`, `prop_4_1` and `prop_4_6` prove the height-function winding barrier illustrated in Figure 5(c). |
| Discussion | `cereceda_conjecture_on_class` uses the four-colour result and Cereceda’s large-palette theorem. `intro_planar_bipartite_deduction` additionally takes the planar inputs below. `rem_3_9` and `open_1_two_moves_fail` give the odd-cycle obstructions. The four open questions remain questions. |

## Assertions in v5.66 not formalized in Lean

Two running-text assertions outside formal theorem environments in v5.66 are not formalized as standalone Lean declarations:

| Printed assertion | Paper v5.66 | Status | Notes |
|---|---|---|---|
| Planar graph $H_\ell$ ($\ell \ge 2$) is semi-false (peeling $v_1, \dots, v_{\ell-2}$ to a $4$-vertex path) and lies in class (iii) | l. 837; Fig. 1(b) | not formalized | The general implication from semi-false to class (iii) is `intro_semiFalse_in_iii` (given Bonamy et al., Theorem 10); the peeling of $H_\ell$ itself has no Lean declaration. |
| Explicit endpoint colourings $\alpha, \beta$ and 13-move sequence (recolouring $u_3$ three times, others at most twice) for the 8-vertex example | l. 861 | not formalized | Attributed in text to the expanded version; the impossibility of any schedule using at most two moves per vertex is proved in Lean (`open_1_two_moves_fail`). |

Historical priority, illustrations of asymptotic growth and the bibliography are distinguished from theorem targets. The cited five-colour estimate for all planar graphs of girth at least six is attributed to Bartier et al., Theorem 1.7. The proof of the four-colour result for the bipartite subclass uses the degeneracy input in `open_2_planar_girth6`.

## 2. Published inputs

The four transparent propositions in `Cereceda.Cited` state results from the literature. Their proofs are explicit arguments of the ten deductions listed in the [reading guide](WHAT_TO_READ.md). The proof of the four-colour upper bound and the constructions providing the lower bounds use none of them.

| Proposition | Source and specialization |
|---|---|
| `Cer07Thm522` | Luis Cereceda, *Mixing Graph Colourings*, LSE doctoral thesis (2007), Theorem 5.22, p. 94. UNREFEREED doctoral thesis. For k ≥ 2d+1 and k ≥ 2 the recolouring diameter is quadratic. The constant may depend on the fixed d and k and applies to every eligible graph. [Thesis](https://etheses.lse.ac.uk/131/1/Cereceda_Mixing_graph_colourings.pdf) · [Formal proposition](Cereceda/Cited/Cer07.lean) |
| `BH22Thm1Quadratic` | Nicolas Bousquet and Marc Heinrich, *A polynomial version of Cereceda’s conjecture*, JCTB 155 (2022), 1–16, refereed, Theorem 1, first bullet. For 2k ≥ 3(d+1) the diameter is at most Cn². The source gives a uniform C, so it supplies the weaker per-(d,k) witness here. The planar application uses d = 3, k ≥ 6. [Authors’ paper](https://arxiv.org/pdf/1903.05619) · [Formal proposition](Cereceda/Cited/BH22.lean) |
| `BJLPP14Thm8` | Bonamy, Johnson, Lignos, Patel and Paulusma, *Journal of Combinatorial Optimization* 27 (2014), 132–143, refereed, Theorem 8. The proof needs the inclusion of chordal bipartite graphs in the semi-false class. The vertex type is finite and nonempty. [Article](https://doi.org/10.1007/s10878-012-9490-y) · [Formal proposition](Cereceda/Cited/BJLPP14.lean) |
| `BJLPP14Thm10` | Theorem 10 of the same article states that every semi-false graph is 2-colour-dense. The helpers treat the empty graph directly and take the published premise in the nonempty case. [Article](https://doi.org/10.1007/s10878-012-9490-y) · [Formal proposition](Cereceda/Cited/BJLPP14.lean) |

For the planar deductions, Bousquet–Heinrich Theorem 2 supplies a five-colour bound of 4n² as an additional explicit input. The class degeneracy assumptions derived on paper from Euler’s formula are also explicit. The axiom audit lists the three standard axioms separately from these inputs.

## 3. Trust surface (the definitions a reader must check)
`Cereceda/Defs/{Basic, Instance, Bipartite, LowerBound, Intro, Example8, Triangle, Classes, ColourDense, OAT,
Minor, Degeneracy}.lean`, and the definitions at the top of `Statements.lean` (`CerecedaConjecture`,
`CerecedaConjectureOn`, `CerecedaConjectureDegeneracy`; `cerecedaConjecture_iff_on` proves that Conjecture 1.1 is
`CerecedaConjectureOn` for every d ≥ 1 and all graphs).
Choices worth knowing:
- Graph minors (Defs/Minor.lean; Mathlib has none) are minor models: `IsMinorModel H G B` says the branch sets `B x` are
  nonempty, pairwise disjoint, each induces a connected subgraph of G, and G has an edge between `B x` and `B y` for every
  edge xy of H; this is the standard definition and the form Remark 4.8 (i) uses. `Jbranch` is the
  paper's four sets. Sanity tests (LB/JMinor.lean): K_m has a K_m minor model (`minorModel_complete_self`); K_3 and the
  4-cycle have no K_4 minor (`not_hasMinor_K4_of_K3`, `not_hasMinor_K4_of_cycle4`). "So its treewidth is at least 3"
  follows the paper: a minor model of K_m gives treewidth at least m − 1 (`treewidth_ge_of_minorModel`, with a Helly
  lemma for subtrees of a tree).
- `degeneracy` (Defs/Degeneracy.lean) is "the least d for which it is d-degenerate".
  `CerecedaConjectureDegeneracy` is Cereceda's form of Conjecture 1.1. The paper's sentence "The two forms are equivalent for
  graphs with at least one edge" is `conj_1_1_forms_equivalent` (both forms restricted to graphs with an
  edge); the Lean-only row `conj_1_1_forms_all_graphs` proves the equivalence for all graphs too (graphs without edges
  have diam R_k(G) ≤ n, proved directly).
- `diam R_k(G) ≤ B` is stated with Mathlib's `ediam` (⊤ when R_k(G) is disconnected), so an upper bound includes
  connectivity. Lower bounds use Mathlib's `diam` (0 when disconnected) together with a proof that R_4 is connected.
- "Planar" is proved as "has a straight-line drawing in the plane in which edges meet only at common ends"
  (`IsStraightLinePlanar`); this implies planarity under every usual definition. It is proved for H_ℓ.
- Class (iii), `IsColourDense` (Defs/ColourDense.lean), is the definition of [BJLPP14, Section 3], with the separator
  condition, which Remark 4.8 states.
- `IsSemiFalse` (Defs/Classes.lean) is the construction order of the semi-false graphs; `IsOAT` (Defs/OAT.lean) is
  built by the four operations of Remark 4.9 and is closed under isomorphism.
- `IsDegenerate` quantifies over nonempty vertex sets; `degenerate_iff_subgraph` proves it equals the paper's
  "every non-empty subgraph has a vertex of degree at most d".
- Greedy colourings, sequences and μ are predicates; their existence (and uniqueness where claimed) are separate proved
  claims. `Instance.IsGreedy` mentions only the sink, the out-neighbours and the lists, never the instance order; so
  Definition 2.2's "α and β depend only on the out-neighbours and the lists, not on the instance order" holds by the
  definition, and `def_2_2_greedy` proves that α and β exist and are unique.
- A class of instances in Lemma 2.5 (`InstanceClass`) is a predicate on skeletons (vertices, order, out-neighbours), so
  it is closed under changing the lists by construction. A move must change the colour.
- `grundyNumber`, `treewidth` and `mad` are defined by sSup / sInf; `grundyNumber_spec` proves the Grundy number is a
  true maximum.
- Section 4: Lean's `n` is the paper's ℓ; `Sum.inl i` is the paper's `v_{i+1}`.

## 4. Where a Lean proof differs from the paper's proof (the claim is the same)
Where the route differs, the paper's steps are rows of their own:
- Bipartite OAT graphs are semi-false (`intro_oat_semiFalse`): Lean passes bipartiteness down along subgraph maps; the
  paper's steps "every graph built along the way is an induced subgraph of the final graph" and "So the join is a
  complete bipartite graph" are `intro_oat_induced` and `intro_oat_join_completeBipartite`.
- The join of two edgeless graphs, K_{m,n}, is semi-false (`intro_completeBipartite_semiFalse`): Lean builds it directly
  by the semi-false operations; the paper's reason is "it is chordal bipartite and therefore semi-false" (Remark 4.9,
  with [BJLPP14, Thm. 8]), which Lean does not use here.
- Lemma 2.3 is proved along the paper's proof, step by step (`lem_2_3_K`, `lem_2_3_fGraph_eq`, `lem_2_3_F1`,
  `lem_2_3_F2`, `lem_2_3_heights`, `lem_2_3_height_extend`, `lem_2_3_outside`, `lem_2_3_offsets`, `lem_2_3_E_bound`,
  `lem_2_3_paper_route`), joined in `sec3_caseA_counts`. Two steps the Lean proof does not need are rows of their own:
  "F induces a forest" (`lem_2_3_forest`) and "the sink is the only vertex of T without a parent ... every vertex of T is
  reached from s through children" (`lem_2_3_tree_children`; the paper counts the edges of T, Lean follows a walk).
- The girth of J_ℓ is 6: Lean uses a proper 2-colouring (closed walks are even) and "two vertices of J_ℓ have at most one
  common neighbour"; the paper's steps are `sec4_J_cycle_meets_apex`, `sec4_J_apices_nonadj`, `sec4_J_one_apex_cycle`,
  `sec4_J_two_apex_cycle`.
- Open problem 1, the 8-vertex example (`open_1_two_moves_fail`): the paper cites its expanded version; Lean checks a
  certificate with a proof of its soundness in the same file (`Cereceda/Bip/Example8.lean`): the 382 states (colouring
  and move counts ≤ 2) reachable from α are closed under the allowed moves, and none has the colouring β
  (`decide +kernel`, no native code).
- Theorem 3.1 (`thm_3_1`) follows the paper: the case g ≠ 0 by Lemma 2.3 along its proof (`sec3_caseA_counts`), the case
  g = 0 by Lemma 3.4 with the greedy μ of Definition 3.7 and Proposition 3.8. Theorem 1.2 (`thm_1_2`) and the
  abstract's sketch (`abstract_steps`: n stages, each vertex recoloured at most twice per stage) both use it.
- The (d+1)-colouring of d-degenerate graphs: by induction on vertex sets (the paper only states it). Lemma 2.4 is
  proved for any graph with given heights (the tree hypothesis is kept, but not needed). Lemma 3.4: one general sweep
  lemma, applied twice.
- "Single-sink" (Definition 2.2) is the predicate `NoRoots`; `def_2_2_singleSink_iff` proves the two are the same.
- Lemma 3.5: the paper's proof treats the patterns (2,1) and (1,2) directly; the Lean proof (same
  induction along the instance order) excludes the other side by contradiction. The proof's claims "a leaver lies in
  S_1, a joiner other than s lies in S_0, a vertex with the pattern (2,1) lies in S_1, and a vertex with the pattern
  (1,2) lies in S_0" are the row `lem_3_5_equiv`.
- Lemma 3.6(b): the paper's proof uses only the sides of the two out-neighbours; the Lean proof splits on
  the side and the pattern of the vertex itself. The statement is the same (`lem_3_6`).
- Propositions 4.1 and 4.6, the case where no additional vertex moves: the paper applies Lemma 4.4 with q = 2ℓ − 4 and
  gets at least (ℓ−2)²/4 moves; Lean counts the full reversal of the height directly and gets at
  least (ℓ²−1)/4 moves, which is more. The other case follows the paper (Lemma 4.3, resp. 4.7, then Lemma 4.4 before the
  first and after the last move of an additional vertex).
- Hypotheses kept as in the paper but not needed by the Lean proofs: "single-sink" in Lemma 3.5; one plainness
  hypothesis in Lemma 4.2; the tree hypothesis of Lemma 2.4; "g = 0" in Lemmas 3.2 and 3.3 (Lean proves them without it).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
