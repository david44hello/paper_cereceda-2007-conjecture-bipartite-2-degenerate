# Reading the formal proof

**Theorem 1.2.** For any finite bipartite graph of degeneracy at most two, the graph of its proper four-colourings is connected and has diameter at most 2n(n+1). Each move changes the colour of one vertex. The Lean theorem `Cereceda.thm_1_2` gives connectivity and the bound on extended diameter. [Statements](Cereceda/Paper/Statements.lean) · [Bipartite recolouring proof](Cereceda/Bip/MainV40.lean)

**Proposition 1.3.** For every n ≥ 7 there is a planar bipartite graph of degeneracy two on n vertices with diameter at least (n−7)²/8. For every n ≥ 33 there is a bipartite graph of degeneracy two and girth six on n vertices with diameter at least (n−33)²/128. These are worst-case lower bounds. The declaration `Cereceda.prop_1_3` uses explicit graph families, proves connectivity of their four-colouring graphs and constructs a straight-line planar drawing for the first family. [Statements](Cereceda/Paper/Statements.lean) · [Lower bounds](Cereceda/LB/LowerBounds.lean) · [Planar drawing](Cereceda/LB/Planar.lean)

## What is assumed

The two numbered results above use only `propext`, `Classical.choice` and `Quot.sound`. Other deductions have the following sources and inputs.

| Claim | Given result |
|---|---|
| The title claim across all admissible palette sizes | The four-colour case is Theorem 1.2. Cereceda’s thesis, Theorem 5.22, supplies the quadratic bound for sufficiently many colours (k ≥ 2d+1), including k ≥ 5 for d = 2. See `cereceda_bipartite_two_degenerate_all_k` and `cereceda_conjecture_on_class`. [Cited statement](Cereceda/Cited/Cer07.lean) |
| Planar bipartite deductions | `intro_planar_bipartite_deduction` and `intro_planar_known_cases` take a class predicate, its bipartiteness and degeneracy bound of three, and the five-colour estimate of Bousquet and Heinrich (Theorem 2). The proof also uses Cereceda’s large-palette theorem and the quadratic clause of Bousquet and Heinrich’s Theorem 1. Euler’s degeneracy argument and their planar five-colour theorem enter as hypotheses. [Statements](Cereceda/Paper/Statements.lean) · [Cited quadratic clause](Cereceda/Cited/BH22.lean) |
| Planar bipartite graphs of girth at least six | `open_2_planar_girth6` takes the degeneracy bound of two for the graph class as a hypothesis and applies the four-colour theorem. [Statements](Cereceda/Paper/Statements.lean) |
| Semi-false, chordal bipartite and related classes in Remark 4.9 | The formalization cites Bonamy, Johnson, Lignos, Patel and Paulusma, Theorems 8 and 10, for the inclusion of chordal bipartite graphs in the semi-false class and the colour-density property. [Cited statements](Cereceda/Cited/BJLPP14.lean) |

The four literature propositions are defined in Lean. Each conditional theorem explicitly takes a proof of just the propositions used in its deduction. The following table identifies all ten such public statements.

| Literature premise | Statements taking the premise |
|---|---|
| BJLPP Theorem 10 | `intro_semiFalse_in_iii`, `intro_oat_in_iii` |
| BJLPP Theorems 8 and 10 | `intro_dh_in_iii` |
| Cereceda Theorem 5.22 | `intro_settles_d1`, `intro_only_k4_open`, `open_1_reduction_all_k`, `cereceda_bipartite_two_degenerate_all_k`, `cereceda_conjecture_on_class` |
| Cereceda Theorem 5.22 and Bousquet–Heinrich Theorem 1 (quadratic clause) | `intro_planar_bipartite_deduction`, `intro_planar_known_cases` |

The last two also take the planar class and five-colour hypotheses in the table above. The eleventh conditional paper row, `open_2_planar_girth6`, takes only its existing degeneracy input. The four definitions, exact publications and restrictions on their use are in the [source notes](AUDIT_NOTES.md).

## From the figures to the proofs

Figure 1 and the comparison table give a universal upper bound and a lower bound attained in order of growth by examples. The older cubic universal upper bound is attributed to Bousquet and Heinrich. Theorem 1.2 and Proposition 1.3 supply the new bounds; the planar bipartite completion shown in Panel (b) rests on the four explicit inputs in `intro_planar_bipartite_deduction` and `intro_planar_known_cases`.

Figure 2 illustrates the Section 2 cone extraction and non-zero-target tree height lift proved in `def_2_1_cones`, `lem_2_3_zero_full`, `lem_2_3_forest`, `lem_2_3_E_bound`, and `lem_2_4`.

In Figure 3 the ordered pair lists the vertex u before the sink s. Lean indexes s by 0 and u by 1. The declaration `sec3_example_two` gives the endpoint colours, a proper list-colouring dominating both endpoints, and the legal move sequence u→2, s→0, u→1. Thus the four displayed states are (0,1), (2,1), (2,0), (1,0). [Instance](Cereceda/Defs/Example2.lean) · [Worked example](Cereceda/Bip/TextCounts.lean)

Figure 4 illustrates the bipartition argument (`lem_3_5`, `lem_3_6`, `prop_3_8`) and the non-bipartite triangle obstruction (`rem_3_9`).

In Figure 5 the drawing of H₇ illustrates `sec4_Hgraph`, including its planar embedding (and 4-cycle `sec4_Hgraph_four_cycle`). The four auxiliary vertices and the girth of J₉ are covered by `sec4_J_from_H` and `sec4_Jgraph`, and the height-function winding barrier in Panel (c) is proved in `lem_4_2`–`lem_4_4`, `lem_4_7`, `prop_4_1`, and `prop_4_6`. [Graph families](Cereceda/Defs/LowerBound.lean) · [Girth proof](Cereceda/LB/GirthJ.lean)

## Reproducing the checks

The [reader](README.md) builds the pinned project, checks its proof sources, regenerates the axiom audit and compares the exposed theorem types with their proof declarations. The [audit](AUDIT.md) identifies all 139 public statements, and the [edition map](CLAIM_MAP.tsv) locates the 137 formalized paper rows in v5.66; two additional rows concern the Lean formulations. Eleven paper rows take explicit literature or planar inputs, and the other 126 paper rows use standard axioms alone. Two further running-text assertions in v5.66 outside formal environments ($H_\ell$ semi-false / in class (iii), and the explicit 13-move sequence for the 8-vertex example) are recorded as `not formalized` in [Notes on proof methods](AUDIT_NOTES.md).

The [comparator](../comparator/README.md) builds a separate challenge from definitions and cited statements. The 139 public targets are checked against the solution. Three private challenge helpers also have placeholder bodies. Both comparator configurations allow only the three standard axioms. The full target list includes the ten deductions that take named literature hypotheses. The audit reads those hypotheses from the elaborated theorem binders and shows them next to the actual axiom dependencies. The paranoid comparison requests additional checks from the paranoid Lean kernel, lean4lean, nanoda, con-leche and con-ron.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
