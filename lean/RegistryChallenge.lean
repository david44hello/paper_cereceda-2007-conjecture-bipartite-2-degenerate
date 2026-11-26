-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

module

public import Mathlib

@[expose] public section

/-!
# Four-colour recolouring of bipartite graphs of degeneracy at most two
For every finite bipartite graph of degeneracy at most two on n vertices, its proper four-colourings form a connected graph under single-vertex recolouring, with diameter at most 2n(n+1). The quadratic order is sharp. For every n ≥ 7 there is a planar bipartite example with diameter at least (n−7)²/8. For every n ≥ 33 there is a bipartite example of girth six with diameter at least (n−33)²/128. Both families have degeneracy exactly two.
-/

namespace Cereceda
open Finset

section Graph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The `k`-recolouring graph `R_k(G)` (paper, Section 1): its vertices are the proper `k`-colourings of `G`
(Mathlib's `G.Coloring (Fin k)`); two colourings are adjacent if they differ at exactly one vertex. -/
def recolGraph (G : SimpleGraph V) (k : ℕ) : SimpleGraph (G.Coloring (Fin k)) where
  Adj c c' := ∃ v, c v ≠ c' v ∧ ∀ w, w ≠ v → c w = c' w
  symm := ⟨fun _ _ ⟨v, hv, hw⟩ => ⟨v, hv.symm, fun w hwv => (hw w hwv).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hv, _⟩ => hv rfl⟩

/-- `G` is `d`-degenerate (paper: "each of its non-empty subgraphs has a vertex of degree at most `d`"),
stated for the
induced subgraph on every nonempty vertex set `s`: some `v ∈ s` has at most `d` neighbours in `s`.
(`Statements.degenerate_iff_subgraph` proves that this equals the form for every non-empty subgraph.) -/
def IsDegenerate (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (s.filter (G.Adj v)).card ≤ d

end Graph

/-- `G` has a straight-line drawing in the plane: injective points, no vertex inside an edge it is not an end of,
and two different edges meet only in a common end. This implies planarity under every usual definition; it is the
form in which we prove "planar" (paper Proposition 1.3, Section 4). -/
def IsStraightLinePlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, Function.Injective p ∧
    (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
    (∀ u v u' v', G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
      segment ℝ (p u) (p v) ∩ segment ℝ (p u') (p v') ⊆ p '' ({u, v} ∩ {u', v'}))

/-- Any two proper four-colourings are joined by at most 2n(n+1) single-vertex recolourings. -/
theorem thm_1_2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hdeg : IsDegenerate G 2) :
    (recolGraph G 4).Connected ∧
      (recolGraph G 4).ediam ≤ ((2 * Fintype.card V * (Fintype.card V + 1) : ℕ) : ℕ∞) := by sorry

/-- Two bipartite graph families of degeneracy exactly two give quadratic lower bounds for the four-colour diameter. -/
theorem prop_1_3 :
    (∀ n : ℕ, 7 ≤ n → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsBipartite ∧ IsStraightLinePlanar G ∧ IsDegenerate G 2 ∧ ¬ IsDegenerate G 1 ∧
        (recolGraph G 4).Connected ∧ ((n : ℝ) - 7) ^ 2 / 8 ≤ ((recolGraph G 4).diam : ℝ)) ∧
    (∀ n : ℕ, 33 ≤ n → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsBipartite ∧ IsDegenerate G 2 ∧ ¬ IsDegenerate G 1 ∧ G.egirth = 6 ∧
        (recolGraph G 4).Connected ∧ ((n : ℝ) - 33) ^ 2 / 128 ≤ ((recolGraph G 4).diam : ℝ)) := by sorry

end Cereceda
