module

/- Independent statements for comparison. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
public import Cereceda.Defs.Basic
public import Cereceda.Defs.Instance
public import Cereceda.Defs.Bipartite
public import Cereceda.Defs.LowerBound
public import Cereceda.Defs.Intro
public import Cereceda.Cited.Cer07
public import Cereceda.Defs.Example8
public import Cereceda.Defs.Triangle
public import Cereceda.Defs.Classes
public import Cereceda.Defs.ColourDense
public import Cereceda.Defs.OAT
public import Cereceda.Cited.BJLPP14
public import Cereceda.Cited.BH22
public import Cereceda.Defs.Minor
public import Cereceda.Defs.Degeneracy
public import Cereceda.Defs.PathClique
public import Cereceda.Defs.Example2

@[expose] public section

namespace Cereceda

open Finset

def CerecedaConjecture : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, d + 2 ≤ k → ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsDegenerate G d → (recolGraph G k).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞)

def CerecedaConjectureOn (Cls : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop)
    (d : ℕ) : Prop :=
  ∀ k : ℕ, d + 2 ≤ k → ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], Cls V G → IsDegenerate G d → (recolGraph G k).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞)

def AllGraphs (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := True

def BipTwoDegenerate (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsBipartite ∧ IsDegenerate G 2

theorem cerecedaConjecture_iff_on : CerecedaConjecture ↔ ∀ d : ℕ, 1 ≤ d → CerecedaConjectureOn AllGraphs d :=
  sorry

theorem degeneracy_spec {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsDegenerate G (degeneracy G) ∧ ∀ d, IsDegenerate G d → degeneracy G ≤ d :=
  sorry

theorem conj_1_1_degeneracy_between {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (he : ∃ u v, G.Adj u v) (h : IsDegenerate G d) : 1 ≤ degeneracy G ∧ degeneracy G ≤ d :=
  sorry

theorem conj_1_1_forms_equivalent :
    (∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, d + 2 ≤ k → ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∃ u v, G.Adj u v) → IsDegenerate G d →
        (recolGraph G k).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞)) ↔
    (∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, d + 2 ≤ k → ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∃ u v, G.Adj u v) → degeneracy G = d →
        (recolGraph G k).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞)) :=
  sorry

def CerecedaConjectureDegeneracy : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, d + 2 ≤ k → ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], degeneracy G = d → (recolGraph G k).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞)

theorem conj_1_1_forms_all_graphs : CerecedaConjecture ↔ CerecedaConjectureDegeneracy :=
  sorry

theorem intro_degenerate_colorable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hd : IsDegenerate G d) : G.Colorable (d + 1) :=
  sorry

theorem intro_complete_disconnected (d : ℕ) (hd : 1 ≤ d) :
    IsDegenerate (⊤ : SimpleGraph (Fin (d + 1))) d ∧
      ¬ (recolGraph (⊤ : SimpleGraph (Fin (d + 1))) (d + 1)).Connected :=
  sorry

theorem intro_subdivision {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (subdivision G).IsBipartite ∧ IsDegenerate (subdivision G) 2 ∧ grundyNumber (subdivision G) ≤ 3 :=
  sorry

theorem intro_connected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ)
    (hk : d + 2 ≤ k) (hd : IsDegenerate G d) : (recolGraph G k).Connected :=
  sorry

theorem intro_dh_chordal_bipartite {V : Type} (G : SimpleGraph V) (hbip : G.IsBipartite)
    (hdh : IsDistanceHereditary G) : IsChordalBipartite G :=
  sorry

theorem intro_low_degree_recolour {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] (hd : IsDegenerate G 2) :
    (∃ v, G.degree v ≤ 2) ∧ ∀ (c : G.Coloring (Fin 4)) (v : V), G.degree v ≤ 2 →
      ∃ c' : G.Coloring (Fin 4), (recolGraph G 4).Adj c c' ∧ ∀ w, w ≠ v → c' w = c w :=
  sorry

theorem intro_grundy_bound_bipartite {V : Type} [Fintype V] (G : SimpleGraph V) (hbip : G.IsBipartite) :
    4 * G.chromaticNumber * (Fintype.card V : ℕ∞) ≤ 8 * (Fintype.card V : ℕ∞) :=
  sorry

theorem colourDense_two_three {V : Type} (G : SimpleGraph V) : IsColourDense 2 G → IsColourDense 3 G :=
  sorry

theorem intro_semiFalse_in_iii (h10 : Cited.BJLPP14Thm10) {V : Type} [Fintype V] (G : SimpleGraph V) (h : IsSemiFalse G) : IsColourDense 3 G :=
  sorry

theorem intro_dh_four_colours {V : Type} (G : SimpleGraph V) (h : G.chromaticNumber ≤ 3) :
    G.chromaticNumber + 1 ≤ 4 :=
  sorry

theorem intro_dh_in_iii (h8 : Cited.BJLPP14Thm8) (h10 : Cited.BJLPP14Thm10) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hbip : G.IsBipartite)
    (hdh : IsDistanceHereditary G) : IsColourDense 3 G :=
  sorry

theorem intro_completeBipartite_semiFalse (m n : ℕ) : IsSemiFalse (completeBipartiteGraph (Fin m) (Fin n)) :=
  sorry

theorem intro_union_semiFalse {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) : IsSemiFalse G → IsSemiFalse H → IsSemiFalse (G ⊕g H) :=
  sorry

theorem intro_addVertex_semiFalse {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) (S : Set V)
    (hS : S ⊆ G.neighborSet v) : IsSemiFalse G → IsSemiFalse (addVertex G S) :=
  sorry

theorem intro_oat_semiFalse {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsOAT G)
    (hbip : G.IsBipartite) : IsSemiFalse G :=
  sorry

theorem intro_oat_induced {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V) (v : V) (k : ℕ) :
    Nonempty (G ↪g G ⊕g H) ∧ Nonempty (H ↪g G ⊕g H) ∧ Nonempty (G ↪g joinGraph G H) ∧
      Nonempty (H ↪g joinGraph G H) ∧ Nonempty (G ↪g addVertex G S) ∧ Nonempty (G ↪g attachClique G v k) :=
  sorry

theorem intro_oat_join_completeBipartite (V W : Type) :
    joinGraph (⊥ : SimpleGraph V) (⊥ : SimpleGraph W) = completeBipartiteGraph V W :=
  sorry

theorem rem_4_9_Kmn_chordal (m n : ℕ) : IsChordalBipartite (completeBipartiteGraph (Fin m) (Fin n)) :=
  sorry

theorem rem_4_9_bipartite_down {V W : Type} (G : SimpleGraph V) (K : SimpleGraph W) (φ : G ↪g K)
    (hK : K.IsBipartite) : G.IsBipartite :=
  sorry

theorem intro_oat_in_iii (h10 : Cited.BJLPP14Thm10) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsOAT G)
    (hbip : G.IsBipartite) : IsColourDense 3 G :=
  sorry

theorem intro_fans (n : ℕ) (hn : 2 ≤ n) :
    IsDegenerate (pathApex n 1 (fun _ => 0)) 2 ∧ ¬ (pathApex n 1 (fun _ => 0)).IsBipartite :=
  sorry

theorem intro_path_clique : (∀ n d : ℕ, 1 ≤ d → IsDegenerate (pathClique n (d - 1)) d) ∧
    ∀ n : ℕ, pathClique n 1 = pathApex n 1 (fun _ => 0) :=
  sorry

theorem grundyNumber_spec {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ (ρ : V ≃ Fin (Fintype.card V)) (c : V → ℕ), IsGreedyRel G ρ c ∧ (univ.image c).card = grundyNumber G) ∧
    ∀ (ρ : V ≃ Fin (Fintype.card V)) (c : V → ℕ), IsGreedyRel G ρ c → (univ.image c).card ≤ grundyNumber G :=
  sorry

theorem intro_cereceda_range :
    (∀ k : ℕ, 1 + 2 ≤ k → 2 * 1 + 1 ≤ k) ∧ ∀ k : ℕ, (2 + 2 ≤ k ∧ ¬ 2 * 2 + 1 ≤ k ↔ k = 4) :=
  sorry

theorem intro_settles_d1 (hCer : Cited.Cer07Thm522) : CerecedaConjectureOn AllGraphs 1 :=
  sorry

theorem intro_only_k4_open (hCer : Cited.Cer07Thm522)
    (h4 : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsDegenerate G 2 → (recolGraph G 4).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞)) :
    CerecedaConjectureOn AllGraphs 2 :=
  sorry

theorem degenerate_iff_subgraph {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    IsDegenerate G d ↔ ∀ H : G.Subgraph, H.verts.Nonempty → ∃ v ∈ H.verts, (H.neighborSet v).ncard ≤ d :=
  sorry

theorem sec2_degeneracy_ordering {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : IsDegenerate G 2) : ∃ ρ : V ≃ Fin (Fintype.card V), IsDegOrder G 2 ρ :=
  sorry

theorem def_2_1_cones {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (ρ : V ≃ Fin n) :
    (∀ w, w ∈ cone G ρ w) ∧ (∀ w u, u ∈ cone G ρ w → ρ u ≤ ρ w) ∧
      2 * ∑ w, (cone G ρ w).card ≤ n * (n + 1) :=
  sorry

theorem intro_outside_cone {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (ρ : V ≃ Fin n) (w : V) :
    (∀ u, u ∉ cone G ρ w → ∀ v ∈ laterNbrs G ρ u, v ∉ cone G ρ w) ∧
    ∀ c d : V → Fin 4, (∀ v, v ∉ cone G ρ w → d v = c v) → ∀ u, u ∉ cone G ρ w →
      IsLeastFree Finset.univ ((laterNbrs G ρ u).image c) (c u) →
        IsLeastFree Finset.univ ((laterNbrs G ρ u).image d) (d u) :=
  sorry

theorem sec2_cone_outside_nbrs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (ρ : V ≃ Fin n) (w : V) :
    (∀ a b, Arc G ρ a b → b ∈ cone G ρ w → a ∈ cone G ρ w) ∧
    ∀ u ∈ cone G ρ w, ∀ v, G.Adj u v → v ∉ cone G ρ w → v ∈ laterNbrs G ρ u :=
  sorry

theorem sec2_cone_lists {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (ρ : V ≃ Fin n) (hρ : IsDegOrder G 2 ρ) (w : V) (c : V → Fin 4) (u : V) (hu : u ∈ cone G ρ w)
    (huw : u ≠ w) :
    ((laterNbrs G ρ u).filter (fun v => v ∈ cone G ρ w)).card + 2 ≤
      ((((laterNbrs G ρ u).filter (fun v => v ∉ cone G ρ w)).image c)ᶜ).card :=
  sorry

theorem intro_sweep_total {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (ρ : V ≃ Fin n) (hbip : G.IsBipartite) (hρ : IsDegOrder G 2 ρ) :
    (∀ w, (cone G ρ w).card ≤ (ρ w).val + 1) ∧ 2 * ∑ w, (cone G ρ w).card ≤ n * (n + 1) ∧
    ∀ c : V → Fin 4, IsProperFn G c → ∃ ms c', IsSeq G (fun _ => Finset.univ) c ms c' ∧ ms.length ≤ n * (n + 1) ∧
      ∀ u, IsLeastFree Finset.univ ((laterNbrs G ρ u).image c') (c' u) :=
  sorry

theorem def_2_1_cone_reach {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (ρ : V ≃ Fin n)
    (w u : V) : u ∈ cone G ρ w ↔ Relation.ReflTransGen (Arc G ρ) u w :=
  sorry

theorem def_2_2_singleSink_iff {W : Type} [Fintype W] [DecidableEq W] (S : Skeleton W) :
    S.IsSingleSink ↔ S.NoRoots :=
  sorry

theorem def_2_2_greedy {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (c0 : Fin 4) :
    ∃! c, I.IsGreedy c0 c :=
  sorry

theorem def_2_2_greedy_proper {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (c0 : Fin 4) (c : W → Fin 4)
    (hc : I.IsGreedy c0 c) : IsProperFn I.graph c :=
  sorry

theorem def_2_2_seq_proper {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (A : W → Finset (Fin 4))
    (c c' : W → Fin 4) (ms : List (W × Fin 4)) (hs : IsSeq H A c ms c') (hc : IsProperFn H c)
    (hA : ∀ v, c v ∈ A v) (k : ℕ) :
    IsProperFn H (applyMoves c (ms.take k)) ∧ ∀ v, applyMoves c (ms.take k) v ∈ A v :=
  sorry

theorem height_exists {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) (hT : T.IsTree)
    (c : W → Fin 4) (hc : IsProperFn T c) (h0 : ∀ v, c v ≠ 0) : ∃ h, IsHeight T c h :=
  sorry

theorem height_unique {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) (hT : T.Connected)
    (c : W → Fin 4) (h h' : W → ℤ) (hh : IsHeight T c h) (hh' : IsHeight T c h') :
    ∃ k : ℤ, ∀ v, h' v = h v + 3 * k :=
  sorry

theorem lem_2_3 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    ∃ ms, I.IsSeq α ms β ∧ ms.length ≤ 2 * Fintype.card W :=
  sorry

theorem lem_2_3_K {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) : ∀ v, α v = 0 ↔ β v = 0 :=
  sorry

theorem lem_2_3_zero_full {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g) (c0 : Fin 4)
    (c : W → Fin 4) (hc : I.IsGreedy c0 c) (v : W) (hv : (0 : Fin 4) ∈ I.L v) : c v = 0 ∨ ∃ u ∈ I.out v, c u = 0 :=
  sorry

theorem lem_2_3_fGraph_eq {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) : I.fGraph α = I.fGraph β :=
  sorry

theorem lem_2_3_F1 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (c0 : Fin 4) (c : W → Fin 4)
    (hc : I.IsGreedy c0 c) (v : W) (hv : c v ≠ 0) : ((I.out v).filter (fun u => c u ≠ 0)).card ≤ 1 :=
  sorry

theorem lem_2_3_F2 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (c0 : Fin 4) (c : W → Fin 4)
    (hc : I.IsGreedy c0 c) (v p : W) (hv : c v ≠ 0) (hp : p ∈ I.out v) (hcp : c p ≠ 0) :
    ({1, 2, 3} : Finset (Fin 4)) ⊆ I.L v :=
  sorry

theorem lem_2_3_forest {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (c0 : Fin 4) (c : W → Fin 4)
    (hc : I.IsGreedy c0 c) : (I.fGraph c).IsAcyclic :=
  sorry

theorem lem_2_3_tree_children {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (c0 : Fin 4)
    (c : W → Fin 4) (hc : I.IsGreedy c0 c) (v : W) (hv : (I.fGraph c).Reachable I.sink v) :
    (v ≠ I.sink → ∃ p ∈ I.out v, c p ≠ 0) ∧
      Relation.ReflTransGen (fun p w => p ∈ I.out w ∧ c p ≠ 0 ∧ c w ≠ 0) I.sink v :=
  sorry

theorem lem_2_3_heights {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    ∃ hA hB : W → ℤ, IsHeight (I.fGraph α) α hA ∧ IsHeight (I.fGraph α) β hB ∧
      (hB I.sink - hA I.sink = 2 ∨ hB I.sink - hA I.sink = -2) :=
  sorry

theorem lem_2_3_height_extend {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) (c : W → Fin 4) (hc : c = α ∨ c = β)
    (h : W → ℤ) (hT : (∀ v, (I.fGraph α).Reachable I.sink v → ((h v : ℤ) : ZMod 3) = res (c v)) ∧
      ∀ u v, (I.fGraph α).Reachable I.sink u → (I.fGraph α).Adj u v → |h u - h v| = 1) :
    ∃ h' : W → ℤ, IsHeight (I.fGraph α) c h' ∧ ∀ v, (I.fGraph α).Reachable I.sink v → h' v = h v :=
  sorry

theorem lem_2_3_outside {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    ∀ v, ¬ (I.fGraph α).Reachable I.sink v → α v = β v :=
  sorry

theorem lem_2_3_offsets {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (c0 : Fin 4) (c : W → Fin 4)
    (hc : I.IsGreedy c0 c) (hc0 : c0 ≠ 0) (h : W → ℤ) (hh : IsHeight (I.fGraph c) c h) (v : W)
    (hv : (I.fGraph c).Reachable I.sink v) (hvs : v ≠ I.sink) :
    (c0 = 1 → h v - h I.sink = 0 ∨ h v - h I.sink = 1) ∧ (c0 = 2 → h v - h I.sink = -1 ∨ h v - h I.sink = 0) ∧
      (c0 = 3 → h v - h I.sink = 1 ∨ h v - h I.sink = 2) :=
  sorry

theorem lem_2_3_E_bound {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) (hA hB : W → ℤ)
    (hhA : IsHeight (I.fGraph α) α hA) (hhB : IsHeight (I.fGraph α) β hB)
    (hs : hB I.sink - hA I.sink = 2 ∨ hB I.sink - hA I.sink = -2) (v : W) (hv : (I.fGraph α).Reachable I.sink v) :
    Even (hB v - hA v) ∧ |hB v - hA v| ≤ 4 :=
  sorry

theorem lem_2_3_paper_route {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) (hA hB : W → ℤ)
    (hhA : IsHeight (I.fGraph α) α hA) (hhB : IsHeight (I.fGraph α) β hB)
    (hs : hB I.sink - hA I.sink = 2 ∨ hB I.sink - hA I.sink = -2) :
    ∃ ms, I.IsSeq α ms β ∧
      (∀ v, (I.fGraph α).Reachable I.sink v → 2 * movesOf ms v = (hB v - hA v).natAbs) ∧
      (∀ v, ¬ (I.fGraph α).Reachable I.sink v → movesOf ms v = 0) ∧
      movesOf ms I.sink = 1 ∧ ms.length ≤ 2 * Fintype.card W :=
  sorry

theorem lem_2_4 {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) (hT : T.IsTree) (r : W)
    (P : Finset (Fin 4)) (hP : P ⊆ {1, 2, 3}) (c c' : W → Fin 4) (hc : IsProperFn T c) (hc' : IsProperFn T c')
    (hcA : ∀ v, c v ∈ treeLists r P v) (hc'A : ∀ v, c' v ∈ treeLists r P v)
    (h E : W → ℤ) (hh : IsHeight T c h) (hE : ∀ v, Even (E v)) (hhE : IsHeight T c' (h + E))
    (hr : P.card ≤ 2 → |E r| ≤ 2) :
    ∃ ms, IsSeq T (treeLists r P) c ms c' ∧ 2 * ms.length = ∑ v, (E v).natAbs ∧
      ∀ v, 2 * movesOf ms v = (E v).natAbs :=
  sorry

theorem sec2_tree_move {W : Type} [DecidableEq W] (T : SimpleGraph W) (c : W → Fin 4)
    (hc : ∀ w, c w ∈ ({1, 2, 3} : Finset (Fin 4))) (h : W → ℤ) (hh : IsHeight T c h) (v : W) (y : Fin 4)
    (hm : LegalMove T (fun _ => ({1, 2, 3} : Finset (Fin 4))) c (v, y)) :
    (∀ u w, T.Adj v u → T.Adj v w → c u = c w) ∧
      ∃ h' : W → ℤ, IsHeight T (Function.update c v y) h' ∧ (h' v = h v + 2 ∨ h' v = h v - 2) ∧
        ∀ u, u ≠ v → h' u = h u :=
  sorry

theorem lem_2_4_root_once {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) (hT : T.IsTree) (r : W)
    (P : Finset (Fin 4)) (hP : P ⊆ {1, 2, 3}) (c c' : W → Fin 4) (hc : IsProperFn T c) (hc' : IsProperFn T c')
    (hcA : ∀ v, c v ∈ treeLists r P v) (hc'A : ∀ v, c' v ∈ treeLists r P v)
    (h E : W → ℤ) (hh : IsHeight T c h) (hE : ∀ v, Even (E v)) (hhE : IsHeight T c' (h + E))
    (hr : P.card ≤ 2 → |E r| ≤ 2) (hP2 : P.card ≤ 2) :
    ∃ ms, IsSeq T (treeLists r P) c ms c' ∧ (∀ v, 2 * movesOf ms v = (E v).natAbs) ∧ movesOf ms r ≤ 1 ∧
      ∀ m ∈ ms, m.1 = r → m.2 = c' r :=
  sorry

theorem sweep_greedy_unique {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (ρ : V ≃ Fin n) (hρ : IsDegOrder G 2 ρ) :
    ∃! γ : V → Fin 4, ∀ v, IsLeastFree univ ((laterNbrs G ρ v).image γ) (γ v) :=
  sorry

theorem lem_2_5 (𝒞 : InstanceClass) (lam : ℝ) (hlam : 2 ≤ lam)
    (hlin : ∀ (W : Type) [Fintype W] [DecidableEq W] (I : Instance W), 𝒞 W I.toSkeleton → I.g = 0 →
      ∀ α β : W → Fin 4, I.IsGreedy I.x α → I.IsGreedy I.g β →
        ∃ ms, I.IsSeq α ms β ∧ (ms.length : ℝ) ≤ lam * Fintype.card W)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (ρ : V ≃ Fin n)
    (hρ : IsDegOrder G 2 ρ) (hcones : ∀ w, 𝒞 (ConeV G ρ w) (coneSkeleton G ρ hρ w)) :
    (recolGraph G 4).ediam ≠ ⊤ ∧
      ((recolGraph G 4).diam : ℝ) ≤ 2 * lam * ∑ w, ((cone G ρ w).card : ℝ) ∧
      2 * lam * ∑ w, ((cone G ρ w).card : ℝ) ≤ lam * n * (n + 1) :=
  sorry

theorem thm_1_2_cone_out_neighbour {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (ρ : V ≃ Fin n) (hρ : IsDegOrder G 2 ρ) (w : V) : (coneSkeleton G ρ hρ w).NoRoots :=
  sorry

theorem sec3_caseA_counts {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    ∃ ms, I.IsSeq α ms β ∧ movesOf ms I.sink = 1 ∧ ∀ v, v ≠ I.sink → movesOf ms v ≤ 2 :=
  sorry

theorem lem_2_3_full {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg : 0 < I.g)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    ∃ ms, I.IsSeq α ms β ∧ ms.length ≤ 2 * Fintype.card W ∧ movesOf ms I.sink = 1 ∧
      ∀ v, v ≠ I.sink → movesOf ms v ≤ 2 :=
  sorry

theorem thm_3_1 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hnr : I.NoRoots)
    (hbip : I.graph.IsBipartite) (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    ∃ ms, I.IsSeq α ms β ∧ movesOf ms I.sink = 1 ∧ (∀ v, v ≠ I.sink → movesOf ms v ≤ 2) ∧
      ms.length ≤ 2 * Fintype.card W - 1 :=
  sorry

theorem sec3_two_out_full_list {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (v : W)
    (hv : (I.out v).card = 2) : I.L v = univ :=
  sorry

theorem lem_3_2 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (α β : W → Fin 4)
    (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) (v : W) (hv : v ≠ I.sink) : α v ≤ 2 ∧ β v ≤ 2 :=
  sorry

theorem sec3_sink_joiner {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hg0 : I.g = 0)
    (α β : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) : IsJoiner α β I.sink :=
  sorry

theorem lem_3_3 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (α β : W → Fin 4)
    (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    (∀ v, IsLeaver α β v → ∃ u ∈ I.out v, IsJoiner α β u) ∧
    (∀ v, v ≠ I.sink → IsJoiner α β v → ∃ u ∈ I.out v, IsLeaver α β u) :=
  sorry

theorem lem_3_4 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (α β μ : W → Fin 4)
    (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) (hμ : IsProperFn I.graph μ) (hμL : ∀ v, μ v ∈ I.L v)
    (hμα : ∀ v, α v ≤ μ v) (hμβ : ∀ v, β v ≤ μ v) (hμs : μ I.sink = I.x)
    (ord1 ord2 : List W) (h1 : ord1.Nodup ∧ ∀ v, v ∈ ord1) (h2 : ord2.Nodup ∧ ∀ v, v ∈ ord2)
    (hs1 : ord1.Pairwise (fun u v => μ v ≤ μ u)) (hs2 : ord2.Pairwise (fun u v => μ u ≤ μ v)) :
    I.IsSeq α ((ord1.filter (fun v => α v ≠ μ v)).map (fun v => (v, μ v)) ++
        (ord2.filter (fun v => μ v ≠ β v)).map (fun v => (v, β v))) β ∧
      (∀ v, movesOf ((ord1.filter (fun v => α v ≠ μ v)).map (fun v => (v, μ v)) ++
        (ord2.filter (fun v => μ v ≠ β v)).map (fun v => (v, β v))) v ≤ 2) ∧
      movesOf ((ord1.filter (fun v => α v ≠ μ v)).map (fun v => (v, μ v)) ++
        (ord2.filter (fun v => μ v ≠ β v)).map (fun v => (v, β v))) I.sink = 1 :=
  sorry

theorem sec3_example_two :
    (∃ α, ex2.IsGreedy ex2.x α) ∧ (∃ β, ex2.IsGreedy ex2.g β) ∧
    ∀ α β : Fin 2 → Fin 4, ex2.IsGreedy ex2.x α → ex2.IsGreedy ex2.g β →
      α 1 = 0 ∧ β 1 = 1 ∧
      (IsProperFn ex2.graph (![1, 2] : Fin 2 → Fin 4) ∧ (∀ v, (![1, 2] : Fin 2 → Fin 4) v ∈ ex2.L v) ∧
        (∀ v, α v ≤ (![1, 2] : Fin 2 → Fin 4) v ∧ β v ≤ (![1, 2] : Fin 2 → Fin 4) v) ∧
        (![1, 2] : Fin 2 → Fin 4) ex2.sink = ex2.x) ∧
      ¬ LegalMove ex2.graph ex2.L α (0, β 0) ∧ ¬ LegalMove ex2.graph ex2.L α (1, β 1) ∧
      ex2.IsSeq α [(1, 2), (0, 0), (1, 1)] β :=
  sorry

theorem sec3_mu_count {W : Type} [Fintype W] [DecidableEq W] (I : Instance W)
    (α β μ : W → Fin 4) (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) (v : W) (hv : v ≠ I.sink)
    (hfail : ¬ ∃ y ∈ I.L v, max (α v) (β v) ≤ y ∧ ∀ u ∈ I.out v, μ u ≠ y) :
    (α v = 2 ∨ β v = 2) ∧ ∃ u ∈ I.out v, ∃ w ∈ I.out v, μ u = 2 ∧ μ w = 3 :=
  sorry

theorem sec3_connected {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hnr : I.NoRoots) :
    I.graph.Connected :=
  sorry

theorem lem_3_5 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hnr : I.NoRoots) (hg0 : I.g = 0)
    (side : W → Fin 2) (hside : IsProperFn I.graph side) (α β : W → Fin 4)
    (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) (v : W) :
    (v ≠ I.sink → side v = side I.sink →
      (α v, β v) ∈ ({(0, 0), (1, 1), (2, 2), (1, 0), (2, 0), (1, 2)} : Finset (Fin 4 × Fin 4))) ∧
    (side v ≠ side I.sink →
      (α v, β v) ∈ ({(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (2, 1)} : Finset (Fin 4 × Fin 4))) :=
  sorry

theorem lem_3_5_equiv {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hnr : I.NoRoots) (hg0 : I.g = 0)
    (side : W → Fin 2) (hside : IsProperFn I.graph side) (α β : W → Fin 4)
    (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    (∀ v, IsJoiner α β v → side v = side I.sink) ∧ (∀ v, IsLeaver α β v → side v ≠ side I.sink) ∧
    (∀ v, v ≠ I.sink → ¬ IsFixed α β v → α v ≠ 0 → β v ≠ 0 →
      (side v = side I.sink → α v = 1 ∧ β v = 2) ∧ (side v ≠ side I.sink → α v = 2 ∧ β v = 1)) :=
  sorry

theorem lem_3_6 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hnr : I.NoRoots)
    (hbip : I.graph.IsBipartite) (hg0 : I.g = 0) (α β : W → Fin 4)
    (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    (∀ v, IsFixed α β v → α v = 2 → ∀ p ∈ I.out v, IsFixed α β p ∧ (α p = 0 ∨ α p = 1)) ∧
    (∀ v, (I.out v).card = 2 → ¬ IsFixed α β v → (α v = 2 ∨ β v = 2) →
      ∃ p ∈ I.out v, IsFixed α β p ∧ (α p = 0 ∨ α p = 1)) :=
  sorry

theorem prop_3_8 {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hnr : I.NoRoots)
    (hbip : I.graph.IsBipartite) (hg0 : I.g = 0) (α β : W → Fin 4)
    (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) :
    (∃! μ, IsGreedyMu I α β μ) ∧ ∀ μ, IsGreedyMu I α β μ → ∀ v, IsFixed α β v → μ v = α v :=
  sorry

theorem thm_3_1_mu_greedy {W : Type} [Fintype W] [DecidableEq W] (I : Instance W) (hnr : I.NoRoots)
    (hbip : I.graph.IsBipartite) (hg0 : I.g = 0) (α β : W → Fin 4)
    (hα : I.IsGreedy I.x α) (hβ : I.IsGreedy I.g β) (μ : W → Fin 4) (hμ : IsGreedyMu I α β μ) :
    IsProperFn I.graph μ ∧ (∀ v, μ v ∈ I.L v) ∧ (∀ v, α v ≤ μ v ∧ β v ≤ μ v) ∧ μ I.sink = I.x :=
  sorry

theorem rem_3_9 :
    tri.IsSingleSink ∧ tri.g = 0 ∧
    (∀ u v, tri.graph.Adj u v ↔ s(u, v) ∈ ({s(1, 2), s(2, 3), s(1, 3), s(0, 1)} : Finset (Sym2 (Fin 4)))) ∧
    ¬ tri.graph.IsBipartite ∧
    ∀ α β : Fin 4 → Fin 4, tri.IsGreedy tri.x α → tri.IsGreedy tri.g β →
      ((α 1, β 1) = (0, 1) ∧ (α 2, β 2) = (1, 2) ∧ (α 3, β 3) = (2, 0)) ∧
      (∀ μ : Fin 4 → Fin 4, (∀ v, α v ≤ μ v) → (∀ v, β v ≤ μ v) → μ tri.sink = tri.x → μ 1 ≠ μ tri.sink →
        1 ≤ μ 1 ∧ μ 1 ≠ 1 ∧ 2 ≤ μ 2 ∧ 2 ≤ μ 3 ∧
          μ 1 ∈ ({2, 3} : Finset (Fin 4)) ∧ μ 2 ∈ ({2, 3} : Finset (Fin 4)) ∧ μ 3 ∈ ({2, 3} : Finset (Fin 4))) ∧
      (¬ ∃ μ : Fin 4 → Fin 4, IsProperFn tri.graph μ ∧ (∀ v, μ v ∈ tri.L v) ∧ (∀ v, α v ≤ μ v) ∧
        (∀ v, β v ≤ μ v) ∧ μ tri.sink = tri.x) ∧
      ((tri.out 3).card = 2 ∧ ¬ IsFixed α β 3 ∧ α 3 = 2 ∧ (∀ u ∈ tri.out 3, ¬ IsFixed α β u) ∧
        ¬ ∃ p ∈ tri.out 3, IsFixed α β p ∧ (α p = 0 ∨ α p = 1)) ∧
      (tri.IsSeq α triMoves β ∧ triMoves.length = 5 ∧ movesOf triMoves tri.sink = 1 ∧
        ∀ v, v ≠ tri.sink → movesOf triMoves v ≤ 2) :=
  sorry

theorem thm_1_2_cones {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {n : ℕ} (ρ : V ≃ Fin n) (hρ : IsDegOrder G 2 ρ) (w : V) :
    (coneSkeleton G ρ hρ w).graph.IsBipartite ∧ (coneSkeleton G ρ hρ w).NoRoots :=
  sorry

private theorem thm_1_2_early {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hdeg : IsDegenerate G 2) :
    (recolGraph G 4).ediam ≤ ((2 * Fintype.card V * (Fintype.card V + 1) : ℕ) : ℕ∞) :=
  sorry

theorem sec4_Hgraph (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Fin n ⊕ Fin 2) = n + 2 ∧
      IsProperFn (Hgraph n) (sideH n) ∧ IsStraightLinePlanar (Hgraph n) ∧
      IsDegOrder (Hgraph n) 2 (finSumFinEquiv : Fin n ⊕ Fin 2 ≃ Fin (n + 2)) :=
  sorry

theorem sec4_Hgraph_not_one_degenerate (n : ℕ) (hn : 3 ≤ n) : ¬ IsDegenerate (Hgraph n) 1 :=
  sorry
set_option backward.proofsInPublic true in
theorem sec4_Hgraph_four_cycle (n : ℕ) (hn : 3 ≤ n) :
    ∃ w : (Hgraph n).Walk (.inr 0) (.inr 0), w.IsCycle ∧ w.length = 4 ∧
      w.support = [.inr 0, .inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, .inl ⟨2, by omega⟩, .inr 0] ∧
      ¬ (Hgraph n).IsAcyclic :=
  sorry

theorem prop_4_1 (n : ℕ) (hn : 5 ≤ n) :
    (∃ σp σm : (Hgraph n).Coloring (Fin 4), ⇑σp = sigmaPlus n 2 ∧ ⇑σm = sigmaMinus n 2 ∧
      ∀ p : (recolGraph (Hgraph n) 4).Walk σp σm, ((n : ℝ) - 5) ^ 2 / 8 ≤ p.length) ∧
    ((((n + 2 : ℕ) : ℝ) - 7) ^ 2 / 8 ≤ ((recolGraph (Hgraph n) 4).diam : ℝ)) :=
  sorry

theorem prop_4_1_vertices (l : ℕ) (hl : 5 ≤ l) :
    Fintype.card (Fin l ⊕ Fin 2) = l + 2 ∧
    (((Fintype.card (Fin l ⊕ Fin 2) : ℕ) : ℝ) - 7) ^ 2 / 8 ≤ ((recolGraph (Hgraph l) 4).diam : ℝ) :=
  sorry

theorem sec4_path_height (n k : ℕ) (f : Fin n → Fin k) :
    (∀ c : Fin n ⊕ Fin k → Fin 4, IsProperFn (pathApex n k f) c → IsPlain c → ∃ h, IsPathHeight c h) ∧
    IsPathHeight (sigmaPlus n k) (fun i => (i : ℤ)) ∧ IsPathHeight (sigmaMinus n k) (fun i => -(i : ℤ)) :=
  sorry

theorem sec4_winding_well_defined {n k : ℕ} (c : Fin n ⊕ Fin k → Fin 4) (h h' : ℕ → ℤ) (hh : IsPathHeight c h)
    (hh' : IsPathHeight c h') (i j : ℕ) (hi : i < n) (hj : j < n) : h i - h j = h' i - h' j :=
  sorry

theorem lem_4_2 (n k : ℕ) (f : Fin n → Fin k) (c c' : Fin n ⊕ Fin k → Fin 4)
    (hc : IsProperFn (pathApex n k f) c) (hpc : IsPlain c) (hpc' : IsPlain c') (i : Fin n)
    (hmove : LegalMove (pathApex n k f) (fun _ => univ) c (.inl i, c' (.inl i)))
    (hrest : ∀ w, w ≠ .inl i → c' w = c w) (h : ℕ → ℤ) (hh : IsPathHeight c h) :
    ∃ ε : ℤ, (ε = 2 ∨ ε = -2) ∧ IsPathHeight c' (Function.update h i.val (h i.val + ε)) :=
  sorry

theorem lem_4_3 (n : ℕ) (c : Fin n ⊕ Fin 2 → Fin 4) (hc : IsProperFn (Hgraph n) c) (hp : IsPlain c)
    (hmove : ∃ j y, LegalMove (Hgraph n) (fun _ => univ) c (.inr j, y)) (h : ℕ → ℤ)
    (hh : IsPathHeight c h) : |h (n - 1) - h 0| ≤ 4 :=
  sorry

theorem lem_4_4 (n : ℕ) (h h' : ℕ → ℤ) (q : ℝ)
    (hh : ∀ i, i + 1 < n → h (i + 1) - h i = 1)
    (hh' : ∀ i, i + 1 < n → h' (i + 1) - h' i = 1 ∨ h' (i + 1) - h' i = -1)
    (hq : 0 ≤ q) (hq' : ((h' (n - 1) - h' 0 : ℤ) : ℝ) ≤ ((n : ℝ) - 1) - q)
    (hqn : q / 4 + 1 ≤ (n : ℝ) / 2) :
    q ^ 2 / 8 ≤ ∑ i ∈ Finset.range n, ((|h' i - h i| : ℤ) : ℝ) :=
  sorry

theorem lem_4_4_mirror (n : ℕ) (h h' : ℕ → ℤ) (q : ℝ)
    (hh : ∀ i, i + 1 < n → h (i + 1) - h i = -1)
    (hh' : ∀ i, i + 1 < n → h' (i + 1) - h' i = 1 ∨ h' (i + 1) - h' i = -1)
    (hq : 0 ≤ q) (hq' : -((n : ℝ) - 1) + q ≤ ((h' (n - 1) - h' 0 : ℤ) : ℝ))
    (hqn : q / 4 + 1 ≤ (n : ℝ) / 2) :
    q ^ 2 / 8 ≤ ∑ i ∈ Finset.range n, ((|h' i - h i| : ℤ) : ℝ) :=
  sorry

theorem rem_4_5_apex_split (n : ℕ) :
    ¬ (Hgraph n).Adj (Sum.inr 0) (Sum.inr 1) ∧
    ∀ u v : Fin n ⊕ Fin 1, (pathApex n 1 (fun _ => 0)).Adj u v ↔
      ∃ u' v' : Fin n ⊕ Fin 2, (Hgraph n).Adj u' v' ∧
        Sum.map id (fun _ => (0 : Fin 1)) u' = u ∧ Sum.map id (fun _ => (0 : Fin 1)) v' = v :=
  sorry

theorem rem_4_5_fan_apex :
    (∀ n (c : Fin n ⊕ Fin 1 → Fin 4), IsProperFn (pathApex n 1 (fun _ => 0)) c →
      (∃ y, LegalMove (pathApex n 1 (fun _ => 0)) (fun _ => Finset.univ) c (.inr 0, y)) →
      (Finset.univ.image (fun i : Fin n => c (.inl i))).card ≤ 2) ∧
    ∀ n, 3 ≤ n → ∃ c : Fin n ⊕ Fin 2 → Fin 4, IsProperFn (Hgraph n) c ∧ IsPlain c ∧
      (Finset.univ.image (fun i : Fin n => c (.inl i))).card = 3 ∧
      (∃ y, LegalMove (Hgraph n) (fun _ => Finset.univ) c (.inr 0, y)) ∧
      (∃ y, LegalMove (Hgraph n) (fun _ => Finset.univ) c (.inr 1, y)) :=
  sorry

theorem intro_apex_leave3 (n k : ℕ) (f : Fin n → Fin k) (c : Fin n ⊕ Fin k → Fin 4) (j : Fin k) (y : Fin 4)
    (h3 : c (.inr j) = 3) (hm : LegalMove (pathApex n k f) (fun _ => Finset.univ) c (.inr j, y)) :
    ∃ z : Fin 4, z ≠ 3 ∧ ∀ i, f i = j → c (.inl i) ≠ z :=
  sorry

theorem intro_lb_halves :
    (∀ n : ℕ, 5 ≤ n → ∀ σp σm : (Hgraph n).Coloring (Fin 4), ⇑σp = sigmaPlus n 2 → ⇑σm = sigmaMinus n 2 →
      ∀ p : (recolGraph (Hgraph n) 4).Walk σp σm, ∀ i < p.length,
        (∃ j, (p.getVert i) (.inr j) ≠ (p.getVert (i + 1)) (.inr j)) →
        ((n : ℝ) - 5) ^ 2 / 16 ≤ (i : ℝ) ∧ ((n : ℝ) - 5) ^ 2 / 16 ≤ ((p.length - (i + 1) : ℕ) : ℝ)) ∧
    (∀ n : ℕ, 29 ≤ n → ∀ σp σm : (Jgraph n).Coloring (Fin 4), ⇑σp = sigmaPlus n 4 → ⇑σm = sigmaMinus n 4 →
      ∀ p : (recolGraph (Jgraph n) 4).Walk σp σm, ∀ i < p.length,
        (∃ j, (p.getVert i) (.inr j) ≠ (p.getVert (i + 1)) (.inr j)) →
        ((n : ℝ) - 29) ^ 2 / 256 ≤ (i : ℝ) ∧ ((n : ℝ) - 29) ^ 2 / 256 ≤ ((p.length - (i + 1) : ℕ) : ℝ)) :=
  sorry

theorem prop_4_1_no_move (n : ℕ) (hn : 5 ≤ n) (σp σm : (Hgraph n).Coloring (Fin 4))
    (hσp : ⇑σp = sigmaPlus n 2) (hσm : ⇑σm = sigmaMinus n 2) (p : (recolGraph (Hgraph n) 4).Walk σp σm)
    (hno : ∀ i < p.length, ∀ j, (p.getVert i) (.inr j) = (p.getVert (i + 1)) (.inr j)) :
    ((n : ℝ) - 2) ^ 2 / 4 ≤ ((n : ℝ) ^ 2 - 1) / 4 ∧ ((n : ℝ) ^ 2 - 1) / 4 ≤ p.length ∧
      ((n : ℝ) - 5) ^ 2 / 8 < ((n : ℝ) - 2) ^ 2 / 4 :=
  sorry

theorem rem_4_5_three_colours_move (n : ℕ) (hn : 3 ≤ n) :
    ∃ c : Fin n ⊕ Fin 2 → Fin 4, IsProperFn (Hgraph n) c ∧ IsPlain c ∧
      ({0, 1, 2} : Set (Fin 4)) ⊆ Set.range (fun i => c (Sum.inl i)) ∧
      ∃ (j : Fin 2) (y : Fin 4), y ≠ 3 ∧ ∀ w, (Hgraph n).Adj (Sum.inr j) w → c w ≠ y :=
  sorry

theorem sec4_Jgraph (n : ℕ) (hn : 5 ≤ n) :
    Fintype.card (Fin n ⊕ Fin 4) = n + 4 ∧
      IsDegOrder (Jgraph n) 2 (finSumFinEquiv : Fin n ⊕ Fin 4 ≃ Fin (n + 4)) ∧
      IsProperFn (Jgraph n) (sideJ n) ∧ (Jgraph n).egirth = 6 :=
  sorry
set_option backward.proofsInPublic true in
theorem sec4_J_from_H (n : ℕ) :
    (∀ u v : Fin n ⊕ Fin 2, (Hgraph n).Adj u v ↔ ∃ u' v' : Fin n ⊕ Fin 4, (Jgraph n).Adj u' v' ∧
      Sum.map id (fun k : Fin 4 => (⟨(k.val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)) u' = u ∧
      Sum.map id (fun k : Fin 4 => (⟨(k.val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)) v' = v) ∧
    ∀ (i : ℕ) (hi : i + 2 < n) (k k' : Fin 4), (Jgraph n).Adj (.inl ⟨i, by omega⟩) (.inr k) →
      (Jgraph n).Adj (.inl ⟨i + 2, hi⟩) (.inr k') →
      (⟨(k.val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = ⟨(k'.val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ ∧
        k ≠ k' :=
  sorry

theorem sec4_J_cycle_meets_apex (n : ℕ) {u : Fin n ⊕ Fin 4} (w : (Jgraph n).Walk u u) (hw : w.IsCycle) :
    ∃ j : Fin 4, Sum.inr j ∈ w.support :=
  sorry

theorem sec4_J_apices_nonadj (n : ℕ) (j j' : Fin 4) : ¬ (Jgraph n).Adj (Sum.inr j) (Sum.inr j') :=
  sorry

theorem sec4_J_one_apex_cycle (n : ℕ) {u : Fin n ⊕ Fin 4} (w : (Jgraph n).Walk u u) (hw : w.IsCycle)
    (j : Fin 4) (hj : Sum.inr j ∈ w.support) (hone : ∀ j' : Fin 4, Sum.inr j' ∈ w.support → j' = j) :
    6 ≤ w.length :=
  sorry

theorem sec4_J_two_apex_cycle (n : ℕ) {u : Fin n ⊕ Fin 4} (w : (Jgraph n).Walk u u) (hw : w.IsCycle)
    (j j' : Fin 4) (hjj : j ≠ j') (hj : Sum.inr j ∈ w.support) (hj' : Sum.inr j' ∈ w.support) :
    6 ≤ w.length :=
  sorry

theorem sec4_Jgraph_not_one_degenerate (n : ℕ) (hn : 5 ≤ n) : ¬ IsDegenerate (Jgraph n) 1 :=
  sorry
set_option backward.proofsInPublic true in
theorem sec4_Jgraph_six_cycle (n : ℕ) (hn : 5 ≤ n) :
    ∃ w : (Jgraph n).Walk (.inr 1) (.inr 1), w.IsCycle ∧ w.length = 6 ∧
      w.support = [.inr 1, .inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, .inl ⟨2, by omega⟩, .inl ⟨3, by omega⟩,
        .inl ⟨4, by omega⟩, .inr 1] ∧ ¬ (Jgraph n).IsAcyclic :=
  sorry

theorem prop_4_6 (n : ℕ) (hn : 29 ≤ n) :
    (∃ σp σm : (Jgraph n).Coloring (Fin 4), ⇑σp = sigmaPlus n 4 ∧ ⇑σm = sigmaMinus n 4 ∧
      ∀ p : (recolGraph (Jgraph n) 4).Walk σp σm, ((n : ℝ) - 29) ^ 2 / 128 ≤ p.length) ∧
    ((((n + 4 : ℕ) : ℝ) - 33) ^ 2 / 128 ≤ ((recolGraph (Jgraph n) 4).diam : ℝ)) :=
  sorry

theorem prop_4_6_no_move (n : ℕ) (hn : 29 ≤ n) (σp σm : (Jgraph n).Coloring (Fin 4))
    (hσp : ⇑σp = sigmaPlus n 4) (hσm : ⇑σm = sigmaMinus n 4) (p : (recolGraph (Jgraph n) 4).Walk σp σm)
    (hno : ∀ i < p.length, ∀ j, (p.getVert i) (.inr j) = (p.getVert (i + 1)) (.inr j)) :
    ((n : ℝ) - 2) ^ 2 / 4 ≤ ((n : ℝ) ^ 2 - 1) / 4 ∧ ((n : ℝ) ^ 2 - 1) / 4 ≤ p.length ∧
      ((n : ℝ) - 29) ^ 2 / 128 < ((n : ℝ) - 2) ^ 2 / 4 :=
  sorry

theorem prop_4_6_vertices (l : ℕ) (hl : 29 ≤ l) :
    Fintype.card (Fin l ⊕ Fin 4) = l + 4 ∧
    (((Fintype.card (Fin l ⊕ Fin 4) : ℕ) : ℝ) - 33) ^ 2 / 128 ≤ ((recolGraph (Jgraph l) 4).diam : ℝ) :=
  sorry

theorem lem_4_7 (n : ℕ) (c : Fin n ⊕ Fin 4 → Fin 4) (hc : IsProperFn (Jgraph n) c) (hp : IsPlain c)
    (hmove : ∃ j y, LegalMove (Jgraph n) (fun _ => univ) c (.inr j, y)) (h : ℕ → ℤ)
    (hh : IsPathHeight c h) : (|h (n - 1) - h 0| : ℝ) ≤ 3 * ((n : ℝ) - 1) / 4 + 7 :=
  sorry

theorem rem_4_8_i (n : ℕ) (hn : 15 ≤ n) :
    IsMinorModel (⊤ : SimpleGraph (Fin 4)) (Jgraph n) (Jbranch n) ∧ HasMinor (Jgraph n) (⊤ : SimpleGraph (Fin 4)) ∧
      3 ≤ treewidth (Jgraph n) :=
  sorry
set_option backward.proofsInPublic true in
theorem rem_4_8_ii (n : ℕ) (hn : 15 ≤ n) :
    (Jgraph n).Adj (.inr 1) (.inl ⟨0, by omega⟩) ∧ (Jgraph n).Adj (.inr 1) (.inl ⟨4, by omega⟩) ∧
      (Jgraph n).Adj (.inr 1) (.inl ⟨8, by omega⟩) ∧ (Jgraph n).Adj (.inr 1) (.inl ⟨12, by omega⟩) ∧
      4 ≤ (Jgraph n).degree (.inr 1) ∧ 3 < (Jgraph n).maxDegree :=
  sorry

theorem rem_4_8_iii (n : ℕ) (hn : 15 ≤ n) :
    (Jgraph n).Connected ∧ 3 < Fintype.card (Fin n ⊕ Fin 4) ∧ (Jgraph n).egirth = 6 ∧
      (∀ i : Fin n, (∃ i' : Fin n, (Jgraph n).Adj (.inl i) (.inl i')) ∧ ∃ j : Fin 4, (Jgraph n).Adj (.inl i) (.inr j)) ∧
      (∀ j : Fin 4, ∃ i i' : Fin n, i ≠ i' ∧ (Jgraph n).Adj (.inr j) (.inl i) ∧ (Jgraph n).Adj (.inr j) (.inl i')) ∧
      (∀ x, 2 ≤ (Jgraph n).degree x) ∧
      ¬ (∀ x y z, (Jgraph n).Adj x y → (Jgraph n).Adj y z → x ≠ z → (Jgraph n).Adj x z) ∧
      (∀ (S : Set (Fin n ⊕ Fin 4)) (u v : Fin n ⊕ Fin 4), IsSeparator (Jgraph n) S → u ∉ S → v ∉ S →
        v ∉ compMinus (Jgraph n) S u → S ⊆ (Jgraph n).neighborSet v →
        ¬ ((compMinus (Jgraph n) S u).ncard = 1 ∨ (compMinus (Jgraph n) S u ∪ S).ncard ≤ 3)) ∧
      ¬ IsColourDense 3 (Jgraph n) :=
  sorry
set_option backward.proofsInPublic true in
theorem rem_4_8_iv (n : ℕ) (hn : 15 ≤ n) :
    let L : List (Fin n ⊕ Fin 4) := [.inl ⟨0, by omega⟩, .inl ⟨3, by omega⟩, .inl ⟨4, by omega⟩, .inl ⟨9, by omega⟩,
      .inl ⟨6, by omega⟩, .inl ⟨7, by omega⟩, .inl ⟨8, by omega⟩, .inr 1]
    (∃ ρ : Fin n ⊕ Fin 4 ≃ Fin (n + 4), L.map (fun x => (ρ x).val) = [0, 1, 2, 3, 4, 5, 6, 7]) ∧
      (∀ (ρ : Fin n ⊕ Fin 4 ≃ Fin (n + 4)) (c : Fin n ⊕ Fin 4 → ℕ), IsGreedyRel (Jgraph n) ρ c →
        L.map (fun x => (ρ x).val) = [0, 1, 2, 3, 4, 5, 6, 7] → L.map c = [0, 0, 1, 0, 0, 1, 2, 3]) ∧
      4 ≤ grundyNumber (Jgraph n) :=
  sorry

theorem rem_4_8_v (n : ℕ) (hn : 15 ≤ n) :
    Fintype.card (Fin n ⊕ Fin 4) = n + 4 ∧ (Jgraph n).edgeFinset.card = 2 * n - 1 ∧
      2 * (2 * (n : ℝ) - 1) / (n + 4) ≤ mad (Jgraph n) ∧ (3 : ℝ) < 2 * (2 * (n : ℝ) - 1) / (n + 4) :=
  sorry

theorem rem_4_8 (n : ℕ) (hn : 15 ≤ n) :
    2 < treewidth (Jgraph n) ∧ 3 < (Jgraph n).maxDegree ∧ ¬ IsColourDense 3 (Jgraph n) ∧
      3 < grundyNumber (Jgraph n) ∧ 3 < mad (Jgraph n) :=
  sorry

theorem open_1_reduction (lam : ℝ)
    (hlin : ∀ (W : Type) [Fintype W] [DecidableEq W] (I : Instance W), I.g = 0 →
      ∀ α β : W → Fin 4, I.IsGreedy I.x α → I.IsGreedy I.g β →
        ∃ ms, I.IsSeq α ms β ∧ (ms.length : ℝ) ≤ lam * Fintype.card W) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsDegenerate G 2 → (recolGraph G 4).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞) :=
  sorry

theorem open_1_reduction_all_k (hCer : Cited.Cer07Thm522) (lam : ℝ)
    (hlin : ∀ (W : Type) [Fintype W] [DecidableEq W] (I : Instance W), I.g = 0 →
      ∀ α β : W → Fin 4, I.IsGreedy I.x α → I.IsGreedy I.g β →
        ∃ ms, I.IsSeq α ms β ∧ (ms.length : ℝ) ≤ lam * Fintype.card W) :
    CerecedaConjectureOn AllGraphs 2 :=
  sorry

theorem open_1_five_cycle :
    ex8.graph.Adj 0 1 ∧ ex8.graph.Adj 1 3 ∧ ex8.graph.Adj 3 4 ∧ ex8.graph.Adj 4 2 ∧ ex8.graph.Adj 2 0 ∧
    [(0 : Fin 8), 1, 3, 4, 2].Nodup :=
  sorry

theorem open_1_two_moves_fail :
    ex8.NoRoots ∧ ex8.g = 0 ∧ Fintype.card (Fin 8) = 8 ∧ ¬ ex8.graph.IsBipartite ∧
    ∀ α β : Fin 8 → Fin 4, ex8.IsGreedy ex8.x α → ex8.IsGreedy ex8.g β →
      ¬ ∃ ms, ex8.IsSeq α ms β ∧ ∀ v, movesOf ms v ≤ 2 :=
  sorry
set_option backward.proofsInPublic true in
theorem open_2_six_cycle (n p : ℕ) (hp : 2 ≤ p) (i : ℕ) (hi : 1 ≤ i) (hin : i + p + 1 ≤ n) :
    let G := spacedGraph n p (by omega)
    let aj : Fin n ⊕ Fin p := .inr ⟨i % p, Nat.mod_lt _ (by omega)⟩
    let aj1 : Fin n ⊕ Fin p := .inr ⟨(i + 1) % p, Nat.mod_lt _ (by omega)⟩
    let vi : Fin n ⊕ Fin p := .inl ⟨i - 1, by omega⟩
    let vi1 : Fin n ⊕ Fin p := .inl ⟨i, by omega⟩
    let vip1 : Fin n ⊕ Fin p := .inl ⟨i + p, by omega⟩
    let vip : Fin n ⊕ Fin p := .inl ⟨i + p - 1, by omega⟩
    G.Adj aj vi ∧ G.Adj vi vi1 ∧ G.Adj vi1 aj1 ∧ G.Adj aj1 vip1 ∧ G.Adj vip1 vip ∧ G.Adj vip aj ∧
      [aj, vi, vi1, aj1, vip1, vip].Nodup :=
  sorry
set_option backward.proofsInPublic true in
theorem open_2_girth (n p : ℕ) (hp : 2 ≤ p) (hn : p + 2 ≤ n) : (spacedGraph n p (by omega)).egirth ≤ 6 :=
  sorry

theorem open_2_Jgraph_counts (n : ℕ) :
    Fintype.card (Fin n ⊕ Fin 4) = n + 4 ∧ (Jgraph n).edgeFinset.card = 2 * n - 1 ∧
      (9 ≤ n → 3 * ((n : ℝ) + 2) / 2 < 2 * n - 1) :=
  sorry

theorem open_3_limits :
    Filter.Tendsto (fun n : ℕ => (2 * n * (n + 1) : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 2) ∧
    Filter.Tendsto (fun N : ℕ => ((N : ℝ) - 7) ^ 2 / 8 / (N : ℝ) ^ 2) Filter.atTop (nhds (1 / 8)) :=
  sorry

theorem thm_1_2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hdeg : IsDegenerate G 2) :
    (recolGraph G 4).Connected ∧
      (recolGraph G 4).ediam ≤ ((2 * Fintype.card V * (Fintype.card V + 1) : ℕ) : ℕ∞) :=
  sorry

theorem intro_Jgraph_in_no_class (n : ℕ) (hn : 15 ≤ n) :
    (Jgraph n).IsBipartite ∧ IsDegenerate (Jgraph n) 2 ∧ (Jgraph n).egirth = 6 ∧
      2 < treewidth (Jgraph n) ∧ 3 < (Jgraph n).maxDegree ∧ ¬ IsColourDense 3 (Jgraph n) ∧
      3 < grundyNumber (Jgraph n) ∧ 3 < mad (Jgraph n) :=
  sorry

theorem intro_Jgraph_best_order (n : ℕ) :
    (recolGraph (Jgraph n) 4).ediam ≤ ((2 * (n + 4) * (n + 4 + 1) : ℕ) : ℕ∞) ∧
      (29 ≤ n → (((n + 4 : ℕ) : ℝ) - 33) ^ 2 / 128 ≤ ((recolGraph (Jgraph n) 4).diam : ℝ)) :=
  sorry

theorem abstract_steps {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hdeg : IsDegenerate G 2) :
    ∃ (ρ : V ≃ Fin (Fintype.card V)) (γ : V → Fin 4), IsDegOrder G 2 ρ ∧
      (∀ v, IsLeastFree univ ((laterNbrs G ρ v).image γ) (γ v)) ∧
      ∀ c : V → Fin 4, IsProperFn G c → ∃ steps : List (List (V × Fin 4)),
        steps.length = Fintype.card V ∧ IsSeq G (fun _ => univ) c steps.flatten γ ∧
        (∀ ms ∈ steps, ∀ v, movesOf ms v ≤ 2) ∧
        ∀ t (ht : t < Fintype.card V), ∀ m ∈ steps.getD t [], m.1 ∈ cone G ρ (ρ.symm ⟨t, ht⟩) :=
  sorry

theorem cereceda_bipartite_two_degenerate :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → IsDegenerate G 2 →
        (recolGraph G 4).Connected ∧ (recolGraph G 4).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞) :=
  sorry

theorem cereceda_bipartite_two_degenerate_all_k (hCer : Cited.Cer07Thm522) :
    ∀ k : ℕ, 4 ≤ k → ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → IsDegenerate G 2 →
        (recolGraph G k).Connected ∧ (recolGraph G k).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞) :=
  sorry

theorem cereceda_conjecture_on_class (hCer : Cited.Cer07Thm522) : ∀ d : ℕ, 1 ≤ d → CerecedaConjectureOn BipTwoDegenerate d :=
  sorry

theorem intro_planar_bipartite_deduction (hCer : Cited.Cer07Thm522) (hBH : Cited.BH22Thm1Quadratic)
    (Cls : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop)
    (hcls : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Cls V G →
      G.IsBipartite ∧ IsDegenerate G 3)
    (hbh2 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Cls V G →
      (recolGraph G 5).ediam ≤ ((4 * Fintype.card V ^ 2 : ℕ) : ℕ∞)) :
    ∀ d : ℕ, 1 ≤ d → CerecedaConjectureOn Cls d :=
  sorry

theorem intro_planar_known_cases (hCer : Cited.Cer07Thm522) (hBH : Cited.BH22Thm1Quadratic)
    (Cls : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop)
    (hcls : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Cls V G →
      G.IsBipartite ∧ IsDegenerate G 3)
    (hbh2 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Cls V G →
      (recolGraph G 5).ediam ≤ ((4 * Fintype.card V ^ 2 : ℕ) : ℕ∞)) :
    ∀ d k : ℕ, 1 ≤ d → d + 2 ≤ k → (d, k) ≠ (2, 4) → ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], Cls V G → IsDegenerate G d →
        (recolGraph G k).ediam ≤ ((C * Fintype.card V ^ 2 : ℕ) : ℕ∞) :=
  sorry

theorem open_2_planar_girth6
    (Cls : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop)
    (hcls : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Cls V G →
      IsDegenerate G 2) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Cls V G → G.IsBipartite →
      (recolGraph G 4).ediam ≤ ((2 * Fintype.card V * (Fintype.card V + 1) : ℕ) : ℕ∞) :=
  sorry

private theorem prop_1_3_lforms :
    (∀ n : ℕ, 5 ≤ n →
      (Hgraph n).IsBipartite ∧ IsStraightLinePlanar (Hgraph n) ∧
      IsDegenerate (Hgraph n) 2 ∧ ¬ IsDegenerate (Hgraph n) 1 ∧
      Fintype.card (Fin n ⊕ Fin 2) = n + 2 ∧
      ((((n + 2 : ℕ) : ℝ) - 7) ^ 2 / 8 ≤ ((recolGraph (Hgraph n) 4).diam : ℝ))) ∧
    (∀ n : ℕ, 29 ≤ n →
      (Jgraph n).IsBipartite ∧ IsDegenerate (Jgraph n) 2 ∧ ¬ IsDegenerate (Jgraph n) 1 ∧
      (Jgraph n).egirth = 6 ∧ Fintype.card (Fin n ⊕ Fin 4) = n + 4 ∧
      ((((n + 4 : ℕ) : ℝ) - 33) ^ 2 / 128 ≤ ((recolGraph (Jgraph n) 4).diam : ℝ))) :=
  sorry

private theorem prop_1_3_connected :
    (∀ n : ℕ, 5 ≤ n → (recolGraph (Hgraph n) 4).Connected) ∧
      ∀ n : ℕ, 29 ≤ n → (recolGraph (Jgraph n) 4).Connected :=
  sorry

theorem prop_1_3 :
    (∀ n : ℕ, 7 ≤ n → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsBipartite ∧ IsStraightLinePlanar G ∧ IsDegenerate G 2 ∧ ¬ IsDegenerate G 1 ∧
        (recolGraph G 4).Connected ∧ ((n : ℝ) - 7) ^ 2 / 8 ≤ ((recolGraph G 4).diam : ℝ)) ∧
    (∀ n : ℕ, 33 ≤ n → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsBipartite ∧ IsDegenerate G 2 ∧ ¬ IsDegenerate G 1 ∧ G.egirth = 6 ∧
        (recolGraph G 4).Connected ∧ ((n : ℝ) - 33) ^ 2 / 128 ≤ ((recolGraph G 4).diam : ℝ)) :=
  sorry

theorem open_3_rho_upper (n : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V = n) (hbip : G.IsBipartite) (hdeg : IsDegenerate G 2) :
    (recolGraph G 4).ediam ≤ ((2 * n ^ 2 + 2 * n : ℕ) : ℕ∞) :=
  sorry

theorem open_3_rho_lower (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsBipartite ∧ IsDegenerate G 2 ∧
        (n : ℝ) ^ 2 / 8 - 2 * n ≤ ((recolGraph G 4).diam : ℝ) :=
  sorry

end Cereceda
