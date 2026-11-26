module

/-
Cereceda/Defs/Degeneracy.lean — the degeneracy of a graph, for Cereceda's form of
Conjecture 1.1.
Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

TRUST SURFACE (in the paper): "The degeneracy of a graph is the least d for which it is d-degenerate."
-/
public import Cereceda.Defs.Basic

@[expose] public section

namespace Cereceda

variable {V : Type} [Fintype V]

/-- The degeneracy of `G`: the least `d` for which `G` is `d`-degenerate (`IsDegenerate`). Every
finite graph is `d`-degenerate for `d` = its number of vertices, so the set is nonempty and the infimum is attained. -/
noncomputable def degeneracy (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {d | IsDegenerate G d}

end Cereceda
