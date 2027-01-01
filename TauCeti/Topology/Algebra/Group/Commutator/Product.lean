/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Constructions
public import TauCeti.GroupTheory.Commutator.Product
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuity of the ordered commutator product

For a topological group `G`, the ordered commutator product
`TauCeti.commutatorProduct g : (Fin g → G × G) → G` is continuous.

## Main results

* `TauCeti.continuous_commutatorProduct`: the ordered commutator product is continuous.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The ordered commutator product `commutatorProduct g` on a topological group is continuous. -/
theorem continuous_commutatorProduct (g : ℕ) : Continuous (commutatorProduct (G := G) g) := by
  simp_rw [funext (commutatorProduct_apply (G := G) (g := g)), List.ofFn_eq_map]
  refine continuous_list_prod (List.finRange g) fun j _ => ?_
  have hA : Continuous fun x : Fin g → G × G => (x j).1 := continuous_fst.comp (continuous_apply j)
  have hB : Continuous fun x : Fin g → G × G => (x j).2 := continuous_snd.comp (continuous_apply j)
  exact ((hA.mul hB).mul hA.inv).mul hB.inv

end TauCeti
