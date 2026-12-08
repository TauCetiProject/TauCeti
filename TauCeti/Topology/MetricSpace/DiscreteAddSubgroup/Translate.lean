/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Translates of a discrete additive subgroup

A translate `t + L` of a discrete additive subgroup `L` of a proper normed group meets a bounded
set `s` in finitely many points: translating by `-t` turns these points into the points of `L` in
the bounded set `-t + s` (`AddSubgroup.finite_inter`). This makes sums over a translated lattice of
a function with bounded support finite sums.

## Main results

* `AddSubgroup.finite_setOf_add_mem`: `{ℓ ∈ L | t + ℓ ∈ s}` is finite for bounded `s`.
-/

public section

open Bornology

namespace AddSubgroup

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- A translate `t + L` of a discrete additive subgroup of a proper normed group meets a bounded
set in finitely many points. -/
theorem finite_setOf_add_mem (L : AddSubgroup E) [DiscreteTopology L] {s : Set E}
    (hs : IsBounded s) (t : E) : {ℓ : L | t + (ℓ : E) ∈ s}.Finite := by
  refine ((L.finite_inter (hs.vadd (-t))).preimage Subtype.val_injective.injOn).subset
    fun ℓ hℓ ↦ ⟨?_, ℓ.property⟩
  exact ⟨t + ℓ, hℓ, by simp⟩

end AddSubgroup
