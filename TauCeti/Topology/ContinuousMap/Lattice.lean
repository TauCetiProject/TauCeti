/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Lattice

/-! # Pointwise disjointness of continuous functions -/

public section

namespace ContinuousMap

/-- Two nonnegative continuous functions have infimum zero if one vanishes at each point. -/
theorem inf_eq_zero_of_forall_eq_zero_or {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [SemilatticeInf E] [ContinuousInf E] [Zero E]
    {f g : C(X, E)} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ∀ x, f x = 0 ∨ g x = 0) : f ⊓ g = 0 := by
  ext x
  rw [ContinuousMap.inf_apply, zero_apply]
  rcases h x with hx | hx
  · rw [hx]
    exact inf_eq_left.mpr (by simpa only [zero_apply] using ContinuousMap.le_def.1 hg x)
  · rw [hx]
    exact inf_eq_right.mpr (by simpa only [zero_apply] using ContinuousMap.le_def.1 hf x)

end ContinuousMap
