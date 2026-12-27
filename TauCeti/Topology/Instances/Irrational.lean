/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.Instances.NatNat.Characterization

/-!
# The irrational numbers as Baire space

Intervals with rational endpoints restrict to a clopen basis on the irrationals.
Together with the density of both the rationals and the irrationals, this lets us apply
the Alexandrov–Urysohn characterization to identify the space of irrationals with
Baire space (`TauCeti.nonempty_homeomorph_irrational_baire`).

## References

* A. Tserunyan, *Introduction to descriptive set theory*, Corollary 5.5.
-/

public section

open Set TopologicalSpace

/-- The subspace of irrational numbers is zero-dimensional. -/
instance Irrational.instZeroDimensionalSpace : ZeroDimensionalSpace {x : ℝ // Irrational x} := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (isTopologicalBasis_subtype Real.isTopologicalBasis_Ioo_rat Irrational)
  rintro _ ⟨U, hU, rfl⟩
  simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hU
  obtain ⟨a, b, hab, rfl⟩ := hU
  refine isClopen_preimage_val (v := {x : ℝ | Irrational x}) isOpen_Ioo ?_
  rw [frontier_Ioo (Rat.cast_lt.2 hab), disjoint_insert_left, disjoint_singleton_left]
  exact ⟨a.not_irrational, b.not_irrational⟩

/-- The irrational numbers are homeomorphic to Baire space. -/
theorem TauCeti.nonempty_homeomorph_irrational_baire :
    Nonempty ({x : ℝ // Irrational x} ≃ₜ (ℕ → ℕ)) := by
  have : PolishSpace {x : ℝ // Irrational x} := IsGδ.setOfPred_irrational.polishSpace
  have : Nonempty {x : ℝ // Irrational x} := dense_irrational.nonempty.to_subtype
  refine nonempty_homeomorph_baire fun _ hK ↦
    dense_irrational.isDenseInducing_val.interior_compact_eq_empty ?_ hK
  rw [Subtype.range_val]
  refine Dense.mono ?_ (Rat.denseRange_cast (𝕜 := ℝ))
  exact fun _ ⟨q, hq⟩ hx ↦ Irrational.ne_rat hx q hq.symm
