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
  obtain ⟨a, b, _, rfl⟩ := hU
  refine ⟨?_, isOpen_Ioo.preimage continuous_subtypeVal⟩
  -- Neither endpoint belongs to the subspace, so the closed interval has the same trace.
  have he : (Subtype.val (p := Irrational)) ⁻¹' Ioo (a : ℝ) b =
      Subtype.val ⁻¹' Icc (a : ℝ) b := by
    ext x
    exact ⟨fun h ↦ Ioo_subset_Icc_self h, fun h ↦
      ⟨lt_of_le_of_ne h.1 (x.property.ne_rat a).symm, lt_of_le_of_ne h.2 (x.property.ne_rat b)⟩⟩
  rw [he]
  exact isClosed_Icc.preimage continuous_subtypeVal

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
