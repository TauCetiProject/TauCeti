/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Instances.ZMultiples
import TauCeti.Data.Rat.ZMultiples

/-!
# Discrete subgroups of the rationals in the reals

A finitely generated subgroup of the reals consisting of rational numbers is discrete.
This applies to the real coordinates of charges defined on a lattice even when no common
denominator is specified.
-/

public section

/-- A finitely generated subgroup of the reals with only rational elements is discrete. -/
theorem AddSubgroup.discreteTopology_of_forall_rat (H : AddSubgroup ℝ) [IsAddFG H]
    (hH : ∀ x ∈ H, ∃ q : ℚ, x = q) : DiscreteTopology H := by
  choose q hq using fun x : H ↦ hH x x.property
  let f : H →+ ℚ := .mk' q fun x y ↦ Rat.cast_injective (α := ℝ) (by
    rw [Rat.cast_add, ← hq, ← hq, ← hq, AddSubgroup.coe_add])
  obtain ⟨d, _, hd⟩ := (f.range.fg_toIntSubmodule_iff.mpr
    inferInstance).exists_le_zmultiples_inv_natCast
  have h : H ≤ AddSubgroup.zmultiples (d : ℝ)⁻¹ := by
    rintro x hx
    have hm : q ⟨x, hx⟩ ∈ AddSubgroup.zmultiples (d : ℚ)⁻¹ := hd ⟨⟨x, hx⟩, rfl⟩
    have hmap := AddSubgroup.mem_map_of_mem (Rat.castHom ℝ).toAddMonoidHom hm
    simpa [← hq] using hmap
  have hdisc : DiscreteTopology (AddSubgroup.zmultiples (d : ℝ)⁻¹) := inferInstance
  exact hdisc.of_subset h
