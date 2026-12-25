/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Units
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.Group.Units

/-!
# The identity component of the real unit group

The positive units of `ℝ` form the identity component of the real unit group. This file provides
their openness and preconnectedness and identifies `Subgroup.connectedComponentOfOne ℝˣ` with
`Units.posSubgroup ℝ`; so two real units lie in the same connected component exactly when they
have the same sign (`Units.mem_connectedComponent_iff_mul_pos_real`).
-/

public section

open Set

namespace Units

/-- The positive real units form an open subgroup. -/
theorem isOpen_posSubgroup_real : IsOpen (Units.posSubgroup ℝ : Set ℝˣ) := by
  rw [Units.coe_posSubgroup]
  exact isOpen_Ioi.preimage Units.continuous_val

/-- The positive real units form a preconnected set. -/
theorem isPreconnected_posSubgroup_real :
    IsPreconnected (Units.posSubgroup ℝ : Set ℝˣ) := by
  rw [Units.coe_posSubgroup]
  exact isPreconnected_Ioi.preimage_units_val (by simp : (0 : ℝ) ∉ Set.Ioi 0)

/-- The positive real units are the identity component of the real unit group. -/
theorem connectedComponentOfOne_real :
    Subgroup.connectedComponentOfOne ℝˣ = Units.posSubgroup ℝ := by
  apply le_antisymm
  · exact Subgroup.connectedComponentOfOne_le_of_isOpen isOpen_posSubgroup_real
  · intro u hu
    exact isPreconnected_posSubgroup_real.subset_connectedComponent (by simp) hu

/-- **The connected components of the real unit group**: two real units lie in the same connected
component exactly when they have the same sign. -/
theorem mem_connectedComponent_iff_mul_pos_real {u v : ℝˣ} :
    v ∈ connectedComponent u ↔ 0 < (u : ℝ) * v := by
  -- The carrier of `Subgroup.connectedComponentOfOne ℝˣ` is `connectedComponent 1` by definition.
  have h1 : connectedComponent (1 : ℝˣ) = Units.posSubgroup ℝ :=
    congrArg SetLike.coe connectedComponentOfOne_real
  rw [← mul_one u, ← smul_connectedComponent, Set.mem_smul_set_iff_inv_smul_mem, h1, smul_eq_mul,
    SetLike.mem_coe, Units.mem_posSubgroup, Units.val_mul, Units.val_inv_eq_inv_val, mul_one,
    mul_pos_iff, mul_pos_iff, _root_.inv_pos, _root_.inv_lt_zero]

end Units
