/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Lattice

/-!
# Order topology and inversion in an ordered group with zero

When zero is the least element, the units form an interval. In particular, the ordered
subgroup criteria for discreteness apply to value groups inside the units of `ℝ≥0` with
their usual units topology.

If binary suprema are continuous and inversion is continuous away from zero, cutting off below at
any `c > 0` makes the inverse `x ↦ (c ⊔ x)⁻¹` continuous everywhere
(`TauCeti.continuous_inv_const_sup`).
-/

public section

/-- If `G` carries its order topology, zero is least and inversion is continuous away from
zero, then the units topology on `Gˣ` agrees with its order topology. -/
instance Units.instOrderTopology {G : Type*} [GroupWithZero G] [LinearOrder G] [IsBotZeroClass G]
    [TopologicalSpace G] [OrderTopology G] [ContinuousInv₀ G] : OrderTopology Gˣ := by
  have h : StrictMono (Units.val : Gˣ → G) := fun _ _ ↦ Units.val_lt_val.mpr
  refine ⟨Units.isEmbedding_val₀.eq_induced.trans (h.induced_topology_eq_preorder ?_)⟩
  have hr : Set.range (Units.val : Gˣ → G) = Set.Ioi 0 := by
    ext x
    simp [Set.mem_range, Units.exists_iff_ne_zero (p := (· = x)), pos_iff_ne_zero]
  rw [hr]
  infer_instance

/-- If binary suprema are continuous and inversion is continuous away from zero, then the inverse
of `c ⊔ x` is continuous in `x` for every `c > 0`. At `c = 0` this fails on `ℝ`, where the inverse
of `0 ⊔ x` is unbounded near zero. -/
theorem TauCeti.continuous_inv_const_sup {K : Type*} [Zero K] [Inv K] [SemilatticeSup K]
    [TopologicalSpace K] [ContinuousSup K] [ContinuousInv₀ K] {c : K} (hc : 0 < c) :
    Continuous (fun x : K ↦ (c ⊔ x)⁻¹) :=
  (continuous_const.sup continuous_id).inv₀ fun _ ↦ (hc.trans_le le_sup_left).ne'
