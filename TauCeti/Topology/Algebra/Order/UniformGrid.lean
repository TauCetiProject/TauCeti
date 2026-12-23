/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Testing periodic conditions on uniform grids

In an Archimedean ordered field with positive period `T`, the points `T * k.val / N`
with `k : ZMod N` sample one period. A closed periodic condition holds everywhere if it
holds on grids of arbitrarily large size.
-/

public section

open Filter Set Topology

/-- A closed periodic condition can be tested on any unbounded family of uniform grids. -/
theorem Function.Periodic.forall_of_frequently_forall_grid {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] [TopologicalSpace R]
    [OrderTopology R] {P : R → Prop} {T : R}
    (hP : Function.Periodic P T) (hT : 0 < T) (hc : IsClosed {x | P x})
    (h : ∃ᶠ N : ℕ in atTop, ∀ k : ZMod N, P (T * k.val / N)) : ∀ x, P x := by
  let := Archimedean.floorRing R
  intro x
  obtain ⟨y, hy, hxy⟩ := hP.exists_mem_Ico₀ hT x
  rw [hxy]
  have hy₀ := div_nonneg hy.1 hT.le
  have hlim : Tendsto (fun N : ℕ ↦ T * (⌊y / T * N⌋₊ : R) / N) atTop (𝓝 y) := by
    simpa only [Function.comp_def, ← mul_div_assoc, mul_div_cancel₀ _ hT.ne'] using
      ((tendsto_nat_floor_mul_div_atTop hy₀).comp tendsto_natCast_atTop_atTop).const_mul T
  refine hc.mem_of_frequently_of_tendsto ?_ hlim
  refine (h.and_eventually (eventually_gt_atTop 0)).mono fun N ⟨hN, hpos⟩ ↦ ?_
  have hlt : ⌊y / T * N⌋₊ < N :=
    (Nat.floor_lt (mul_nonneg hy₀ (Nat.cast_nonneg N))).2
      (mul_lt_of_lt_one_left (Nat.cast_pos.2 hpos) ((div_lt_one hT).2 hy.2))
  simpa only [ZMod.val_cast_of_lt hlt, mem_ofPred_eq] using hN (⌊y / T * N⌋₊ : ℕ)
