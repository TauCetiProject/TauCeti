/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PL.Map
import Mathlib.Tactic.TypeStar

/-!
# The initial affine piece of a PL map on a closed interval

Precomposing a PL map on `[0, r]` with absolute value (`TauCeti.isPLOn_abs`) gives
a PL map on `[-r, r]`. The two-sided theorem `TauCeti.IsPLOn.exists_eqOn_Icc`
then gives an affine piece on the positive side of zero. This supplies the initial
straight segment in the local half-plane model for proper arcs in TeichmullerGeometry §0.0d.
-/

public section

open Set

namespace TauCeti

/-- A piecewise-linear map on `[0, r]` with `0 < r` agrees with a continuous affine map
on `[0, ε]` for some `0 < ε ≤ r`. -/
theorem IsPLOn.exists_eqOn_initial_interval {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {g : ℝ → F} {r : ℝ} (hg : IsPLOn g (Icc 0 r)) (hr : 0 < r) :
    ∃ ε > 0, ε ≤ r ∧ ∃ B : ℝ →ᴬ[ℝ] F, EqOn g B (Icc 0 ε) := by
  have h_abs : MapsTo (fun x : ℝ => |x|) (Icc (-r) r) (Icc 0 r) :=
    fun x hx => ⟨abs_nonneg x, abs_le.mpr hx⟩
  obtain ⟨ε, hε, -, B, -, hB⟩ :=
    (hg.comp (isPLOn_abs _) h_abs.subset_preimage).exists_eqOn_Icc
      (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)
  rw [zero_add] at hB
  refine ⟨min ε r, lt_min hε hr, min_le_right _ _, B, ?_⟩
  intro x hx
  simpa only [Function.comp_apply, abs_of_nonneg hx.1]
    using hB.mono (Icc_subset_Icc_right (min_le_left ε r)) hx

end TauCeti
