/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Data.Real.Supremum

/-!
# The ratio of the suprema of two asymptotic functions

Let `u` and `v` be real functions with `v = u + o(u)` where `u` is small. If the suprema of `u` over
sets `S i` tend to zero, then the suprema of `v` over the same sets are asymptotic to them: their
ratio tends to one (`TauCeti.tendsto_sSup_image_div_sSup_image`).
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **Suprema of asymptotic functions have ratio tending to one.** Suppose that for every `ε > 0`
there is `δ > 0` such that `|v p - u p| ≤ ε * u p` for the points `p` of the sets `S i` with
`u p < δ`. If `sup_{S i} u` is eventually positive and tends to zero, then
`sup_{S i} v / sup_{S i} u` tends to one. -/
theorem tendsto_sSup_image_div_sSup_image {ι P : Type*} {l : Filter ι} {S : ι → Set P}
    {u v : P → ℝ}
    (huv : ∀ ε > 0, ∃ δ > 0, ∀ i, ∀ p ∈ S i, u p < δ → |v p - u p| ≤ ε * u p)
    (hS : Tendsto (fun i ↦ sSup (u '' S i)) l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < sSup (u '' S i)) :
    Tendsto (fun i ↦ sSup (v '' S i) / sSup (u '' S i)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := huv (ε / 2) (half_pos hε)
  filter_upwards [hpos, hS.eventually (gt_mem_nhds hδ)] with i hi hiδ
  -- A positive supremum of reals is that of a set bounded above.
  have hbdd : BddAbove (u '' S i) := by
    by_contra h
    exact hi.ne' (Real.sSup_of_not_bddAbove h)
  have hle : ∀ p ∈ S i, u p ≤ sSup (u '' S i) := fun p hp ↦ le_csSup hbdd (mem_image_of_mem _ hp)
  have hab : |sSup (v '' S i) - sSup (u '' S i)| ≤ ε / 2 * sSup (u '' S i) :=
    Real.abs_sSup_image_sub_sSup_image_le_of_abs_le (by positivity) fun p hp ↦
      (h i p hp ((hle p hp).trans_lt hiδ)).trans
        (mul_le_mul_of_nonneg_left (hle p hp) (by positivity))
  rw [Real.dist_eq, div_sub_one hi.ne', abs_div, abs_of_pos hi, div_lt_iff₀ hi]
  exact hab.trans_lt (by gcongr; exact half_lt_self hε)

end TauCeti
