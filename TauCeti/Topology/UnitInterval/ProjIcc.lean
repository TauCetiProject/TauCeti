/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc

/-!
# Neighbourhoods of the ends of the unit interval, read on the real line

The projection `Set.projIcc 0 1` of the real line onto the unit interval is constant on `(-∞, 0]`
and on `[1, ∞)`. So a property which holds near `0` in the unit interval holds for the projection of
every real number below some positive bound (`Filter.Eventually.exists_forall_lt_projIcc`), and
similarly near `1` (`Filter.Eventually.exists_forall_gt_projIcc`). For a map of the unit interval
which is constant near an end, this says that its extension to the real line is constant beyond a
point inside the interval.

Concatenations run through their two pieces at the parameters `2 * t` and `2 * t - 1`, projected to
the unit interval. The lemmas `unitInterval.tendsto_projIcc_two_mul_zero`,
`unitInterval.tendsto_projIcc_two_mul_half`, `unitInterval.tendsto_projIcc_two_mul_sub_one_half` and
`unitInterval.tendsto_projIcc_two_mul_sub_one_one` give the limits of these parameters at the two
ends and at the junction.
-/

public section

open Filter Set Topology

/-- A property which holds near `0` in the unit interval holds for the projections of all real
numbers below some positive bound. -/
theorem Filter.Eventually.exists_forall_lt_projIcc {p : unitInterval → Prop}
    (h : ∀ᶠ t in 𝓝 0, p t) :
    ∃ ε > 0, ∀ u : ℝ, u < ε → p (projIcc 0 1 zero_le_one u) := by
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.1
    ((continuous_projIcc.tendsto' (0 : ℝ) (0 : unitInterval) (projIcc_left _)).eventually h)
  refine ⟨ε, hε, fun u hlt ↦ ?_⟩
  rcases le_or_gt u 0 with h₀ | h₀
  · rw [projIcc_of_le_left _ h₀]
    exact h.self_of_nhds
  · exact hu (by rwa [Real.dist_0_eq_abs, abs_of_pos h₀])

/-- A property which holds near `1` in the unit interval holds for the projections of all real
numbers above some bound less than `1`. -/
theorem Filter.Eventually.exists_forall_gt_projIcc {p : unitInterval → Prop}
    (h : ∀ᶠ t in 𝓝 1, p t) :
    ∃ ε > 0, ∀ u : ℝ, 1 - ε < u → p (projIcc 0 1 zero_le_one u) := by
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.1
    ((continuous_projIcc.tendsto' (1 : ℝ) (1 : unitInterval) (projIcc_right _)).eventually h)
  refine ⟨ε, hε, fun u hlt ↦ ?_⟩
  rcases le_or_gt 1 u with h₁ | h₁
  · rw [projIcc_of_right_le _ h₁]
    exact h.self_of_nhds
  · exact hu (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

namespace unitInterval

/-- The projected parameter `2 * t` of the first half of a concatenation tends to `0` at `0`. -/
theorem tendsto_projIcc_two_mul_zero :
    Tendsto (fun t : unitInterval ↦ projIcc (0 : ℝ) 1 zero_le_one (2 * t)) (𝓝 0) (𝓝 0) :=
  (continuous_projIcc.comp (by fun_prop)).tendsto' _ _ (by simp)

/-- The projected parameter `2 * t` of the first half of a concatenation tends to `1` at the
junction. -/
theorem tendsto_projIcc_two_mul_half :
    Tendsto (fun t : unitInterval ↦ projIcc (0 : ℝ) 1 zero_le_one (2 * t)) (𝓝 half) (𝓝 1) :=
  (continuous_projIcc.comp (by fun_prop)).tendsto' _ _ (by simp)

/-- The projected parameter `2 * t - 1` of the second half of a concatenation tends to `0` at the
junction. -/
theorem tendsto_projIcc_two_mul_sub_one_half :
    Tendsto (fun t : unitInterval ↦ projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1)) (𝓝 half) (𝓝 0) :=
  (continuous_projIcc.comp (by fun_prop)).tendsto' _ _ (by simp)

/-- The projected parameter `2 * t - 1` of the second half of a concatenation tends to `1` at
`1`. -/
theorem tendsto_projIcc_two_mul_sub_one_one :
    Tendsto (fun t : unitInterval ↦ projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1)) (𝓝 1) (𝓝 1) :=
  (continuous_projIcc.comp (by fun_prop)).tendsto' _ _ (by norm_num)

end unitInterval
