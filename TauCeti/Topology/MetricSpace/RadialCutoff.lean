/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Radial localization of real functions on metric spaces

A squared radial cutoff vanishing outside a bounded ball yields a global
negative minimum when the function is negative at the center.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Metric Set

namespace TauCeti

/-- Multiply a real function by a squared cutoff of its normalized squared distance from `p`. -/
def sqRadialCutoffMul {M : Type*} [PseudoMetricSpace M] (χ : ℝ → ℝ)
    (p : M) (A : ℝ) (R : M → ℝ) (x : M) : ℝ :=
  χ (dist p x ^ 2 / A ^ 2) ^ 2 * R x

/-- The evaluation formula for a squared radial cutoff times a function. -/
theorem sqRadialCutoffMul_apply {M : Type*} [PseudoMetricSpace M] (χ : ℝ → ℝ)
    (p : M) (A : ℝ) (R : M → ℝ) (x : M) :
    sqRadialCutoffMul χ p A R x = χ (dist p x ^ 2 / A ^ 2) ^ 2 * R x :=
  (rfl)

/-- A continuous squared radial cutoff preserves continuity. -/
theorem continuous_sqRadialCutoffMul {M : Type*} [PseudoMetricSpace M] {χ : ℝ → ℝ}
    {p : M} {A : ℝ} {R : M → ℝ} (hχ : Continuous χ) (hR : Continuous R) :
    Continuous (sqRadialCutoffMul χ p A R) :=
  ((hχ.comp ((continuous_const.dist continuous_id).pow 2 |>.div_const (A ^ 2))).pow 2).mul hR

/-- At the center, the cutoff factor is the square of its value at zero. -/
@[simp]
theorem sqRadialCutoffMul_self {M : Type*} [PseudoMetricSpace M] (χ : ℝ → ℝ)
    (p : M) (A : ℝ) (R : M → ℝ) :
    sqRadialCutoffMul χ p A R p = χ 0 ^ 2 * R p := by
  simp [sqRadialCutoffMul_apply]

/-- The localized function vanishes wherever the cutoff vanishes. -/
theorem sqRadialCutoffMul_eq_zero {M : Type*} [PseudoMetricSpace M] {χ : ℝ → ℝ}
    {p y : M} {A : ℝ} {R : M → ℝ} (hχ : χ (dist p y ^ 2 / A ^ 2) = 0) :
    sqRadialCutoffMul χ p A R y = 0 := by
  simp [sqRadialCutoffMul_apply, hχ]

/-- The localized function agrees with the original function wherever the cutoff is one. -/
theorem sqRadialCutoffMul_eq_self {M : Type*} [PseudoMetricSpace M] {χ : ℝ → ℝ}
    {p y : M} {A : ℝ} {R : M → ℝ} (hχ : χ (dist p y ^ 2 / A ^ 2) = 1) :
    sqRadialCutoffMul χ p A R y = R y := by
  simp [sqRadialCutoffMul_apply, hχ]

/-- A normalized continuous cutoff vanishing on `[2, ∞)` yields a negative global minimum
on a proper metric space when the function is negative at the center. -/
theorem exists_isMinOn_sqRadialCutoffMul {M : Type*} [PseudoMetricSpace M] [ProperSpace M]
    {p : M} {A : ℝ} (hA : 0 < A) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ₀ : χ 0 = 1) (hχ₂ : ∀ t, 2 ≤ t → χ t = 0)
    {R : M → ℝ} (hR : Continuous R) (hp : R p < 0) :
    ∃ x : M, IsMinOn (sqRadialCutoffMul χ p A R) univ x ∧
      sqRadialCutoffMul χ p A R x ≤ R p ∧ R x < 0 ∧ dist p x < 2 * A := by
  let : Nonempty M := ⟨p⟩
  have houtside (y : M) (hy : 2 * A ≤ dist p y) : sqRadialCutoffMul χ p A R y = 0 := by
    have hnonneg : 0 ≤ 2 * A := by positivity
    have hsquare := pow_le_pow_left₀ hnonneg hy 2
    have hratio : 2 ≤ dist p y ^ 2 / A ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hA)).mpr (by nlinarith only [hsquare, sq_nonneg A])
    exact sqRadialCutoffMul_eq_zero (hχ₂ _ hratio)
  have hsupp : HasCompactSupport (sqRadialCutoffMul χ p A R) :=
    HasCompactSupport.intro (isCompact_closedBall p (2 * A)) fun y hy ↦ by
      rw [mem_closedBall, dist_comm, not_le] at hy
      exact houtside y hy.le
  obtain ⟨x, hx⟩ := (continuous_sqRadialCutoffMul hχ hR).exists_forall_le_of_hasCompactSupport hsupp
  have hxval : sqRadialCutoffMul χ p A R x ≤ R p := by
    simpa only [sqRadialCutoffMul_self, hχ₀, one_pow, one_mul] using hx p
  have hxneg := hxval.trans_lt hp
  have hdist : dist p x < 2 * A :=
    lt_of_not_ge fun h ↦ hxneg.ne (houtside x h)
  exact ⟨x, isMinOn_univ_iff.mpr hx, hxval, neg_of_mul_neg_right hxneg (sq_nonneg _), hdist⟩

end TauCeti
