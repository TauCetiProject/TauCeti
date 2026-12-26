/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Antilipschitz
import Mathlib.Tactic.Linarith

/-!
# A quasi-geodesic line requiring additive error

The map `t ↦ t + sin t` stays within distance one of the identity. The displacements at
opposite extrema of sine give sharp additive error two at multiplicative constant one.
At small scales the derivative vanishes at π, ruling out any purely multiplicative bound.
-/

public section

open Real

namespace Metric

/-- At multiplicative constant one, the optimal additive error for the sine perturbation
of the identity is two. -/
theorem quasiIsometricEmbeddingWith_one_add_sin_iff {C : ℝ} :
    QuasiIsometricEmbeddingWith 1 C (fun t : ℝ ↦ t + sin t) ↔ 2 ≤ C := by
  constructor
  · intro h
    have h' := h.dist_le (π / 2) (-(π / 2))
    simp only [Real.dist_eq, sin_neg, sin_pi_div_two, one_mul, sub_neg_eq_add,
      abs_of_pos (show 0 < π / 2 + π / 2 by linarith [pi_pos])] at h'
    linarith [le_abs_self (π / 2 + 1 - (-(π / 2) + -1))]
  · intro h
    have hd (x : ℝ) : dist (x + sin x) x ≤ 1 := by
      simpa only [Real.dist_eq, add_sub_cancel_left] using abs_sin_le_one x
    refine ⟨⟨le_rfl, by linarith, fun x y ↦ ?_⟩, fun x y ↦ ?_⟩
    · linarith [dist_triangle4 (x + sin x) x y (y + sin y), hd x, hd y, dist_comm y (y + sin y)]
    · rw [inv_one, one_mul]
      linarith [dist_triangle4 x (x + sin x) (y + sin y) y, hd x, hd y, dist_comm x (x + sin x)]

/-- No multiplicative constant alone makes the sine perturbation a quasi-geodesic. -/
theorem not_quasiIsometricEmbeddingWith_add_sin_zero (L : ℝ) :
    ¬ QuasiIsometricEmbeddingWith L 0 (fun t : ℝ ↦ t + sin t) := by
  intro h
  have hd : HasDerivAt (fun t : ℝ ↦ t + sin t) 0 π := by
    simpa using (hasDerivAt_id' π).fun_add (hasDerivAt_sin π)
  have hb := hd.hasFDerivAt.norm_le_mul_norm_apply_of_eventually (Λ := L)
    (Filter.Eventually.of_forall fun y ↦ by
      simpa only [dist_eq_norm, add_zero] using h.dist_le_mul y π) 1
  exact not_le_of_gt (zero_lt_one : (0 : ℝ) < 1) (by simpa using hb)

end Metric
