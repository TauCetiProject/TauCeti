/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Symmetric difference quotients of Hölder functions

The estimate `HolderOnWith.norm_inv_smul_sub_le` bounds the odd difference quotient near
a point of Hölder continuity by a power of the distance. For a positive exponent this
bound is locally integrable, as used in the pointwise Hilbert transform.
-/

public section

open Set
open scoped NNReal

/-- A function on the line that is `r`-Hölder with constant `C` on the ball of radius `δ` about `x`
has its odd difference quotient at `x` bounded by `C 2 ^ r t ^ (r - 1)` for `0 < t < δ`. -/
theorem HolderOnWith.norm_inv_smul_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x δ : ℝ} {C r : ℝ≥0}
    (hf : HolderOnWith C r f (Metric.ball x δ)) {t : ℝ} (ht : t ∈ Ioo 0 δ) :
    ‖t⁻¹ • (f (x - t) - f (x + t))‖ ≤ C * 2 ^ (r : ℝ) * t ^ ((r : ℝ) - 1) := by
  have hmem₁ : x - t ∈ Metric.ball x δ := by
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  have hmem₂ : x + t ∈ Metric.ball x δ := by
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  have hdist : dist (x - t) (x + t) = 2 * t := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    ring
  have h := hf.dist_le hmem₁ hmem₂
  rw [hdist, Real.mul_rpow two_pos.le ht.1.le, dist_eq_norm] at h
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le, Real.rpow_sub_one ht.1.ne']
  calc t⁻¹ * ‖f (x - t) - f (x + t)‖ ≤ t⁻¹ * (C * (2 ^ (r : ℝ) * t ^ (r : ℝ))) := by
        gcongr
        exact inv_nonneg.2 ht.1.le
    _ = C * 2 ^ (r : ℝ) * (t ^ (r : ℝ) / t) := by ring
