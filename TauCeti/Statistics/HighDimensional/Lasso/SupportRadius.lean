/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DesignCol
public import TauCeti.Probability.Moments.SubGaussian.Vector
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.Eigenvalues.Inverse
import TauCeti.Analysis.Matrix.RegressionDesign
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Statistics.HighDimensional.Lasso.NoiseEvent

/-!
# The on-support radius for lasso support recovery

Take `X` to be the design restricted to the true support, of size `s`, and `G = XᵀX/n`.
The coordinatewise error radius in the primal–dual witness argument has two terms:
the absolute value of the noise `G⁻¹Xᵀε/n` and the penalty level times the absolute row sum
of `G⁻¹`. A lower eigenvalue bound `c` controls both. Applying the lasso noise inequality
`TauCeti.measure_lassoNoiseEvent_ge_of_isSubgaussianVector` to the dual design `X G⁻¹`
uses the inverse diagonal bound `1/c` rather than the square of a row-sum bound.

This is the on-support estimate of M. J. Wainwright, *High-Dimensional Statistics: A
Non-Asymptotic Viewpoint* (2019), Theorem 7.21 and Corollary 7.22, pp. 220–221. It does not
require an incoherence assumption, which enters in the separate off-support argument.
-/

public section

open MeasureTheory
open scoped NNReal RealInnerProductSpace Matrix

namespace TauCeti

private lemma dualDesign_threshold_le {n : ℕ} {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (L : ℝ) :
    √(2 * c⁻¹ * (L + n * δ ^ 2 / 2) / n) ≤ (√c)⁻¹ * (√(2 * L / n) + δ) := by
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, div_zero, Real.sqrt_zero]
    positivity
  have heq : 2 * c⁻¹ * (L + n * δ ^ 2 / 2) / n = c⁻¹ * (2 * L / n + δ ^ 2) := by
    field_simp
  rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_inv]
  gcongr
  exact (Real.sqrt_add_le_add_sqrt _ _).trans_eq (congrArg (_ + ·) (Real.sqrt_sq hδ))

/-- With probability at least `1 - 2 exp(-nδ²/2)`, all on-support radii are bounded by
`σ / √c * (√(2 log s / n) + δ) + λ √s / c`, simultaneously for every nonnegative penalty
level `λ`. Taking `λ = 0` bounds the noise term alone. Here `X` has just the `s` active
columns, and the lower eigenvalue bound is stated as a quadratic form inequality. -/
theorem measure_abs_inv_mulVec_add_mul_sum_abs_inv_le_ge {n : ℕ} {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Matrix (Fin n) ι ℝ}
    {c δ : ℝ} (hc : 0 < c)
    (hmin : ∀ v : ι → ℝ, c * ∑ j, v j ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (X *ᵥ v) i ^ 2)
    {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0} (hε : IsSubgaussianVector ε (σ ^ 2) μ)
    (hδ : 0 ≤ δ) :
    let G := (n : ℝ)⁻¹ • (Xᵀ * X)
    let s := (Fintype.card ι : ℝ)
    1 - 2 * Real.exp (-(n * δ ^ 2 / 2)) ≤ μ.real {ω | ∀ j (lam : ℝ), 0 ≤ lam →
      |(G⁻¹ *ᵥ fun l ↦ ⟪X.designCol l, ε ω⟫ / n) j| + lam * ∑ k, |G⁻¹ j k| ≤
        (√c)⁻¹ * σ * (√(2 * Real.log s / n) + δ) + lam * (√s / c)} := by
  intro G s
  have hG : G.IsHermitian := X.isHermitian_smul_transpose_mul_self (n : ℝ)⁻¹
  have heig := X.le_eigenvalues₀_smul_transpose_mul_self hmin
  -- The dual columns have normalized squared lengths equal to the inverse diagonal.
  have hcol (j : ι) : ‖(X * G⁻¹).designCol j‖ ^ 2 / n ≤ c⁻¹ := by
    have hdiag := congrArg (fun M : Matrix ι ι ℝ ↦ M j j)
      (X.smul_transpose_mul_mul_inv_eq_inv (n : ℝ)⁻¹)
    have heq : ‖(X * G⁻¹).designCol j‖ ^ 2 / n = G⁻¹ j j := by
      rw [Matrix.norm_designCol_sq, div_eq_inv_mul]
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        sq] using hdiag
    rw [heq]
    exact (Real.le_norm_self _).trans ((G⁻¹.norm_apply_le_l2_opNorm j j).trans
      (hG.l2_opNorm_inv_le_of_le_eigenvalues₀ hc heig))
  refine (measure_lassoNoiseEvent_ge_of_isSubgaussianVector hcol hε (n * δ ^ 2 / 2)).trans
    (measureReal_mono ?_)
  intro ω hω j lam hlam
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hlam)
  · have hj := lassoNoiseEvent_iff_inner_designCol.mp hω j
    have hcorr : (G⁻¹ *ᵥ fun l ↦ ⟪X.designCol l, ε ω⟫ / n) j =
        ⟪(X * G⁻¹).designCol j, ε ω⟫ / n := by
      rw [Matrix.inner_designCol_mul, hG.inv.isSymm.eq]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
    rw [hcorr, abs_div, Nat.abs_cast]
    have ht := mul_le_mul_of_nonneg_left
      (dualDesign_threshold_le (n := n) hc.le hδ (Real.log s)) σ.coe_nonneg
    rw [mul_div_assoc, mul_assoc] at hj
    refine ((le_of_mul_le_mul_left hj (by norm_num)).trans ht).trans_eq ?_
    ring
  · simpa only [Real.norm_eq_abs] using hG.sum_norm_inv_apply_le hc heig j

end TauCeti
