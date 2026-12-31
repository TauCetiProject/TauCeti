/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DesignCol
public import TauCeti.Statistics.HighDimensional.Lasso.Basic
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold

/-!
# The lasso and ridge regression for an orthogonal design

A design `X : Matrix (Fin n) ι ℝ` is orthogonal when `XᵀX / n = I`. Then the lasso objective
`‖y - Xβ‖² / (2n) + λ ‖β‖₁` is `‖y‖² / (2n) + ∑ⱼ (βⱼ² / 2 - zⱼ βⱼ + λ |βⱼ|)` with
`z = Xᵀy / n`. For `λ ≥ 0` this is a sum of strictly convex one-dimensional problems, each solved by
soft thresholding `η_λ(zⱼ) = sign zⱼ (|zⱼ| - λ)₊`.

## Main results

* `TauCeti.isLassoSolution_iff_softThreshold`: for an orthogonal design and `λ ≥ 0`, `β̂` is a
  lasso solution iff `β̂ⱼ = η_λ(⟪X_j, y⟫ / n)` for every `j`; in particular the lasso solution is
  unique.
* `TauCeti.ridge_apply_of_orthogonal`: for an orthogonal design and every `λ`, the ridge
  estimator `(XᵀX + λI)⁻¹Xᵀy` has coordinates `n zⱼ / (n + λ)`, so it multiplies every coordinate of
  `z` by the same factor, which is less than `1` for `λ > 0`. At `λ = -n` both sides are `0`, the
  inverse of the singular matrix
  `XᵀX + λI = 0` being `0`.

The proof of the first result reads the optimality conditions `TauCeti.isLassoSolution_iff`
coordinatewise: for an orthogonal design `(Xᵀ(y - Xβ̂))ⱼ / n = zⱼ - β̂ⱼ`, and
`TauCeti.eq_softThreshold_iff` characterizes `η_λ(zⱼ)` by the subgradient condition.

## References

* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., CRC Press, 2022, §5.2.2
  and (5.7), pp. 92–94 (for the criterion `‖Y - Xβ‖² + λ |β|₁` with `XᵀX = I`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace Matrix

namespace TauCeti

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix (Fin n) ι ℝ}

omit [Fintype ι] in
/-- An orthogonal design has `XᵀX = n I`. For `n = 0` the hypothesis forces `ι` to be empty. -/
private theorem transpose_mul_self_eq_smul_one (hX : (n : ℝ)⁻¹ • (Xᵀ * X) = 1) :
    Xᵀ * X = (n : ℝ) • 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · ext i j
    have h := congr_fun (congr_fun hX i) i
    simp at h
  · rw [← hX, smul_smul, mul_inv_cancel₀ (Nat.cast_pos.2 hn).ne', one_smul]

omit [Fintype ι] in
/-- An orthogonal design with a column has a positive number of rows. -/
private theorem cast_ne_zero_of_orthogonal (hX : (n : ℝ)⁻¹ • (Xᵀ * X) = 1) (j : ι) :
    (n : ℝ) ≠ 0 := by
  rintro hn
  have h := congr_fun (congr_fun hX j) j
  simp [hn] at h

/-- For an orthogonal design the `j`-th coordinate of `Xᵀ(y - Xβ) / n` is `⟪X_j, y⟫ / n - βⱼ`. -/
private theorem toEuclideanLin_transpose_sub_apply_div (hX : (n : ℝ)⁻¹ • (Xᵀ * X) = 1)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ ι) (j : ι) :
    Matrix.toEuclideanLin Xᵀ (y - Matrix.toEuclideanLin X β) j / n =
      ⟪X.designCol j, y⟫ / n - β j := by
  have hn := cast_ne_zero_of_orthogonal hX j
  have hXX : Matrix.toEuclideanLin Xᵀ (Matrix.toEuclideanLin X β) = (n : ℝ) • β := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, transpose_mul_self_eq_smul_one hX]
    simp
  rw [map_sub, hXX, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← Matrix.inner_designCol]
  field_simp

/-- **The lasso for an orthogonal design is soft thresholding.** If `XᵀX / n = I` and `λ ≥ 0`,
then `β̂` is a lasso solution iff `β̂ⱼ = η_λ(⟪X_j, y⟫ / n)` for every `j`, where `X_j` is the
`j`-th column of `X`. In particular the lasso solution is unique. -/
theorem isLassoSolution_iff_softThreshold (hX : (n : ℝ)⁻¹ • (Xᵀ * X) = 1)
    (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (βh : EuclideanSpace ℝ ι) :
    IsLassoSolution X y lam βh ↔ ∀ j, βh j = softThreshold lam (⟪X.designCol j, y⟫ / n) := by
  rw [isLassoSolution_iff X y hlam βh]
  refine forall_congr' fun j ↦ ?_
  rw [toEuclideanLin_transpose_sub_apply_div hX, eq_softThreshold_iff hlam]

/-- **Ridge regression for an orthogonal design.** If `XᵀX / n = I`, the ridge estimator
`(XᵀX + λI)⁻¹Xᵀy` has `j`-th coordinate `n / (n + λ) · ⟪X_j, y⟫ / n`, for every `λ`: it multiplies
every coordinate of `z = Xᵀy / n` by the factor `n / (n + λ)`, which shrinks the nonzero coordinates
when `λ > 0`. At `λ = -n` both sides are `0`. -/
theorem ridge_apply_of_orthogonal (hX : (n : ℝ)⁻¹ • (Xᵀ * X) = 1)
    (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (j : ι) :
    Matrix.toEuclideanLin (Xᵀ * X + lam • 1)⁻¹ (Matrix.toEuclideanLin Xᵀ y) j =
      n / (n + lam) * (⟪X.designCol j, y⟫ / n) := by
  have hn := cast_ne_zero_of_orthogonal hX j
  rw [transpose_mul_self_eq_smul_one hX, ← add_smul, Matrix.inner_designCol]
  rcases eq_or_ne ((n : ℝ) + lam) 0 with h | h
  · simp [h]
  rw [Matrix.inv_eq_left_inv (B := ((n : ℝ) + lam)⁻¹ • 1)
    (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ h, one_smul])]
  simp only [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    PiLp.smul_apply, Matrix.ofLp_toLpLin, smul_eq_mul]
  field_simp

end TauCeti
