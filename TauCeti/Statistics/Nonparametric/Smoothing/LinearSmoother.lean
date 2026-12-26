/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real

/-!
# Linear smoothers: Nadaraya–Watson, local polynomials and leave-one-out

Regression data are pairs `(x i, Y i)` indexed by a finite type `ι`, with real design points
`x i` and responses `Y i`. For a kernel `K : ℝ → ℝ` and a bandwidth `h`, the observation `i`
gets the weight `K((x i - t)/h)` at the point `t`.

* The **Nadaraya–Watson estimator** at `t` is the weighted mean
  `∑ i, w i(t) Y i` with `w i(t) = K((x i - t)/h) / ∑ j, K((x j - t)/h)`. Lean's division makes
  the weights, and the estimator, `0` when the weights sum to `0`.
* The **local polynomial estimator** of degree `p` at `t` is the weighted least-squares
  coefficient vector `β̂(t) = (Xᵀ W X)⁻¹ Xᵀ W Y` (Fan–Gijbels, (3.5), p. 59), where
  `X = ((x i - t)^k)_{i, k ≤ p}` is the design matrix and `W` is the diagonal matrix of the
  weights, with Mathlib's matrix inverse, which is `0` for a singular matrix. When `Xᵀ W X` is
  invertible, `β̂(t)` is the only zero of the gradient of the weighted least-squares criterion
  `∑ i, K((x i - t)/h) (Y i - ∑ k, β k (x i - t)^k)²`, which is an exact quadratic in `β`, and it
  reproduces the Taylor coefficients at `t` of every polynomial of degree at most `p`; if moreover
  the weights are nonnegative, `β̂(t)` is the unique minimizer. For `p = 0` the estimator is
  Nadaraya–Watson.
* A **linear smoother** is a matrix `L` with fitted values `L Y`. The **leave-one-out identity**
  says that, when `L i i ≠ 1`, the residual of the prediction `∑_{j ≠ i} L i j Y j / (1 - L i i)`
  is `(Y i - (L Y) i) / (1 - L i i)`; for Nadaraya–Watson with weights nonnegative at the design
  points this prediction is the estimator at `x i` computed without observation `i`.

## Main definitions

* `TauCeti.nadarayaWatsonWeight`, `TauCeti.nadarayaWatson`: the Nadaraya–Watson weights and
  estimator.
* `TauCeti.localPolynomialDesign`, `TauCeti.localPolynomialGram`: the design matrix `X` and the
  matrix `Xᵀ W X`.
* `TauCeti.localPolynomialCoeff`: the local polynomial coefficients `β̂(t)`.
* `TauCeti.localPolynomialCriterion`: the weighted least-squares criterion.

## Main results

* `TauCeti.nadarayaWatson_eq_div`, `TauCeti.sum_nadarayaWatsonWeight`: the estimator is a
  ratio of weighted sums, and the weights sum to `1` unless they all sum to `0`.
* `TauCeti.nadarayaWatson_comp_equiv`, `TauCeti.localPolynomialCoeff_comp_equiv`: the estimators do
  not change when the data are re-indexed.
* `TauCeti.localPolynomialCriterion_add`: the exact quadratic expansion of the criterion.
* `TauCeti.localPolynomialCoeff_eq_iff`: for an invertible `Xᵀ W X`, `β̂(t)` is the unique
  solution of the normal equations `Xᵀ W (Y - X β) = 0`, the zeros of the gradient.
* `TauCeti.posDef_localPolynomialGram`: for an invertible `Xᵀ W X` and nonnegative weights,
  `Xᵀ W X` is positive definite.
* `TauCeti.localPolynomialCriterion_lt`: for an invertible `Xᵀ W X` and nonnegative weights,
  `β̂(t)` is the unique minimizer of the criterion.
* `TauCeti.localPolynomialCoeff_eval`: reproduction of polynomials of degree at most `p`.
* `TauCeti.localPolynomialCoeff_zero_eq_nadarayaWatson`: the case `p = 0` is Nadaraya–Watson.
* `Matrix.leaveOneOut_eq`, `Matrix.sum_sq_leaveOneOut_eq`: the leave-one-out identity for a
  linear smoother.
* `TauCeti.nadarayaWatson_leaveOneOut`: the leave-one-out prediction of Nadaraya–Watson is the
  estimator without the observation; `TauCeti.nadarayaWatson_leaveOneOut_fin` is the form for data
  indexed by `Fin (n + 1)`, with `Fin.succAbove`.

## References

* B. Braams, [lean-CKSD](https://github.com/bjbraams/lean-CKSD),
  `CKSD/Nonparametric/Models.lean` (Apache 2.0): the definition of `nadarayaWatson` follows its
  pattern; no code was copied.
* J. Fan and I. Gijbels, *Local Polynomial Modelling and Its Applications*, Chapman & Hall,
  1996, §3.1, (3.5), p. 59.
* P. J. Green and B. W. Silverman, *Nonparametric Regression and Generalized Linear Models*,
  Chapman & Hall, 1994, Lemma 3.1, p. 32.
-/

public section

noncomputable section

open Finset Matrix Polynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The Nadaraya–Watson estimator -/

section NadarayaWatson

variable (K : ℝ → ℝ) (h : ℝ) (x : ι → ℝ)

/-- The Nadaraya–Watson weight `K((x i - t)/h) / ∑ j, K((x j - t)/h)` of observation `i` at the
point `t`; all weights are `0` when the kernel values sum to `0`. -/
def nadarayaWatsonWeight (t : ℝ) (i : ι) : ℝ :=
  K ((x i - t) / h) / ∑ j, K ((x j - t) / h)

/-- The defining formula of `nadarayaWatsonWeight`. -/
theorem nadarayaWatsonWeight_def (t : ℝ) (i : ι) :
    nadarayaWatsonWeight K h x t i = K ((x i - t) / h) / ∑ j, K ((x j - t) / h) := by
  rw [nadarayaWatsonWeight]

/-- The Nadaraya–Watson estimator `∑ i, w i(t) Y i` at the point `t`, for design `x`, responses
`Y`, kernel `K` and bandwidth `h`. It is `0` when the kernel values sum to `0`. -/
def nadarayaWatson (Y : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, nadarayaWatsonWeight K h x t i * Y i

/-- The defining formula of `nadarayaWatson`. -/
theorem nadarayaWatson_def (Y : ι → ℝ) (t : ℝ) :
    nadarayaWatson K h x Y t = ∑ i, nadarayaWatsonWeight K h x t i * Y i := by
  rw [nadarayaWatson]

/-- The Nadaraya–Watson estimator is the ratio
`(∑ i, K((x i - t)/h) Y i) / ∑ j, K((x j - t)/h)`. -/
theorem nadarayaWatson_eq_div (Y : ι → ℝ) (t : ℝ) :
    nadarayaWatson K h x Y t = (∑ i, K ((x i - t) / h) * Y i) / ∑ j, K ((x j - t) / h) := by
  simp only [nadarayaWatson_def, nadarayaWatsonWeight_def, div_mul_eq_mul_div, ← sum_div]

/-- The response to a single unit observation is its Nadaraya–Watson weight. -/
@[simp]
theorem nadarayaWatson_single [DecidableEq ι] (j : ι) (t : ℝ) :
    nadarayaWatson K h x (Pi.single j 1) t = nadarayaWatsonWeight K h x t j := by
  simp [nadarayaWatson_def, Pi.single_apply]

/-- The Nadaraya–Watson estimator is additive in the responses. -/
@[simp]
theorem nadarayaWatson_add (Y Z : ι → ℝ) (t : ℝ) :
    nadarayaWatson K h x (Y + Z) t =
      nadarayaWatson K h x Y t + nadarayaWatson K h x Z t := by
  simp [nadarayaWatson_def, mul_add, sum_add_distrib]

/-- The Nadaraya–Watson estimator commutes with scaling the responses. -/
@[simp]
theorem nadarayaWatson_smul (c : ℝ) (Y : ι → ℝ) (t : ℝ) :
    nadarayaWatson K h x (c • Y) t = c • nadarayaWatson K h x Y t := by
  simp [nadarayaWatson_def, mul_left_comm, mul_sum]

/-- Re-indexing the design re-indexes the Nadaraya–Watson weights. -/
@[simp]
theorem nadarayaWatsonWeight_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (t : ℝ) (k : κ) :
    nadarayaWatsonWeight K h (x ∘ e) t k = nadarayaWatsonWeight K h x t (e k) := by
  simp only [nadarayaWatsonWeight_def, Function.comp_apply,
    e.sum_comp fun i ↦ K ((x i - t) / h)]

/-- The Nadaraya–Watson estimator does not change when the data are re-indexed. -/
@[simp]
theorem nadarayaWatson_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (Y : ι → ℝ) (t : ℝ) :
    nadarayaWatson K h (x ∘ e) (Y ∘ e) t = nadarayaWatson K h x Y t := by
  simp only [nadarayaWatson_def, nadarayaWatsonWeight_comp_equiv, Function.comp_apply,
    e.sum_comp fun i ↦ nadarayaWatsonWeight K h x t i * Y i]

variable {K h x} in
/-- Each Nadaraya–Watson weight is `0` when the kernel values sum to `0`. -/
@[simp]
theorem nadarayaWatsonWeight_of_sum_eq_zero {t : ℝ}
    (hK : ∑ j, K ((x j - t) / h) = 0) (i : ι) :
    nadarayaWatsonWeight K h x t i = 0 := by
  rw [nadarayaWatsonWeight_def, hK, div_zero]

variable {K h x} in
/-- The Nadaraya–Watson weights sum to `1` when the kernel values do not sum to `0`. -/
@[simp]
theorem sum_nadarayaWatsonWeight {t : ℝ} (hK : ∑ j, K ((x j - t) / h) ≠ 0) :
    ∑ i, nadarayaWatsonWeight K h x t i = 1 := by
  rw [Fintype.sum_congr _ _ (nadarayaWatsonWeight_def K h x t), ← sum_div, div_self hK]

variable {K h x} in
/-- The Nadaraya–Watson estimator is `0` when the kernel values sum to `0`. -/
@[simp]
theorem nadarayaWatson_of_sum_eq_zero {t : ℝ} (hK : ∑ j, K ((x j - t) / h) = 0) (Y : ι → ℝ) :
    nadarayaWatson K h x Y t = 0 := by
  rw [nadarayaWatson_eq_div, hK, div_zero]

end NadarayaWatson

/-! ### Local polynomial estimators -/

section LocalPolynomial

variable [DecidableEq ι] (K : ℝ → ℝ) (h : ℝ) (p : ℕ) (x : ι → ℝ)

/-- The design matrix `X = ((x i - t)^k)_{i, k ≤ p}` of local polynomial regression of degree `p`
at the point `t`. -/
def localPolynomialDesign (t : ℝ) : Matrix ι (Fin (p + 1)) ℝ :=
  Matrix.of fun i k ↦ (x i - t) ^ (k : ℕ)

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of `localPolynomialDesign`. -/
@[simp]
theorem localPolynomialDesign_apply (t : ℝ) (i : ι) (k : Fin (p + 1)) :
    localPolynomialDesign p x t i k = (x i - t) ^ (k : ℕ) := by
  rw [localPolynomialDesign, of_apply]

/-- The matrix `Xᵀ W X` of local polynomial regression, with `W` the diagonal matrix of the
weights `K((x i - t)/h)`. -/
def localPolynomialGram (t : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (localPolynomialDesign p x t)ᵀ * diagonal (fun i ↦ K ((x i - t) / h)) *
    localPolynomialDesign p x t

/-- The defining formula of `localPolynomialGram`. -/
theorem localPolynomialGram_def (t : ℝ) :
    localPolynomialGram K h p x t = (localPolynomialDesign p x t)ᵀ *
      diagonal (fun i ↦ K ((x i - t) / h)) * localPolynomialDesign p x t := by
  rw [localPolynomialGram]

/-- The entries of the local polynomial Gram matrix are weighted moments of the design. -/
@[simp]
theorem localPolynomialGram_apply (t : ℝ) (j l : Fin (p + 1)) :
    localPolynomialGram K h p x t j l =
      ∑ i, K ((x i - t) / h) * (x i - t) ^ ((j : ℕ) + (l : ℕ)) := by
  rw [localPolynomialGram_def, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, localPolynomialDesign_apply, pow_add]
  congr 1
  ext i
  ring

/-- The local polynomial Gram matrix does not change when the design is re-indexed. -/
@[simp]
theorem localPolynomialGram_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (t : ℝ) : localPolynomialGram K h p (x ∘ e) t = localPolynomialGram K h p x t := by
  ext j l
  simp only [localPolynomialGram_apply, Function.comp_apply,
    e.sum_comp fun i ↦ K ((x i - t) / h) * (x i - t) ^ ((j : ℕ) + (l : ℕ))]

/-- The local polynomial coefficients `β̂(t) = (Xᵀ W X)⁻¹ Xᵀ W Y` of degree `p` at `t`
(Fan–Gijbels, (3.5)), with Mathlib's inverse, which is `0` for a singular `Xᵀ W X`. -/
def localPolynomialCoeff (Y : ι → ℝ) (t : ℝ) : Fin (p + 1) → ℝ :=
  (localPolynomialGram K h p x t)⁻¹ *ᵥ
    ((localPolynomialDesign p x t)ᵀ *ᵥ fun i ↦ K ((x i - t) / h) * Y i)

/-- The defining formula of `localPolynomialCoeff`. -/
theorem localPolynomialCoeff_def (Y : ι → ℝ) (t : ℝ) :
    localPolynomialCoeff K h p x Y t = (localPolynomialGram K h p x t)⁻¹ *ᵥ
      ((localPolynomialDesign p x t)ᵀ *ᵥ fun i ↦ K ((x i - t) / h) * Y i) := by
  rw [localPolynomialCoeff]

/-- The local polynomial coefficients are additive in the responses. -/
@[simp]
theorem localPolynomialCoeff_add (Y Z : ι → ℝ) (t : ℝ) :
    localPolynomialCoeff K h p x (Y + Z) t =
      localPolynomialCoeff K h p x Y t + localPolynomialCoeff K h p x Z t := by
  rw [localPolynomialCoeff_def, localPolynomialCoeff_def, localPolynomialCoeff_def,
    ← mulVec_add, ← mulVec_add]
  congr 2
  ext i
  simp [mul_add]

/-- The local polynomial coefficients commute with scaling the responses. -/
@[simp]
theorem localPolynomialCoeff_smul (c : ℝ) (Y : ι → ℝ) (t : ℝ) :
    localPolynomialCoeff K h p x (c • Y) t = c • localPolynomialCoeff K h p x Y t := by
  rw [localPolynomialCoeff_def, localPolynomialCoeff_def, ← mulVec_smul, ← mulVec_smul]
  congr 2
  ext i
  simp [mul_left_comm]

/-- The local polynomial coefficients do not change when the data are re-indexed. -/
@[simp]
theorem localPolynomialCoeff_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (Y : ι → ℝ) (t : ℝ) :
    localPolynomialCoeff K h p (x ∘ e) (Y ∘ e) t = localPolynomialCoeff K h p x Y t := by
  rw [localPolynomialCoeff_def, localPolynomialCoeff_def, localPolynomialGram_comp_equiv]
  congr 1
  ext k
  simp only [mulVec, dotProduct, transpose_apply, localPolynomialDesign_apply,
    Function.comp_apply, e.sum_comp fun i ↦ (x i - t) ^ (k : ℕ) * (K ((x i - t) / h) * Y i)]

variable {K h p x} in
/-- The local polynomial coefficients vanish when the Gram matrix is singular. -/
@[simp]
theorem localPolynomialCoeff_of_det_eq_zero {t : ℝ}
    (hG : (localPolynomialGram K h p x t).det = 0) (Y : ι → ℝ) :
    localPolynomialCoeff K h p x Y t = 0 := by
  rw [localPolynomialCoeff_def, nonsing_inv_apply_not_isUnit _ (by simp [hG]), zero_mulVec]

/-- The weighted least-squares criterion `∑ i, K((x i - t)/h) (Y i - ∑ k, β k (x i - t)^k)²` of
local polynomial regression, written with the design matrix. -/
def localPolynomialCriterion (Y : ι → ℝ) (t : ℝ) (β : Fin (p + 1) → ℝ) : ℝ :=
  ∑ i, K ((x i - t) / h) * (Y i - (localPolynomialDesign p x t *ᵥ β) i) ^ 2

omit [DecidableEq ι] in
/-- The defining formula of `localPolynomialCriterion`. -/
theorem localPolynomialCriterion_def (Y : ι → ℝ) (t : ℝ) (β : Fin (p + 1) → ℝ) :
    localPolynomialCriterion K h p x Y t β =
      ∑ i, K ((x i - t) / h) * (Y i - ∑ k, β k * (x i - t) ^ (k : ℕ)) ^ 2 := by
  simp only [localPolynomialCriterion, mulVec, dotProduct, localPolynomialDesign_apply, mul_comm]

omit [DecidableEq ι] in
/-- The local polynomial criterion does not change when the data are re-indexed. -/
@[simp]
theorem localPolynomialCriterion_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (Y : ι → ℝ)
    (t : ℝ) (β : Fin (p + 1) → ℝ) :
    localPolynomialCriterion K h p (x ∘ e) (Y ∘ e) t β =
      localPolynomialCriterion K h p x Y t β := by
  simp only [localPolynomialCriterion_def, Function.comp_apply,
    e.sum_comp fun i ↦ K ((x i - t) / h) * (Y i - ∑ k, β k * (x i - t) ^ (k : ℕ)) ^ 2]

/-- `Xᵀ W X v = Xᵀ (w · X v)`. -/
private theorem localPolynomialGram_mulVec (t : ℝ) (v : Fin (p + 1) → ℝ) :
    localPolynomialGram K h p x t *ᵥ v =
      (localPolynomialDesign p x t)ᵀ *ᵥ fun i ↦
        K ((x i - t) / h) * (localPolynomialDesign p x t *ᵥ v) i := by
  rw [localPolynomialGram_def, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  ext i
  rw [mulVec_diagonal]

/-- **Quadratic expansion of the local polynomial criterion.** For all `β` and `v`, the criterion
at `β + v` is the criterion at `β`, minus `2 v ⬝ Xᵀ W (Y - X β)`, plus `v ⬝ Xᵀ W X v`. -/
theorem localPolynomialCriterion_add (Y : ι → ℝ) (t : ℝ) (β v : Fin (p + 1) → ℝ) :
    localPolynomialCriterion K h p x Y t (β + v) = localPolynomialCriterion K h p x Y t β -
      2 * v ⬝ᵥ ((localPolynomialDesign p x t)ᵀ *ᵥ
        fun i ↦ K ((x i - t) / h) * (Y i - (localPolynomialDesign p x t *ᵥ β) i)) +
      v ⬝ᵥ (localPolynomialGram K h p x t *ᵥ v) := by
  rw [localPolynomialGram_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [localPolynomialCriterion, mulVec_add, Pi.add_apply, dotProduct, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- `Xᵀ W (Y - X β) = Xᵀ W Y - Xᵀ W X β`. -/
private theorem localPolynomial_normal (Y : ι → ℝ) (t : ℝ) (β : Fin (p + 1) → ℝ) :
    ((localPolynomialDesign p x t)ᵀ *ᵥ
        fun i ↦ K ((x i - t) / h) * (Y i - (localPolynomialDesign p x t *ᵥ β) i)) =
      ((localPolynomialDesign p x t)ᵀ *ᵥ fun i ↦ K ((x i - t) / h) * Y i) -
        localPolynomialGram K h p x t *ᵥ β := by
  rw [localPolynomialGram_mulVec, ← mulVec_sub]
  congr 1
  ext i
  simp only [Pi.sub_apply, mul_sub]

variable {K h p x} in
/-- **The local polynomial coefficients solve the normal equations.** If `Xᵀ W X` is invertible,
`β̂(t)` is the unique `β` with `Xᵀ W (Y - X β) = 0`; since the criterion is the exact quadratic
`localPolynomialCriterion_add`, these are the zeros of its gradient. -/
theorem localPolynomialCoeff_eq_iff {t : ℝ} (hG : IsUnit (localPolynomialGram K h p x t).det)
    (Y : ι → ℝ) (β : Fin (p + 1) → ℝ) :
    localPolynomialCoeff K h p x Y t = β ↔ ((localPolynomialDesign p x t)ᵀ *ᵥ
      fun i ↦ K ((x i - t) / h) * (Y i - (localPolynomialDesign p x t *ᵥ β) i)) = 0 := by
  rw [localPolynomial_normal, sub_eq_zero, localPolynomialCoeff_def]
  constructor
  · rintro rfl
    rw [mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
  · intro hβ
    rw [hβ, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]

variable {K h p x} in
/-- For nonnegative weights and an invertible `Xᵀ W X`, the matrix `Xᵀ W X` is positive
definite. -/
theorem posDef_localPolynomialGram {t : ℝ} (hK : ∀ i, 0 ≤ K ((x i - t) / h))
    (hG : IsUnit (localPolynomialGram K h p x t).det) : (localPolynomialGram K h p x t).PosDef := by
  have hPSD := (PosSemidef.diagonal hK).conjTranspose_mul_mul_same
    (localPolynomialDesign p x t)
  rw [conjTranspose_eq_transpose_of_trivial, ← localPolynomialGram_def] at hPSD
  exact hPSD.posDef_iff_det_ne_zero.2 (isUnit_iff_ne_zero.1 hG)

variable {K h p x} in
/-- **The local polynomial coefficients minimize the criterion.** If `Xᵀ W X` is invertible and
the weights are nonnegative, `β̂(t)` is the unique minimizer of the weighted least-squares
criterion. -/
theorem localPolynomialCriterion_lt {t : ℝ} (hK : ∀ i, 0 ≤ K ((x i - t) / h))
    (hG : IsUnit (localPolynomialGram K h p x t).det) (Y : ι → ℝ) {β : Fin (p + 1) → ℝ}
    (hβ : β ≠ localPolynomialCoeff K h p x Y t) :
    localPolynomialCriterion K h p x Y t (localPolynomialCoeff K h p x Y t) <
      localPolynomialCriterion K h p x Y t β := by
  have hv : β - localPolynomialCoeff K h p x Y t ≠ 0 := sub_ne_zero.2 hβ
  have hpos := (posDef_iff_dotProduct_mulVec.1 (posDef_localPolynomialGram hK hG)).2 hv
  rw [star_trivial] at hpos
  have h0 := (localPolynomialCoeff_eq_iff hG Y _).1 rfl
  rw [← add_sub_cancel (localPolynomialCoeff K h p x Y t) β, localPolynomialCriterion_add, h0,
    dotProduct_zero]
  linarith

variable {K h p x} in
/-- **Polynomial reproduction.** If `Xᵀ W X` is invertible, the local polynomial coefficients of
the responses `P (x i)` of a polynomial `P` of degree at most `p` are the Taylor coefficients of
`P` at `t`. In particular `m̂_ν(t) = ν! β̂_ν(t)` is the `ν`-th derivative of `P` at `t`. -/
theorem localPolynomialCoeff_eval {t : ℝ} (hG : IsUnit (localPolynomialGram K h p x t).det)
    {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    localPolynomialCoeff K h p x (fun i ↦ P.eval (x i)) t =
      fun k : Fin (p + 1) ↦ (taylor t P).coeff k := by
  refine (localPolynomialCoeff_eq_iff hG _ _).2 ?_
  convert mulVec_zero (localPolynomialDesign p x t)ᵀ using 2
  funext i
  have hdeg : (taylor t P).natDegree < p + 1 := by rw [natDegree_taylor]; omega
  have : (localPolynomialDesign p x t *ᵥ fun k : Fin (p + 1) ↦ (taylor t P).coeff k) i =
      (taylor t P).eval (x i - t) := by
    rw [eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    simp only [mulVec, dotProduct, localPolynomialDesign_apply, mul_comm]
  rw [this, taylor_eval, sub_add_cancel, sub_self, mul_zero, Pi.zero_apply]

/-- **Degree zero is Nadaraya–Watson.** The local constant coefficient is the Nadaraya–Watson
estimator, including the value `0` when the weights sum to `0`. -/
theorem localPolynomialCoeff_zero_eq_nadarayaWatson (Y : ι → ℝ) (t : ℝ) :
    localPolynomialCoeff K h 0 x Y t 0 = nadarayaWatson K h x Y t := by
  have hG : localPolynomialGram K h 0 x t = of fun _ _ ↦ ∑ i, K ((x i - t) / h) := by
    ext a b
    simp [localPolynomialGram_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  let : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
  rw [localPolynomialCoeff_def, Matrix.inv_subsingleton, hG, mulVec_diagonal]
  simp only [of_apply, Ring.inverse_eq_inv', mulVec, dotProduct,
    transpose_apply, localPolynomialDesign_apply, Fin.val_zero, pow_zero, one_mul,
    nadarayaWatson_eq_div, div_eq_inv_mul]

end LocalPolynomial

end TauCeti

/-! ### Leave-one-out -/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Field R]

/-- **Leave-one-out identity.** For a linear smoother `L` with `L i i ≠ 1`, the residual of the
leave-one-out prediction `∑_{j ≠ i} L i j Y j / (1 - L i i)` is
`(Y i - (L Y) i) / (1 - L i i)`. -/
theorem leaveOneOut_eq (L : Matrix ι ι R) (Y : ι → R) {i : ι} (hL : L i i ≠ 1) :
    Y i - (∑ j ∈ univ.erase i, L i j * Y j) / (1 - L i i) = (Y i - (L *ᵥ Y) i) / (1 - L i i) := by
  have h1 : 1 - L i i ≠ 0 := sub_ne_zero.2 hL.symm
  rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i)]
  field_simp
  ring

/-- **Leave-one-out cross-validation score.** For a linear smoother `L` with `L i i ≠ 1` for every
`i`, the sum of the squared leave-one-out residuals is `∑ ((Y i - (L Y) i) / (1 - L i i))²`. -/
theorem sum_sq_leaveOneOut_eq (L : Matrix ι ι R) (Y : ι → R) (hL : ∀ i, L i i ≠ 1) :
    ∑ i, (Y i - (∑ j ∈ univ.erase i, L i j * Y j) / (1 - L i i)) ^ 2 =
      ∑ i, ((Y i - (L *ᵥ Y) i) / (1 - L i i)) ^ 2 :=
  sum_congr rfl fun i _ ↦ by rw [leaveOneOut_eq L Y (hL i)]

end Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Leave-one-out for Nadaraya–Watson.** For the smoother matrix `L i j = w j(x i)` of the
Nadaraya–Watson estimator at the design points, with the weights nonnegative at `x i`, the
leave-one-out prediction `∑_{j ≠ i} L i j Y j / (1 - L i i)` is the Nadaraya–Watson estimator at
`x i` computed without observation `i`. When `L i i = 1` both sides are `0` by Lean's division. -/
theorem nadarayaWatson_leaveOneOut (K : ℝ → ℝ) (h : ℝ) (x Y : ι → ℝ) {i : ι}
    (hK : ∀ j, 0 ≤ K ((x j - x i) / h)) :
    (∑ j ∈ univ.erase i, nadarayaWatsonWeight K h x (x i) j * Y j) /
        (1 - nadarayaWatsonWeight K h x (x i) i) =
      nadarayaWatson K h (fun j : {j // j ≠ i} ↦ x j) (fun j ↦ Y j) (x i) := by
  set k : ι → ℝ := fun j ↦ K ((x j - x i) / h) with hk
  have hsub (f : ι → ℝ) : ∑ j : {j // j ≠ i}, f j = ∑ j ∈ univ.erase i, f j :=
    (sum_subtype _ (fun j ↦ by simp) f).symm
  rw [nadarayaWatson_eq_div, hsub (fun j ↦ k j * Y j), hsub k]
  simp only [nadarayaWatsonWeight_def, div_mul_eq_mul_div, ← sum_div]
  simp only [← hk]
  have hsum : ∑ j, k j = k i + ∑ j ∈ univ.erase i, k j := (add_sum_erase _ _ (mem_univ i)).symm
  by_cases hS : ∑ j, k j = 0
  · have hz : ∀ j ∈ univ.erase i, k j = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hK j).1 hS
      exact fun j _ ↦ this j (mem_univ j)
    rw [hS, div_zero, zero_div, sum_eq_zero hz, div_zero]
  · rw [hsum] at hS ⊢
    rw [one_sub_div hS, add_sub_cancel_left, div_div_div_cancel_right₀ hS]

/-- **Leave-one-out for Nadaraya–Watson, for data indexed by `Fin (n + 1)`.** The data without
observation `i` are `x ∘ i.succAbove` and `Y ∘ i.succAbove`, indexed by `Fin n`. -/
theorem nadarayaWatson_leaveOneOut_fin (K : ℝ → ℝ) (h : ℝ) {n : ℕ} (x Y : Fin (n + 1) → ℝ)
    {i : Fin (n + 1)} (hK : ∀ j, 0 ≤ K ((x j - x i) / h)) :
    (∑ j ∈ univ.erase i, nadarayaWatsonWeight K h x (x i) j * Y j) /
        (1 - nadarayaWatsonWeight K h x (x i) i) =
      nadarayaWatson K h (x ∘ i.succAbove) (Y ∘ i.succAbove) (x i) := by
  rw [nadarayaWatson_leaveOneOut K h x Y hK,
    ← nadarayaWatson_comp_equiv K h _ (finSuccAboveEquiv i)]
  simp only [Function.comp_def, finSuccAboveEquiv_apply]

end TauCeti
