/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.Probability.Distributions.Gaussian.WeightedChiSquared

/-!
# Kernel ridge regression: the oracle inequality on a fixed design

For a real reproducing kernel Hilbert space `H` of functions on `X`, a design `x : Fin n → X` and
responses `y : Fin n → ℝ`, kernel ridge regression minimizes
`krrObjective x y λ f = (2n)⁻¹ ∑ i, (y i - f (x i)) ^ 2 + λ ‖f‖ ^ 2` over `f : H`. The error on the
design is measured by `empiricalNormSq x g = n⁻¹ ∑ i, g (x i) ^ 2`.

## Main results

* `TauCeti.krrObjective_add`: the expansion of the objective at `f + g` around `f`.
* `TauCeti.isMinOn_krrObjective_iff`: for `λ ≥ 0`, `f` is a minimizer if and only if it satisfies
  the normal equations `n⁻¹ ∑ i, (y i - f (x i)) * g (x i) = 2 λ ⟪f, g⟫` for all `g : H`.
* `TauCeti.empiricalNormSq_nonneg`, `TauCeti.empiricalNormSq_eq_zero_iff`: the empirical norm is
  nonnegative, and it is zero exactly for functions that vanish on the design.
* `TauCeti.krr_oracle_inequality`: with `y i = f* (x i) + σ w i` for independent standard Gaussian
  `w i`, a solution `δ` of the critical inequality for the eigenvalues of the normalized Gram matrix
  and `λ ≥ 2 δ²`, the error of a minimizer is at most a constant times
  `inf_{‖f‖ ≤ R} ‖f - f*‖ₙ² + R² (δ² + λ)`, with high probability and in expectation.

## Proof overview

Let `e j` be an orthonormal eigenbasis of `K / n`, where `K` is the Gram matrix, with eigenvalues
`μ j`. Testing the normal equations with the kernel sums `∑ i, e j i • K(·, x i)` shows that the
fitted values depend linearly on `y`: the coordinate along `e j` is multiplied by
`μ j / (μ j + 2 λ)`. So the fitted values are those for the noiseless responses `f* (x i)`, plus `σ`
times the smoothed noise. The noiseless error is at most `‖f - f*‖ₙ² + 2 λ ‖f‖²` for each `f : H`,
by minimality. The squared norm of the smoothed noise is a weighted sum of squares of independent
standard Gaussian variables, and the critical inequality bounds the sum of its weights
`(μ j / (μ j + 2 λ))²` by `n R² δ² / (32 σ²)`. The proof gives the constants `c₀ = c₁ = 2`, `c₂ = 1`
and `c₃ = 1 / 4`.

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University
  Press, 2019, Theorem 13.17, p. 439, and Corollary 13.18, p. 440.

The oracle inequality is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/KernelAndClustering.lean`
(`ridgePrediction_oracle_bounds`), which treats a finite feature matrix. Here the normal equations
in `H` take the place of the matrix formula for the ridge prediction.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped InnerProductSpace

namespace TauCeti

section Objective

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {n : ℕ}

/-- The kernel ridge regression objective `(2n)⁻¹ ∑ i, (y i - f (x i)) ^ 2 + λ ‖f‖ ^ 2`. -/
def krrObjective (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (f : H) : ℝ :=
  (2 * n : ℝ)⁻¹ * ∑ i, (y i - f (x i)) ^ 2 + lam * ‖f‖ ^ 2

/-- The defining formula of `krrObjective`. -/
theorem krrObjective_def (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (f : H) :
    krrObjective x y lam f = (2 * n : ℝ)⁻¹ * ∑ i, (y i - f (x i)) ^ 2 + lam * ‖f‖ ^ 2 :=
  (rfl)

/-- The squared empirical norm `n⁻¹ ∑ i, g (x i) ^ 2` on a fixed design. -/
def empiricalNormSq (x : Fin n → X) (g : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2

/-- The expansion of the kernel ridge regression objective at `f + g` around `f`: a term linear in
`g` and a quadratic term. -/
theorem krrObjective_add (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (f g : H) :
    krrObjective x y lam (f + g) = krrObjective x y lam f +
      (2 * lam * ⟪f, g⟫_ℝ - (n : ℝ)⁻¹ * ∑ i, (y i - f (x i)) * g (x i)) +
        ((2 * n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2 + lam * ‖g‖ ^ 2) := by
  have hsum : ∑ i, (y i - (f + g) (x i)) ^ 2 = ∑ i, (y i - f (x i)) ^ 2 -
      2 * ∑ i, (y i - f (x i)) * g (x i) + ∑ i, g (x i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RKHS.coe_add, Pi.add_apply]
    ring
  rw [krrObjective_def, krrObjective_def, hsum, norm_add_sq_real, mul_inv]
  ring

/-- **The normal equations of kernel ridge regression.** For `λ ≥ 0`, `f` minimizes the objective if
and only if `n⁻¹ ∑ i, (y i - f (x i)) * g (x i) = 2 λ ⟪f, g⟫` for every `g : H`. -/
theorem isMinOn_krrObjective_iff (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : H) :
    IsMinOn (krrObjective x y lam) univ f ↔
      ∀ g : H, (n : ℝ)⁻¹ * ∑ i, (y i - f (x i)) * g (x i) = 2 * lam * ⟪f, g⟫_ℝ := by
  rw [isMinOn_univ_iff]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · -- the objective at `f + t g` is a quadratic polynomial in `t` with minimum at `t = 0`
    set a := 2 * lam * ⟪f, g⟫_ℝ - (n : ℝ)⁻¹ * ∑ i, (y i - f (x i)) * g (x i) with ha
    set b := (2 * n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2 + lam * ‖g‖ ^ 2 with hb
    have hb0 : 0 ≤ b := by positivity
    have hq (t : ℝ) : 0 ≤ t * a + t ^ 2 * b := by
      have ht := h (f + t • g)
      rw [krrObjective_add] at ht
      simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
        mul_left_comm _ t, real_inner_smul_right, norm_smul, Real.norm_eq_abs, sq_abs,
        mul_left_comm _ (t ^ 2)] at ht
      rw [ha, hb]
      linarith
    have ha0 : a = 0 := by
      have h1 := hq (-a / (b + 1))
      have h2 : -a / (b + 1) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2 / (b + 1) ^ 2) := by
        field_simp
        ring
      rw [h2] at h1
      have h3 : a ^ 2 / (b + 1) ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
      simpa [(by positivity : b + 1 ≠ 0)] using h3
    linarith
  · have hg := krrObjective_add x y lam f (g - f)
    rw [add_sub_cancel, h (g - f), sub_self, add_zero] at hg
    rw [hg]
    exact le_add_of_nonneg_right (by positivity)

end Objective

section EmpiricalNorm

variable {X : Type*} {n : ℕ}

/-- The defining formula of `empiricalNormSq`. -/
theorem empiricalNormSq_def (x : Fin n → X) (g : X → ℝ) :
    empiricalNormSq x g = (n : ℝ)⁻¹ * ∑ i, g (x i) ^ 2 :=
  (rfl)

/-- The squared empirical norm is nonnegative. -/
@[simp]
theorem empiricalNormSq_nonneg (x : Fin n → X) (g : X → ℝ) : 0 ≤ empiricalNormSq x g := by
  rw [empiricalNormSq_def]
  positivity

/-- The squared empirical norm of `g` is zero exactly when `g` vanishes on the design. -/
@[simp]
theorem empiricalNormSq_eq_zero_iff (x : Fin n → X) (g : X → ℝ) :
    empiricalNormSq x g = 0 ↔ ∀ i, g (x i) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalNormSq_def]
  rw [empiricalNormSq_def, mul_eq_zero_iff_left (by simpa using hn),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

end EmpiricalNorm

/-! ### The fitted values in the eigenbasis of the Gram matrix -/

section Eigenbasis

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] {n : ℕ} {x : Fin n → X}

/-- The kernel sum `∑ i, e j i • K(·, x i)` over an eigenvector `e j` of `K / n` takes the values
`n μ j e j` on the design. -/
private theorem sum_eigenvector_smul_kerFun_apply
    (hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian)
    (j k : Fin n) :
    (∑ i, hG.eigenvectorBasis j i • RKHS.kerFun H (x i) 1) (x k) =
      n * (hG.eigenvalues j * hG.eigenvectorBasis j k) := by
  have hn : 0 < n := j.pos
  have h := congrFun (hG.mulVec_eigenvectorBasis j) k
  rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (by positivity)] at h
  rw [RKHS.sum_smul_kerFun_one_apply, ← h, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.of_apply, mul_comm]

/-- The pairing of a function `f` with the kernel sum of an eigenvector is the coordinate of the
values of `f` along that eigenvector. -/
private theorem inner_sum_smul_kerFun (f : H) (a : Fin n → ℝ) :
    ⟪f, ∑ i, a i • RKHS.kerFun H (x i) 1⟫_ℝ = ∑ i, a i * f (x i) := by
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_smul_right, real_inner_comm, RKHS.kerFun_one_inner]

/-- The squared norm of the kernel sum of the eigenvector `e j` of `K / n` is `n μ j`. -/
private theorem norm_sq_sum_eigenvector_smul_kerFun
    (hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian)
    (j : Fin n) :
    ‖∑ i, hG.eigenvectorBasis j i • RKHS.kerFun H (x i) 1‖ ^ 2 = n * hG.eigenvalues j := by
  have h1 : ∑ i, hG.eigenvectorBasis j i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hG.eigenvectorBasis.norm_eq_one, one_pow]
  rw [← real_inner_self_eq_norm_sq, inner_sum_smul_kerFun]
  simp only [sum_eigenvector_smul_kerFun_apply hG]
  calc ∑ i, hG.eigenvectorBasis j i * (n * (hG.eigenvalues j * hG.eigenvectorBasis j i))
      = n * hG.eigenvalues j * ∑ i, hG.eigenvectorBasis j i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = n * hG.eigenvalues j := by rw [h1, mul_one]

/-- The eigenvalues of the normalized Gram matrix are nonnegative. -/
private theorem eigenvalues_gram_nonneg
    (hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian)
    (j : Fin n) : 0 ≤ hG.eigenvalues j :=
  nonneg_of_mul_nonneg_right (norm_sq_sum_eigenvector_smul_kerFun hG j ▸ sq_nonneg _)
    (Nat.cast_pos.2 j.pos)

/-- The fitted values of a minimizer in the eigenbasis of the normalized Gram matrix: the
coordinate of the responses along `e j` is multiplied by `μ j / (μ j + 2 λ)`. -/
private theorem sum_eigenvector_mul_apply_of_isMinOn
    (hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian)
    {lam : ℝ} (hlam : 0 ≤ lam) {y : Fin n → ℝ} {f : H}
    (hf : IsMinOn (krrObjective x y lam) univ f) (j : Fin n) :
    ∑ i, hG.eigenvectorBasis j i * f (x i) =
      hG.eigenvalues j / (hG.eigenvalues j + 2 * lam) *
        ∑ i, hG.eigenvectorBasis j i * y i := by
  have h := (isMinOn_krrObjective_iff x y hlam f).1 hf
    (∑ i, hG.eigenvectorBasis j i • RKHS.kerFun H (x i) 1)
  have hμ := eigenvalues_gram_nonneg hG j
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  simp only [inner_sum_smul_kerFun, sum_eigenvector_smul_kerFun_apply hG] at h
  have hsum : (n : ℝ)⁻¹ * ∑ i, (y i - f (x i)) *
        (n * (hG.eigenvalues j * hG.eigenvectorBasis j i)) =
      hG.eigenvalues j * (∑ i, hG.eigenvectorBasis j i * y i -
        ∑ i, hG.eigenvectorBasis j i * f (x i)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  rw [hsum] at h
  rcases (add_nonneg hμ (mul_nonneg zero_le_two hlam)).eq_or_lt with h0 | hpos
  · -- if `μ j = λ = 0`, the kernel sum of `e j` vanishes, and both sides are `0`
    have hg : ∑ i, hG.eigenvectorBasis j i • RKHS.kerFun H (x i) 1 = 0 := by
      have h1 := norm_sq_sum_eigenvector_smul_kerFun hG j
      rw [show hG.eigenvalues j = 0 by linarith, mul_zero] at h1
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    rw [← h0, div_zero, zero_mul, ← inner_sum_smul_kerFun, hg, inner_zero_right]
  · rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
    linarith

/-- The effect of the noise on the fitted values: for minimizers `f` and `f₀` with responses
`y + σ w` and `y`, the squared distance of the fitted values is `σ²` times a weighted sum of the
squares of the coordinates of `w` in the eigenbasis of the normalized Gram matrix. -/
private theorem sum_sq_sub_eq_of_isMinOn
    (hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian)
    {lam : ℝ} (hlam : 0 ≤ lam) {y w : Fin n → ℝ} {σ : ℝ} {f f₀ : H}
    (hf : IsMinOn (krrObjective x (fun i ↦ y i + σ * w i) lam) univ f)
    (hf₀ : IsMinOn (krrObjective x y lam) univ f₀) :
    ∑ i, (f (x i) - f₀ (x i)) ^ 2 =
      σ ^ 2 * ∑ j, (hG.eigenvalues j / (hG.eigenvalues j + 2 * lam)) ^ 2 *
        ⟪hG.eigenvectorBasis j, WithLp.toLp 2 w⟫_ℝ ^ 2 := by
  have hin (j : Fin n) (v : Fin n → ℝ) :
      ⟪hG.eigenvectorBasis j, WithLp.toLp 2 v⟫_ℝ = ∑ i, hG.eigenvectorBasis j i * v i := by
    simp [PiLp.inner_apply, mul_comm]
  have hnorm : ∑ i, (f (x i) - f₀ (x i)) ^ 2 =
      ‖WithLp.toLp 2 fun i ↦ f (x i) - f₀ (x i)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hnorm, ← hG.eigenvectorBasis.sum_sq_inner_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := sum_eigenvector_mul_apply_of_isMinOn hG hlam hf j
  have h2 := sum_eigenvector_mul_apply_of_isMinOn hG hlam hf₀ j
  have h3 : ∑ i, hG.eigenvectorBasis j i * (y i + σ * w i) =
      ∑ i, hG.eigenvectorBasis j i * y i + σ * ∑ i, hG.eigenvectorBasis j i * w i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hin, hin]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  ring

end Eigenbasis

/-! ### The oracle inequality -/

/-- The critical inequality `√((2 / n) ∑ j, min (δ²) (μ j)) ≤ R / (4 σ) δ²` bounds the sum of the
squares of the shrinkage factors `μ j / (μ j + 2 λ)` by `n R² δ² / (32 σ²)`, for `2 δ² ≤ λ`. -/
private theorem sum_sq_div_add_le {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    {R σ δ lam : ℝ} (hδ : δ ≠ 0)
    (hcrit : √((2 / n) * ∑ j, min (δ ^ 2) (μ j)) ≤ R / (4 * σ) * δ ^ 2)
    (hlam : 2 * δ ^ 2 ≤ lam) :
    ∑ j, (μ j / (μ j + 2 * lam)) ^ 2 ≤ n * R ^ 2 * δ ^ 2 / σ ^ 2 / 32 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hterm (j : Fin n) : (μ j / (μ j + 2 * lam)) ^ 2 * δ ^ 2 ≤ min (δ ^ 2) (μ j) := by
    have hpos : 0 < μ j + 2 * lam := by linarith [hμ j]
    have h0 : 0 ≤ μ j / (μ j + 2 * lam) := div_nonneg (hμ j) hpos.le
    have h1 : μ j / (μ j + 2 * lam) ≤ 1 := (div_le_one hpos).2 (by linarith)
    have h2 : μ j / (μ j + 2 * lam) * δ ^ 2 ≤ μ j := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [hμ j]
    refine le_min (mul_le_of_le_one_left hδ2.le (pow_le_one₀ h0 h1)) (le_trans ?_ h2)
    gcongr
    exact pow_le_of_le_one h0 h1 two_ne_zero
  have hsum : (∑ j, (μ j / (μ j + 2 * lam)) ^ 2) * δ ^ 2 ≤ ∑ j, min (δ ^ 2) (μ j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  have hcrit2 : (2 / n) * ∑ j, min (δ ^ 2) (μ j) ≤ (R / (4 * σ) * δ ^ 2) ^ 2 :=
    (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans hcrit)).1 hcrit
  rw [div_mul_eq_mul_div, div_le_iff₀ hn0] at hcrit2
  have h32 : (R / (4 * σ) * δ ^ 2) ^ 2 * n = 2 * (n * R ^ 2 * δ ^ 2 / σ ^ 2 / 32 * δ ^ 2) := by
    rcases eq_or_ne σ 0 with rfl | hσ
    · simp
    · field_simp
      ring
  exact le_of_mul_le_mul_right (by linarith) hδ2

section Oracle

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] {n : ℕ} {x : Fin n → X}

omit [CompleteSpace H] in
/-- The noiseless error: a minimizer `f₀` for the responses `f* (x i)` has error at most
`‖f - f*‖ₙ² + 2 λ ‖f‖²` for every `f : H`. -/
private theorem empiricalNormSq_sub_le_of_isMinOn {fstar : X → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {f₀ : H} (hf₀ : IsMinOn (krrObjective x (fun i ↦ fstar (x i)) lam) univ f₀) (f : H) :
    empiricalNormSq x (fun t ↦ f₀ t - fstar t) ≤
      empiricalNormSq x (fun t ↦ f t - fstar t) + 2 * lam * ‖f‖ ^ 2 := by
  have h := isMinOn_univ_iff.1 hf₀ f
  simp only [krrObjective_def, mul_inv, mul_assoc] at h
  simp only [empiricalNormSq_def, fun (g : H) i ↦ sub_sq_comm (g (x i)) (fstar (x i))]
  linarith [mul_nonneg hlam (sq_nonneg ‖f₀‖)]

/-- The deterministic part of the oracle inequality: the error of a minimizer for the responses
`f* (x i) + σ w i` is bounded by the oracle term and a weighted sum of squares of the coordinates
of the noise. -/
private theorem empiricalNormSq_sub_le_iInf_add {fstar : X → ℝ} {σ R lam : ℝ}
    (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian)
    {w : Fin n → ℝ} {f f₀ : H}
    (hf : IsMinOn (krrObjective x (fun i ↦ fstar (x i) + σ * w i) lam) univ f)
    (hf₀ : IsMinOn (krrObjective x (fun i ↦ fstar (x i)) lam) univ f₀) :
    empiricalNormSq x (fun t ↦ f t - fstar t) ≤
      2 * (⨅ g : Metric.closedBall (0 : H) R, empiricalNormSq x (fun t ↦ (g : H) t - fstar t)) +
        4 * lam * R ^ 2 + 2 * σ ^ 2 / n *
          ∑ j, (hG.eigenvalues j / (hG.eigenvalues j + 2 * lam)) ^ 2 *
            ⟪hG.eigenvectorBasis j, WithLp.toLp 2 w⟫_ℝ ^ 2 := by
  have : Nonempty (Metric.closedBall (0 : H) R) := ⟨⟨0, Metric.mem_closedBall_self hR⟩⟩
  have h₀ : empiricalNormSq x (fun t ↦ f₀ t - fstar t) - 2 * lam * R ^ 2 ≤
      ⨅ g : Metric.closedBall (0 : H) R, empiricalNormSq x (fun t ↦ (g : H) t - fstar t) := by
    refine le_ciInf fun g ↦ ?_
    have hg : ‖(g : H)‖ ≤ R := mem_closedBall_zero_iff.1 g.property
    have := empiricalNormSq_sub_le_of_isMinOn hlam hf₀ (g : H)
    have : 2 * lam * ‖(g : H)‖ ^ 2 ≤ 2 * lam * R ^ 2 := by gcongr
    linarith
  have hsplit : empiricalNormSq x (fun t ↦ f t - fstar t) ≤
      2 * empiricalNormSq x (fun t ↦ f₀ t - fstar t) +
        2 * ((n : ℝ)⁻¹ * ∑ i, (f (x i) - f₀ (x i)) ^ 2) := by
    simp only [empiricalNormSq_def]
    rw [mul_left_comm, mul_left_comm 2, ← mul_add, Finset.mul_sum (a := (2 : ℝ)),
      Finset.mul_sum (a := (2 : ℝ)), ← Finset.sum_add_distrib]
    gcongr with i
    nlinarith [sq_nonneg ((f₀ (x i) - fstar (x i)) - (f (x i) - f₀ (x i)))]
  rw [sum_sq_sub_eq_of_isMinOn hG hlam hf hf₀] at hsplit
  rw [div_eq_mul_inv]
  linarith

end Oracle

/-- **The oracle inequality for kernel ridge regression** on a fixed design with Gaussian noise, in
probability and in expectation, at a solution `δ` of the critical inequality for the eigenvalues of
the normalized Gram matrix and a regularization `λ ≥ 2 δ²`. The constants are universal. -/
theorem krr_oracle_inequality : ∃ c₀ c₁ c₂ c₃ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
    ∀ {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [RKHS ℝ H X ℝ] (n : ℕ) (x : Fin n → X) (fstar : X → ℝ) (σ R δ lam : ℝ), 0 < n → 0 < σ →
      0 < R → 0 < δ →
      ∀ hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian,
      √((2 / n) * ∑ j, min (δ ^ 2) (hG.eigenvalues j)) ≤ R / (4 * σ) * δ ^ 2 →
      2 * δ ^ 2 ≤ lam → ∀ fhat : (Fin n → ℝ) → H,
      (∀ w, IsMinOn (krrObjective x (fun i ↦ fstar (x i) + σ * w i) lam) univ (fhat w)) →
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real {w |
          c₀ * ((⨅ f : Metric.closedBall (0 : H) R,
              empiricalNormSq x (fun t ↦ (f : H) t - fstar t)) + c₁ * R ^ 2 * (δ ^ 2 + lam)) <
            empiricalNormSq x (fun t ↦ fhat w t - fstar t)} ≤
          c₂ * Real.exp (-(c₃ * n * R ^ 2 * δ ^ 2 / σ ^ 2)) ∧
        ∫ w, empiricalNormSq x (fun t ↦ fhat w t - fstar t)
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ≤
          c₀ * ((⨅ f : Metric.closedBall (0 : H) R,
            empiricalNormSq x (fun t ↦ (f : H) t - fstar t)) + c₁ * R ^ 2 * (δ ^ 2 + lam)) := by
  refine ⟨2, 2, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro X H _ _ _ _ n x fstar σ R δ lam hn hσ hR hδ hG hcrit hlam fhat hfhat
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hμ := eigenvalues_gram_nonneg hG
  set I := ⨅ f : Metric.closedBall (0 : H) R, empiricalNormSq x (fun t ↦ (f : H) t - fstar t)
  set q : Fin n → ℝ := fun j ↦ (hG.eigenvalues j / (hG.eigenvalues j + 2 * lam)) ^ 2
  have hq1 (j : Fin n) : q j ≤ 1 := by
    have hpos : 0 < hG.eigenvalues j + 2 * lam := by linarith [hμ j]
    exact pow_le_one₀ (div_nonneg (hμ j) hpos.le) ((div_le_one hpos).2 (by linarith))
  set a := n * R ^ 2 * δ ^ 2 / σ ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hq : ∑ j, q j ≤ a / 32 := sum_sq_div_add_le hμ hδ.ne' hcrit hlam
  have haσ : 2 * σ ^ 2 / n * a = 2 * R ^ 2 * δ ^ 2 := by
    rw [ha]
    field_simp
  let S : (Fin n → ℝ) → ℝ := fun w ↦
    ∑ j, q j * ⟪hG.eigenvectorBasis j, WithLp.toLp 2 w⟫_ℝ ^ 2
  have hpt (w : Fin n → ℝ) : empiricalNormSq x (fun t ↦ fhat w t - fstar t) ≤
      2 * I + 4 * lam * R ^ 2 + 2 * σ ^ 2 / n * S w :=
    empiricalNormSq_sub_le_iInf_add hR.le hlam0.le hG (hfhat w) (by simpa using hfhat 0)
  constructor
  · -- an error above the bound forces the smoothed noise to be large
    have hsub : {w | 2 * (I + 2 * R ^ 2 * (δ ^ 2 + lam)) <
        empiricalNormSq x (fun t ↦ fhat w t - fstar t)} ⊆ {w | 2 * a ≤ S w} := by
      intro w hw
      have h1 : 2 * σ ^ 2 / n * (2 * a) ≤ 2 * σ ^ 2 / n * S w := by
        linarith [hpt w, mem_ofPred_eq ▸ hw]
      exact le_of_mul_le_mul_left h1 (by positivity)
    refine (measureReal_mono hsub).trans ((hG.eigenvectorBasis
      |>.measureReal_le_sum_mul_sq_inner_toLp_pi_gaussianReal_le (fun j ↦ sq_nonneg _) hq1
        (2 * a)).trans ?_)
    rw [one_mul, Real.exp_le_exp, show 1 / 4 * n * R ^ 2 * δ ^ 2 / σ ^ 2 = a / 4 by rw [ha]; ring]
    linarith
  · have hS : Integrable S (Measure.pi fun _ ↦ gaussianReal 0 1) :=
      hG.eigenvectorBasis.integrable_sum_mul_sq_inner_toLp_pi_gaussianReal q
    calc ∫ w, empiricalNormSq x (fun t ↦ fhat w t - fstar t)
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        ≤ ∫ w, (2 * I + 4 * lam * R ^ 2 + 2 * σ ^ 2 / n * S w)
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
          integral_mono_of_nonneg (ae_of_all _ fun w ↦ empiricalNormSq_nonneg _ _)
            ((integrable_const _).add (hS.const_mul _)) (ae_of_all _ hpt)
      _ = 2 * I + 4 * lam * R ^ 2 + 2 * σ ^ 2 / n * ∑ j, q j := by
          rw [integral_add (integrable_const _) (hS.const_mul _), integral_const_mul,
            hG.eigenvectorBasis.integral_sum_mul_sq_inner_toLp_pi_gaussianReal q]
          simp
      _ ≤ 2 * I + 4 * lam * R ^ 2 + 2 * σ ^ 2 / n * a := by gcongr; linarith
      _ ≤ 2 * (I + 2 * R ^ 2 * (δ ^ 2 + lam)) := by
          linarith [mul_nonneg (sq_nonneg R) (sq_nonneg δ)]

end TauCeti
