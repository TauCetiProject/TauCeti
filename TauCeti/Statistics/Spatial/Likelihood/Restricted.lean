/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Statistics.Spatial.Kriging.ClosedForm
import TauCeti.Analysis.Matrix.PosSemidef.EqualityConstrained
import TauCeti.LinearAlgebra.Matrix.Determinant.OrthogonalComplement
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The restricted likelihood of a Gaussian linear model

For Gaussian data `Y ∼ N(𝐗β, S)` with a design matrix `𝐗` of full column rank, a *matrix of
contrasts* is a matrix `A` with `Aᵀ𝐗 = 0`. The law of `AᵀY` is `N(0, AᵀSA)`, whatever the trend
parameter `β` (`TauCeti.Probability.map_affine_multivariateGaussian`). When `A` has as many
independent columns as possible, its log-density is, up to a constant which does not depend on
`S`, the *restricted log-likelihood*

`-½ (log det S + log det (𝐗ᵀS⁻¹𝐗) + (y - 𝐗b)ᵀS⁻¹(y - 𝐗b))`,

where `b = glsMatrix S 𝐗 *ᵥ y` is the generalized least-squares estimate. So restricted maximum
likelihood estimation (REML) of the parameters of `S` does not depend on the choice of contrasts.

## Main definitions

* `TauCeti.remlLogLik S X y`: the restricted log-likelihood.

## Main results

* `TauCeti.inv_dotProduct_contrast_eq`: the quadratic form of the contrasts `Aᵀy` for `AᵀSA` is
  the quadratic form of the generalized least-squares residual for `S`.
* `TauCeti.log_pdf_contrast_eq_remlLogLik`: the log-density of the contrasts, with the constant
  `-((n - q)/2) log 2π - ½ log det (AᵀA) + ½ log det (𝐗ᵀ𝐗)`.
* `TauCeti.exists_log_pdf_contrast_eq_add`: two matrices of contrasts give log-densities which
  differ by a constant.
* `TauCeti.remlLogLik_smul`, `TauCeti.remlLogLik_smul_lt`: the restricted log-likelihood of `s S`
  as a function of the scale `s > 0`, and its unique maximizer: the quadratic form of the
  residual divided by `n - q`.
* `TauCeti.tendsto_remlLogLik_smul_mulVec`: for data `y = 𝐗β` without residual, the restricted
  log-likelihood of `s S` tends to `+∞` as `s ↓ 0`.
* `TauCeti.remlLogLik_iid_eq`, `TauCeti.remlLogLik_iid_lt`,
  `TauCeti.tendsto_remlLogLik_iid_const`: the case of independent data with a common mean and
  variance `s`; the maximizer is the sample variance
  `(n - 1)⁻¹ ∑ (yᵢ - m)²`, with `m` the sample mean.

The definition of `remlLogLik`, and the statements of the contrast theorem and of the independent
case, are adapted from `MSSS/Geostatistics/Likelihood.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), where the constant is existential.

## References

* P. J. Diggle, P. J. Ribeiro Jr., *Model-based Geostatistics*, Springer Series in Statistics,
  Springer, 2007, §5.4.5, pp. 116–117.
-/

public section

open Filter Matrix Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- The **restricted log-likelihood**
`-½ (log det S + log det (𝐗ᵀS⁻¹𝐗) + (y - 𝐗b)ᵀS⁻¹(y - 𝐗b))` of the covariance matrix `S` for the
design matrix `𝐗` and the data `y`, with `b = glsMatrix S 𝐗 *ᵥ y` the generalized least-squares
estimate for `S`. -/
noncomputable def remlLogLik (S : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  -(1 / 2) * (Real.log S.det + Real.log (Xᵀ * S⁻¹ * X).det +
    (y - X *ᵥ (glsMatrix S X *ᵥ y)) ⬝ᵥ (S⁻¹ *ᵥ (y - X *ᵥ (glsMatrix S X *ᵥ y))))

/-- The defining formula of the restricted log-likelihood. -/
theorem remlLogLik_def (S : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    remlLogLik S X y = -(1 / 2) * (Real.log S.det + Real.log (Xᵀ * S⁻¹ * X).det +
      (y - X *ᵥ (glsMatrix S X *ᵥ y)) ⬝ᵥ (S⁻¹ *ᵥ (y - X *ᵥ (glsMatrix S X *ᵥ y)))) :=
  (rfl)

section Contrast

variable {X : Matrix ι κ ℝ} {A : Matrix ι μ ℝ} {S : Matrix ι ι ℝ}

/-- **The quadratic form of the contrasts.** For `𝐗` of full column rank `q` and `n - q`
independent contrasts `A`, the quadratic form of the inverse of `AᵀSA` at the contrasts `Aᵀy` is
the quadratic form of `S⁻¹` at the generalized least-squares residual of `y`. -/
theorem inv_dotProduct_contrast_eq (hX : Function.Injective X.mulVec) (hA : Aᵀ * X = 0)
    (hAr : Function.Injective A.mulVec) (hcard : Fintype.card μ + Fintype.card κ = Fintype.card ι)
    (hS : S.PosDef) (y : ι → ℝ) :
    (Aᵀ *ᵥ y) ⬝ᵥ ((Aᵀ * S * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) =
      (y - X *ᵥ (glsMatrix S X *ᵥ y)) ⬝ᵥ (S⁻¹ *ᵥ (y - X *ᵥ (glsMatrix S X *ᵥ y))) := by
  have hSu : IsUnit S.det := (isUnit_iff_isUnit_det _).1 hS.isUnit
  have hASA : IsUnit (Aᵀ * S * A).det := (isUnit_iff_isUnit_det _).1 (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hS.conjTranspose_mul_mul_same hAr).isUnit)
  set r := y - X *ᵥ (glsMatrix S X *ᵥ y) with hr
  -- the residual `r` has the same contrasts as `y`
  have hAy : Aᵀ *ᵥ y = Aᵀ *ᵥ r := by
    rw [hr, mulVec_sub, mulVec_mulVec, hA, zero_mulVec, sub_zero]
  -- `S⁻¹ r` is orthogonal to the columns of `𝐗`, hence in the range of `A`
  obtain ⟨c, hc⟩ : ∃ c, A *ᵥ c = S⁻¹ *ᵥ r := by
    have hker := ker_mulVecLin_eq_span_of_dotProduct_eq_zero (x := A.col) (A := Xᵀ) hcard
      (mulVec_injective_iff.1 hAr) (mulVec_injective_iff.1 hX)
      fun i j ↦ congrFun (congrFun hA i) j
    have hmem : S⁻¹ *ᵥ r ∈ LinearMap.ker Xᵀ.mulVecLin :=
      transpose_mulVec_inv_mulVec_gls_residual (hS.isUnit_det_transpose_mul_inv_mul hX) y
    rwa [hker, ← range_mulVecLin] at hmem
  have hrc : r = S *ᵥ (A *ᵥ c) := by
    rw [hc, mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
  have hArc : Aᵀ *ᵥ r = (Aᵀ * S * A) *ᵥ c := by
    rw [hrc, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hAy, ← hc, hArc, mulVec_mulVec, nonsing_inv_mul _ hASA, one_mulVec, ← hArc,
    ← dotProduct_transpose_mulVec, dotProduct_comm]

/-- **The restricted likelihood is the likelihood of the contrasts**: for `𝐗` of full column rank
`q` and `n - q` independent contrasts `A` (`Aᵀ𝐗 = 0`, `A` injective), the log-density of `Aᵀy`
under `N(0, AᵀSA)` is `remlLogLik S 𝐗 y` plus the constant
`-((n - q)/2) log 2π - ½ log det (AᵀA) + ½ log det (𝐗ᵀ𝐗)`, which does not depend on the positive
definite covariance matrix `S`. -/
theorem log_pdf_contrast_eq_remlLogLik (hX : Function.Injective X.mulVec) (hA : Aᵀ * X = 0)
    (hAr : Function.Injective A.mulVec) (hcard : Fintype.card μ + Fintype.card κ = Fintype.card ι)
    (hS : S.PosDef) (y : ι → ℝ) :
    Real.log (Probability.multivariateGaussianPDFReal 0 (Aᵀ * S * A) (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
      -((Fintype.card μ : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log (Aᵀ * A).det +
        (1 / 2) * Real.log (Xᵀ * X).det + remlLogLik S X y := by
  have hposA {T : Matrix ι ι ℝ} (hT : T.PosDef) : 0 < (Aᵀ * T * A).det := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hT.conjTranspose_mul_mul_same hAr).det_pos
  have hposX {T : Matrix ι ι ℝ} (hT : T.PosDef) : 0 < (Xᵀ * T * X).det := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hT.conjTranspose_mul_mul_same hX).det_pos
  have hASA := hposA hS
  have hAA : 0 < (Aᵀ * A).det := by simpa only [Matrix.mul_one] using hposA .one
  have hXX : 0 < (Xᵀ * X).det := by simpa only [Matrix.mul_one] using hposX .one
  have hXSX := hposX hS.inv
  -- the determinants
  have hdet : Real.log (Aᵀ * S * A).det + Real.log (Xᵀ * X).det =
      Real.log S.det + (Real.log (Aᵀ * A).det + Real.log (Xᵀ * S⁻¹ * X).det) := by
    have hXA : Xᵀ * A = 0 := by simpa using congrArg transpose hA
    rw [← Real.log_mul hASA.ne' hXX.ne', ← Real.log_mul hAA.ne' hXSX.ne',
      ← Real.log_mul hS.det_pos.ne' (mul_pos hAA hXSX).ne',
      det_mul_mul_mul_det_mul_eq (mul_nonsing_inv S ((isUnit_iff_isUnit_det _).1 hS.isUnit))
        (Fintype.equivOfCardEq (by rw [Fintype.card_sum, hcard])) hA hXA]
  -- the quadratic form
  have hq : ⟪(WithLp.toLp 2 (Aᵀ *ᵥ y) : EuclideanSpace ℝ μ),
      (Aᵀ * S * A)⁻¹.toEuclideanLin (WithLp.toLp 2 (Aᵀ *ᵥ y))⟫ =
      (y - X *ᵥ (glsMatrix S X *ᵥ y)) ⬝ᵥ (S⁻¹ *ᵥ (y - X *ᵥ (glsMatrix S X *ᵥ y))) := by
    rw [← inv_dotProduct_contrast_eq hX hA hAr hcard hS y, toLpLin_toLp,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  rw [Probability.multivariateGaussianPDFReal_def, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow hASA, Real.log_exp, sub_zero, hq, remlLogLik_def]
  linear_combination (-(1 / 2) : ℝ) * hdet

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The choice of contrasts does not matter**: for two matrices `A` and `B` of `n - q`
independent contrasts, the log-densities of `Aᵀy` and of `Bᵀy` differ by a constant which depends
neither on the covariance matrix `S` nor on the data `y`. -/
theorem exists_log_pdf_contrast_eq_add {ν : Type*} [Fintype ν] [DecidableEq ν]
    {B : Matrix ι ν ℝ} (hX : Function.Injective X.mulVec) (hA : Aᵀ * X = 0)
    (hAr : Function.Injective A.mulVec) (hcard : Fintype.card μ + Fintype.card κ = Fintype.card ι)
    (hB : Bᵀ * X = 0) (hBr : Function.Injective B.mulVec)
    (hcard' : Fintype.card ν + Fintype.card κ = Fintype.card ι) :
    ∃ c : ℝ, ∀ S : Matrix ι ι ℝ, S.PosDef → ∀ y : ι → ℝ,
      Real.log (Probability.multivariateGaussianPDFReal 0 (Aᵀ * S * A)
        (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
      Real.log (Probability.multivariateGaussianPDFReal 0 (Bᵀ * S * B)
        (WithLp.toLp 2 (Bᵀ *ᵥ y))) + c := by
  classical
  refine ⟨(1 / 2) * Real.log (Bᵀ * B).det - (1 / 2) * Real.log (Aᵀ * A).det, fun S hS y ↦ ?_⟩
  rw [log_pdf_contrast_eq_remlLogLik hX hA hAr hcard hS,
    log_pdf_contrast_eq_remlLogLik hX hB hBr hcard' hS,
    Nat.add_right_cancel (hcard.trans hcard'.symm)]
  ring

end Contrast

section Scale

variable {X : Matrix ι κ ℝ} {S : Matrix ι ι ℝ} {s : ℝ}

/-- The restricted log-likelihood of a multiple `s S` of a nonsingular matrix `S`, in terms of `s`
and of the generalized least-squares residual for `S`. -/
theorem remlLogLik_smul (hs : s ≠ 0) (hS : S.det ≠ 0) (hX : (Xᵀ * S⁻¹ * X).det ≠ 0)
    (y : ι → ℝ) :
    remlLogLik (s • S) X y = -(1 / 2) *
      (((Fintype.card ι : ℝ) - Fintype.card κ) * Real.log s + Real.log S.det +
        Real.log (Xᵀ * S⁻¹ * X).det +
        (y - X *ᵥ (glsMatrix S X *ᵥ y)) ⬝ᵥ (S⁻¹ *ᵥ (y - X *ᵥ (glsMatrix S X *ᵥ y))) / s) := by
  rw [remlLogLik_def, glsMatrix_smul hs, nonsing_inv_smul, Matrix.mul_smul, Matrix.smul_mul,
    det_smul, det_smul, Real.log_mul (pow_ne_zero _ hs) hS,
    Real.log_mul (pow_ne_zero _ (inv_ne_zero hs)) hX, Real.log_pow, Real.log_pow, Real.log_inv,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- **The restricted maximum likelihood estimate of a scale.** Let `S` be positive definite and
`𝐗` of full column rank `q`, and let the quadratic form `Q` of the generalized least-squares
residual of `y` be positive (so that `q < n`). Then the restricted log-likelihood of `s S` has the
unique maximizer `s = Q / (n - q)` on `s > 0`. -/
theorem remlLogLik_smul_lt (hS : S.PosDef) (hX : Function.Injective X.mulVec)
    {y : ι → ℝ} {Q : ℝ}
    (hQ : (y - X *ᵥ (glsMatrix S X *ᵥ y)) ⬝ᵥ (S⁻¹ *ᵥ (y - X *ᵥ (glsMatrix S X *ᵥ y))) = Q)
    (hQ0 : 0 < Q) (hs : 0 < s) (hne : s ≠ Q / ((Fintype.card ι : ℝ) - Fintype.card κ)) :
    remlLogLik (s • S) X y <
      remlLogLik ((Q / ((Fintype.card ι : ℝ) - Fintype.card κ)) • S) X y := by
  -- if `q = n`, then `y = 𝐗β` for some `β`, and the residual is zero
  have hcard : Fintype.card κ < Fintype.card ι := by
    have hle := LinearMap.finrank_le_finrank_of_injective (f := X.mulVecLin) hX
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hle
    refine hle.lt_of_ne fun h ↦ hQ0.ne ?_
    obtain ⟨β, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := X.mulVecLin) (by simpa using h)).1 hX y
    rw [← hQ, mulVecLin_apply, mulVec_mulVec β, glsMatrix_mul_eq_one_of_posDef hS hX, one_mulVec,
      sub_self, zero_dotProduct]
  have hm : 0 < (Fintype.card ι : ℝ) - Fintype.card κ := sub_pos.2 (Nat.cast_lt.2 hcard)
  have hXSX := (hS.isUnit_det_transpose_mul_inv_mul hX).ne_zero
  rw [remlLogLik_smul hs.ne' hS.det_pos.ne' hXSX,
    remlLogLik_smul (div_pos hQ0 hm).ne' hS.det_pos.ne' hXSX, hQ]
  set m := (Fintype.card ι : ℝ) - Fintype.card κ
  -- `log t < t - 1` at the ratio `t = (Q / m) / s ≠ 1`
  have hlog := Real.log_lt_sub_one_of_pos (div_pos (div_pos hQ0 hm) hs)
    fun h ↦ hne ((div_eq_one_iff_eq hs.ne').1 h).symm
  rw [Real.log_div (div_pos hQ0 hm).ne' hs.ne'] at hlog
  have h1 := mul_lt_mul_of_pos_left hlog hm
  have h2 : m * (Q / m / s - 1) = Q / s - m := by field_simp
  have h3 : Q / (Q / m) = m := by field_simp
  rw [h3]
  linarith

/-- **Data without residual.** For `y = 𝐗β`, with `𝐗` of full column rank `q < n`, the restricted
log-likelihood of `s S` tends to `+∞` as `s ↓ 0`: the restricted maximum likelihood estimate of
the scale does not exist. -/
theorem tendsto_remlLogLik_smul_mulVec (hS : S.PosDef) (hX : Function.Injective X.mulVec)
    (hcard : Fintype.card κ < Fintype.card ι) (β : κ → ℝ) :
    Tendsto (fun s : ℝ ↦ remlLogLik (s • S) X (X *ᵥ β)) (𝓝[>] 0) atTop := by
  have hm : 0 < (Fintype.card ι : ℝ) - Fintype.card κ := sub_pos.2 (Nat.cast_lt.2 hcard)
  have hr : X *ᵥ β - X *ᵥ (glsMatrix S X *ᵥ (X *ᵥ β)) = 0 := by
    rw [mulVec_mulVec β, glsMatrix_mul_eq_one_of_posDef hS hX, one_mulVec, sub_self]
  have hlim : Tendsto (fun s : ℝ ↦ -(1 / 2) *
      (((Fintype.card ι : ℝ) - Fintype.card κ) * Real.log s + Real.log S.det +
        Real.log (Xᵀ * S⁻¹ * X).det)) (𝓝[>] 0) atTop :=
    (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hm))).const_mul_atBot_of_neg (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [remlLogLik_smul (Set.mem_Ioi.1 hs).ne' hS.det_pos.ne'
    (hS.isUnit_det_transpose_mul_inv_mul hX).ne_zero, hr, zero_dotProduct, zero_div, add_zero]

end Scale

section IID

omit [Fintype ι] [DecidableEq ι] in
/-- The column of ones on a nonempty index type has full column rank. -/
private theorem injective_mulVec_one [Nonempty ι] :
    Function.Injective (Matrix.of fun (_ : ι) (_ : Fin 1) ↦ (1 : ℝ)).mulVec := by
  intro v w h
  ext j
  simpa [mulVec, dotProduct, Subsingleton.elim j 0] using
    congrFun h (Classical.arbitrary ι)

/-- For the identity covariance matrix and a constant mean, the generalized least-squares estimate
is the sample mean. -/
theorem glsMatrix_one_one_mulVec (y : ι → ℝ) :
    glsMatrix 1 (Matrix.of fun (_ : ι) (_ : Fin 1) ↦ (1 : ℝ)) *ᵥ y =
      fun _ ↦ (∑ j, y j) / Fintype.card ι := by
  ext i
  simp [glsMatrix_def, inv_subsingleton, mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
    Finset.mul_sum, div_eq_inv_mul, Subsingleton.elim i 0]

/-- The quadratic form of the residual of independent data with a common mean is the sum of the
squared deviations from the sample mean. -/
private theorem residual_one_one_dotProduct (y : ι → ℝ) :
    let X := Matrix.of fun (_ : ι) (_ : Fin 1) ↦ (1 : ℝ)
    (y - X *ᵥ (glsMatrix 1 X *ᵥ y)) ⬝ᵥ ((1 : Matrix ι ι ℝ)⁻¹ *ᵥ
      (y - X *ᵥ (glsMatrix 1 X *ᵥ y))) = ∑ i, (y i - (∑ j, y j) / Fintype.card ι) ^ 2 := by
  intro X
  rw [glsMatrix_one_one_mulVec, inv_one, one_mulVec]
  simp [X, dotProduct, mulVec, sq]

/-- **The independent case.** For independent data with a common mean and variance `s ≠ 0`, the
restricted log-likelihood is `-½ ((n - 1) log s + log n + (∑ (yᵢ - m)²) / s)`, with `m` the sample
mean. -/
theorem remlLogLik_iid_eq [Nonempty ι] {s : ℝ} (hs : s ≠ 0) (y : ι → ℝ) :
    remlLogLik (s • (1 : Matrix ι ι ℝ)) (Matrix.of fun _ (_ : Fin 1) ↦ 1) y =
      -(1 / 2) * (((Fintype.card ι : ℝ) - 1) * Real.log s + Real.log (Fintype.card ι) +
        (∑ i, (y i - (∑ j, y j) / Fintype.card ι) ^ 2) / s) := by
  have hdet : ((Matrix.of fun (_ : ι) (_ : Fin 1) ↦ (1 : ℝ))ᵀ * (1 : Matrix ι ι ℝ)⁻¹ *
      Matrix.of fun (_ : ι) (_ : Fin 1) ↦ (1 : ℝ)).det = Fintype.card ι := by
    simp [Matrix.mul_apply]
  rw [remlLogLik_smul hs (by simp) (by rw [hdet]; simp), residual_one_one_dotProduct, hdet]
  simp

/-- **The independent case**: for independent data with a common mean, not all equal, the
restricted log-likelihood has the unique maximizer `s = (n - 1)⁻¹ ∑ (yᵢ - m)²` on `s > 0`, the
sample variance, with `m` the sample mean. -/
theorem remlLogLik_iid_lt (y : ι → ℝ) (hy : ∃ i j, y i ≠ y j) {s : ℝ} (hs : 0 < s)
    (hne : s ≠ (∑ i, (y i - (∑ j, y j) / Fintype.card ι) ^ 2) / (Fintype.card ι - 1)) :
    remlLogLik (s • (1 : Matrix ι ι ℝ)) (Matrix.of fun _ (_ : Fin 1) ↦ 1) y <
      remlLogLik (((∑ i, (y i - (∑ j, y j) / Fintype.card ι) ^ 2) / (Fintype.card ι - 1)) •
        (1 : Matrix ι ι ℝ)) (Matrix.of fun _ (_ : Fin 1) ↦ 1) y := by
  obtain ⟨i, j, hij⟩ := hy
  have : Nontrivial ι := ⟨i, j, fun h ↦ hij (congrArg y h)⟩
  have hQ0 : 0 < ∑ i, (y i - (∑ j, y j) / Fintype.card ι) ^ 2 := by
    refine (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).lt_of_ne' fun h ↦ hij ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
    have hz k := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h k (Finset.mem_univ k)))
    rw [hz i, hz j]
  simpa only [Fintype.card_fin, Nat.cast_one] using
    remlLogLik_smul_lt .one injective_mulVec_one (residual_one_one_dotProduct y) hQ0 hs
      (by simpa only [Fintype.card_fin, Nat.cast_one] using hne)

/-- **Constant data**: for at least two equal observations, the restricted log-likelihood of `s I`
with a constant mean tends to `+∞` as `s ↓ 0`. -/
theorem tendsto_remlLogLik_iid_const [Nontrivial ι] (a : ℝ) :
    Tendsto (fun s : ℝ ↦ remlLogLik (s • (1 : Matrix ι ι ℝ))
      (Matrix.of fun _ (_ : Fin 1) ↦ 1) (fun _ ↦ a)) (𝓝[>] 0) atTop := by
  have h : (fun _ : ι ↦ a) = (Matrix.of fun (_ : ι) (_ : Fin 1) ↦ (1 : ℝ)) *ᵥ fun _ ↦ a := by
    ext i
    simp [mulVec, dotProduct]
  rw [h]
  exact tendsto_remlLogLik_smul_mulVec .one injective_mulVec_one
    (by simpa using Fintype.one_lt_card) _

end IID

end TauCeti
