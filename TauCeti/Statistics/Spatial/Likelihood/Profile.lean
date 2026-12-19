/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Statistics.Spatial.Kriging.ClosedForm
import TauCeti.Analysis.Matrix.PosSemidef.EqualityConstrained
import TauCeti.Analysis.SpecialFunctions.Log.SubMulLog

/-!
# The profile likelihood of a Gaussian linear model with correlated errors

For data `y ∼ N(𝐗β, σ²R)` with a design matrix `𝐗` of full column rank and a positive definite
correlation matrix `R`, the likelihood
`L(β, σ²) = (2π)^(-n/2) (σ^{2n} det R)^(-1/2) exp(-(y - 𝐗β)ᵀR⁻¹(y - 𝐗β) / (2σ²))`
is maximized, over all `β` and all `σ² > 0`, exactly at the generalized least-squares estimate
`β̂ = glsMatrix R 𝐗 *ᵥ y` and `σ̂² = n⁻¹(y − 𝐗β̂)ᵀR⁻¹(y − 𝐗β̂)`, provided `y` is not in the
column space of `𝐗` (otherwise `σ̂² = 0`, and for `n ≥ 1` the likelihood at `β̂` is unbounded
as `σ² → 0`). The maximized log-likelihood is `−½{n log 2π + n log σ̂² + log det R + n}`.

## Main results

* `TauCeti.dotProduct_inv_mulVec_sub_mulVec_eq_add`: the generalized least-squares
  decomposition `(y − 𝐗β)ᵀK⁻¹(y − 𝐗β) = (y − 𝐗β̂)ᵀK⁻¹(y − 𝐗β̂) + (𝐗(β̂ − β))ᵀK⁻¹(𝐗(β̂ − β))`.
* `TauCeti.dotProduct_inv_mulVec_gls_residual_le`, `TauCeti.dotProduct_inv_mulVec_gls_residual_lt`:
  for positive definite `K` and `𝐗` of full column rank, `β̂` is the unique minimizer of
  `(y − 𝐗β)ᵀK⁻¹(y − 𝐗β)`.
* `TauCeti.Probability.log_multivariateGaussianPDFReal_smul`: the log-density of `N(m, c S)`.
* `TauCeti.isMaxOn_gaussianLikelihood_profile`: the joint maximum-likelihood estimate
  `(β̂, σ̂²)`, its uniqueness, and the profile log-likelihood.

## References

* P. J. Diggle and P. J. Ribeiro Jr., *Model-based Geostatistics*, Springer, 2007,
  (5.14)–(5.16), p. 113, and §5.4.3, p. 114.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, (5.19)–(5.21),
  pp. 182–183.

The decomposition of the generalized least-squares criterion is adapted from B. Braams,
`lean-MSSS`, `MSSS/Geostatistics/Kriging.lean` (`gls_isMinOn_gaussianLikelihood`;
<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The generalized least-squares decomposition.** If `𝐗ᵀK⁻¹𝐗` is invertible and `K⁻¹` is
symmetric, then with `β̂ = glsMatrix K 𝐗 *ᵥ y`, for every `β`,
`(y − 𝐗β)ᵀK⁻¹(y − 𝐗β) = (y − 𝐗β̂)ᵀK⁻¹(y − 𝐗β̂) + (𝐗(β̂ − β))ᵀK⁻¹(𝐗(β̂ − β))`. -/
theorem dotProduct_inv_mulVec_sub_mulVec_eq_add {R : Type*} [CommRing R] {K : Matrix ι ι R}
    {X : Matrix ι κ R} (h : IsUnit (Xᵀ * K⁻¹ * X).det) (hK : K⁻¹.IsSymm) (y : ι → R)
    (β : κ → R) :
    (y - X *ᵥ β) ⬝ᵥ (K⁻¹ *ᵥ (y - X *ᵥ β)) =
      (y - X *ᵥ (glsMatrix K X *ᵥ y)) ⬝ᵥ (K⁻¹ *ᵥ (y - X *ᵥ (glsMatrix K X *ᵥ y))) +
        (X *ᵥ (glsMatrix K X *ᵥ y - β)) ⬝ᵥ (K⁻¹ *ᵥ (X *ᵥ (glsMatrix K X *ᵥ y - β))) := by
  set b := glsMatrix K X *ᵥ y with hb
  set r := y - X *ᵥ b with hr
  -- The residual `r` is `K⁻¹`-orthogonal to the column space of `𝐗`.
  have hcross (δ : κ → R) : (X *ᵥ δ) ⬝ᵥ (K⁻¹ *ᵥ r) = 0 := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hr, hb,
      transpose_mulVec_inv_mulVec_gls_residual h, dotProduct_zero]
  have hcross' (δ : κ → R) : r ⬝ᵥ (K⁻¹ *ᵥ (X *ᵥ δ)) = 0 := by
    rw [← dotProduct_transpose_mulVec, hK.eq, hcross]
  have hsum : y - X *ᵥ β = r + X *ᵥ (b - β) := by
    rw [hr, mulVec_sub, sub_add_sub_cancel]
  rw [hsum, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross, hcross',
    add_zero, zero_add]

/-- **Generalized least squares minimizes the `K⁻¹`-weighted residual sum of squares.** For a
positive definite `K` and `𝐗` of full column rank, `β̂ = glsMatrix K 𝐗 *ᵥ y` satisfies
`(y − 𝐗β̂)ᵀK⁻¹(y − 𝐗β̂) ≤ (y − 𝐗β)ᵀK⁻¹(y − 𝐗β)` for every `β`. -/
theorem dotProduct_inv_mulVec_gls_residual_le {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ) (β : κ → ℝ) :
    (y - X *ᵥ (glsMatrix K X *ᵥ y)) ⬝ᵥ (K⁻¹ *ᵥ (y - X *ᵥ (glsMatrix K X *ᵥ y))) ≤
      (y - X *ᵥ β) ⬝ᵥ (K⁻¹ *ᵥ (y - X *ᵥ β)) := by
  rw [dotProduct_inv_mulVec_sub_mulVec_eq_add (hK.isUnit_det_transpose_mul_inv_mul hX)
    hK.inv.isHermitian.eq y β]
  simpa only [star_trivial, le_add_iff_nonneg_right] using
    hK.inv.posSemidef.dotProduct_mulVec_nonneg (X *ᵥ (glsMatrix K X *ᵥ y - β))

/-- **Uniqueness of the generalized least-squares estimate.** For a positive definite `K` and `𝐗`
of full column rank, every `β ≠ glsMatrix K 𝐗 *ᵥ y` has a strictly larger `K⁻¹`-weighted residual
sum of squares. -/
theorem dotProduct_inv_mulVec_gls_residual_lt {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ) {β : κ → ℝ}
    (hβ : β ≠ glsMatrix K X *ᵥ y) :
    (y - X *ᵥ (glsMatrix K X *ᵥ y)) ⬝ᵥ (K⁻¹ *ᵥ (y - X *ᵥ (glsMatrix K X *ᵥ y))) <
      (y - X *ᵥ β) ⬝ᵥ (K⁻¹ *ᵥ (y - X *ᵥ β)) := by
  have hd : X *ᵥ (glsMatrix K X *ᵥ y - β) ≠ 0 := fun h ↦
    hβ (sub_eq_zero.1 (hX (h.trans (mulVec_zero X).symm))).symm
  rw [dotProduct_inv_mulVec_sub_mulVec_eq_add (hK.isUnit_det_transpose_mul_inv_mul hX)
    hK.inv.isHermitian.eq y β]
  simpa only [star_trivial, lt_add_iff_pos_right] using hK.inv.dotProduct_mulVec_pos hd

end TauCeti

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The log-density in a scale family.** For `c > 0` and `det S > 0`,
`log φ_{m, c S}(x) = −(n/2) log 2π − (log det S)/2 − (n/2) log c − ⟪x − m, S⁻¹(x − m)⟫/(2c)`,
where `n` is the dimension. -/
theorem log_multivariateGaussianPDFReal_smul {c : ℝ} (hc : 0 < c) {S : Matrix ι ι ℝ}
    (hS : 0 < S.det) (m x : EuclideanSpace ℝ ι) :
    Real.log (multivariateGaussianPDFReal m (c • S) x) =
      -(Fintype.card ι / 2) * Real.log (2 * Real.pi) - Real.log S.det / 2 -
        Fintype.card ι * Real.log c / 2 - ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / (2 * c) := by
  have hcn : 0 < c ^ Fintype.card ι * S.det := by positivity
  rw [multivariateGaussianPDFReal_smul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow (by positivity),
    Real.log_rpow hcn, Real.log_mul (by positivity) hS.ne', Real.log_pow]
  field_simp
  ring

end TauCeti.Probability

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The profile likelihood.** Let `y ∼ N(𝐗β, σ²R)` with `𝐗` of full column rank, `R`
positive definite and data `y` outside the column space of `𝐗`. Then
`σ̂² = n⁻¹(y − 𝐗β̂)ᵀR⁻¹(y − 𝐗β̂) > 0` for the generalized least-squares estimate
`β̂ = glsMatrix R 𝐗 *ᵥ y`, the Gaussian likelihood `L(β, σ²)` is maximized over all `β` and
`σ² > 0` at `(β̂, σ̂²)` and only there, and the maximized log-likelihood is
`−½{n log 2π + n log σ̂² + log det R + n}`. -/
theorem isMaxOn_gaussianLikelihood_profile {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {R : Matrix ι ι ℝ} (hR : R.PosDef) {y : ι → ℝ}
    (hy : y ∉ Set.range X.mulVec) :
    let βh := glsMatrix R X *ᵥ y
    let s2 := (y - X *ᵥ βh) ⬝ᵥ (R⁻¹ *ᵥ (y - X *ᵥ βh)) / Fintype.card ι
    let L : (κ → ℝ) → ℝ → ℝ := fun β σ2 ↦
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (X *ᵥ β)) (σ2 • R)
        (WithLp.toLp 2 y)
    0 < s2 ∧ (∀ β σ2, 0 < σ2 → L β σ2 ≤ L βh s2) ∧
      (∀ β σ2, 0 < σ2 → L β σ2 = L βh s2 → β = βh ∧ σ2 = s2) ∧
      Real.log (L βh s2) = -(1 / 2) * (Fintype.card ι * Real.log (2 * Real.pi) +
        Fintype.card ι * Real.log s2 + Real.log R.det + Fintype.card ι) := by
  intro βh s2 L
  set n : ℝ := (Fintype.card ι : ℝ)
  let Q : (κ → ℝ) → ℝ := fun β ↦ (y - X *ᵥ β) ⬝ᵥ (R⁻¹ *ᵥ (y - X *ᵥ β))
  -- The data are not fitted exactly, so the residual sum of squares is positive.
  have hne : y - X *ᵥ βh ≠ 0 := fun h ↦ hy ⟨βh, (sub_eq_zero.1 h).symm⟩
  have hQ : 0 < Q βh := by simpa only [star_trivial] using hR.inv.dotProduct_mulVec_pos hne
  have hn : 0 < n := Nat.cast_pos.2 <| Fintype.card_pos_iff.2 <|
    not_isEmpty_iff.1 fun _ ↦ hy ⟨0, Subsingleton.elim _ _⟩
  have hs2 : 0 < s2 := div_pos hQ hn
  -- By definition `σ̂² = Q β̂ / n`.
  have hQs : Q βh = n * s2 := (mul_div_cancel₀ (Q βh) hn.ne').symm
  have hlog (β : κ → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) : Real.log (L β σ2) =
      -(n / 2) * Real.log (2 * Real.pi) - Real.log R.det / 2 -
        (n * Real.log σ2 + Q β / σ2) / 2 := by
    simp only [L, Probability.log_multivariateGaussianPDFReal_smul hσ hR.det_pos,
      ← WithLp.toLp_sub, toLpLin_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial, Q, n,
      dotProduct_comm]
    field_simp
    ring
  have hpos (β : κ → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) : 0 < L β σ2 :=
    Probability.multivariateGaussianPDFReal_pos
      (by rw [det_smul]; exact mul_pos (pow_pos hσ _) hR.det_pos) _ _
  have hβle (β : κ → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) : n * s2 / σ2 ≤ Q β / σ2 :=
    hQs ▸ div_le_div_of_nonneg_right (dotProduct_inv_mulVec_gls_residual_le hR hX y β) hσ.le
  have hQs2 : Q βh / s2 = n := by rw [hQs, mul_div_assoc, div_self hs2.ne', mul_one]
  have hmax : Real.log (L βh s2) =
      -(n / 2) * Real.log (2 * Real.pi) - Real.log R.det / 2 - (n * Real.log s2 + n) / 2 := by
    rw [hlog βh hs2, hQs2]
  refine ⟨hs2, fun β σ2 hσ ↦ ?_, fun β σ2 hσ h ↦ ?_, by rw [hmax]; ring⟩
  · rw [← Real.log_le_log_iff (hpos β hσ) (hpos βh hs2), hlog β hσ, hmax]
    linarith [Real.mul_log_add_le_mul_log_add_mul_div hn.le hs2 hσ, hβle β hσ]
  · have h' := congrArg Real.log h
    rw [hlog β hσ, hmax] at h'
    have hσs : σ2 = s2 := by
      by_contra hne
      linarith [Real.mul_log_add_lt_mul_log_add_mul_div hn hs2 hσ hne, hβle β hσ]
    subst hσs
    refine ⟨by_contra fun hβ ↦ ?_, rfl⟩
    have := div_lt_div_of_pos_right (dotProduct_inv_mulVec_gls_residual_lt hR hX y hβ) hσ
    linarith

end TauCeti
