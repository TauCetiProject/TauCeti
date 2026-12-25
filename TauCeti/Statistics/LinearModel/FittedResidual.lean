/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.InnerProductSpace.LeastSquares.Estimable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Distributions.NoncentralChiSquared.Projection
import TauCeti.Probability.Moments.SecondOrder
import TauCeti.Statistics.LinearModel.GaussMarkov

/-!
# The fitted value, the residual, and the least-squares estimator

Let `Z` be a standard Gaussian vector in a finite-dimensional real inner product space `F` of
dimension `n`, let `L` be a subspace of dimension `p`, and let `Y = μ + σ • Z`. The orthogonal
projection `P_L Y` onto `L` is the fitted value and `Y - P_L Y = P_{Lᗮ} Y` is the residual.
When `μ ∈ L`, they decompose as `P_L Y = μ + σ • P_L Z` and `Y - P_L Y = σ • P_{Lᗮ} Z`.

Because `L` and `Lᗮ` are orthogonal, the fitted value `P_L Y` and the residual `Y - P_L Y` are
independent Gaussian random vectors, for any `μ : F` and any `σ : ℝ`. The fitted value has mean
`P_L μ` and covariance bilinear form `(u, v) ↦ σ² ⟪u, P_L v⟫`. For `μ ∈ L` and `σ ≠ 0`, the
scaled residual sum of squares `‖Y - P_L Y‖² / σ²` has the chi-squared law with `n - p` degrees
of freedom, including the saturated case `p = n` where `χ²(0)` is the Dirac mass at `0`.

For every `a : F`, the linear functional `⟪a, P_L Y⟫` has the real Gaussian law
`N(⟪a, P_L μ⟫, σ² ‖P_L a‖²)` (with mean `⟪a, μ⟫` when `μ ∈ L`) and is independent of the
residual sum of squares `‖Y - P_L Y‖²`. For a design `X : E →ₗ[ℝ] F` of any rank, this gives
the Gaussian law and independence from the residual sum of squares of every estimable functional
`⟪X† a, bh⟫` evaluated at any almost-sure least-squares solution `bh`.

When `X` is injective and `μ = X β`, the least-squares estimator `bh` has a Gaussian law on `E`
(`ProbabilityTheory.HasGaussianLaw`, hence `ProbabilityTheory.IsGaussian` on its pushforward)
with mean `β` and covariance bilinear form `(c, c') ↦ σ² ⟪c, (X† X)⁻¹ c'⟫`, and it is
independent of the residual vector `Y - X bh` and of the residual sum of squares `‖Y - X bh‖²`.
Both the general left-inverse form (`T ∘ₗ X† ∘ₗ X = id`) and the canonical `Ring.inverse` form
are provided.

## Main results

* `Submodule.starProjection_add_smul_of_mem`, `Submodule.add_smul_sub_starProjection_of_mem`:
  deterministic decomposition `P_L (μ + σ • z) = μ + σ • P_L z` and
  `(μ + σ • z) - P_L (μ + σ • z) = σ • P_{Lᗮ} z` for `μ ∈ L`.
* `ProbabilityTheory.HasLaw.indepFun_starProjection_sub_starProjection`,
  `ProbabilityTheory.HasLaw.indepFun_starProjection_norm_sub_starProjection_sq`: independence of
  the fitted value from the residual and from the residual sum of squares.
* `ProbabilityTheory.HasLaw.hasGaussianLaw_starProjection_add_smul`,
  `ProbabilityTheory.HasLaw.hasGaussianLaw_sub_starProjection_add_smul`,
  `ProbabilityTheory.HasLaw.integral_starProjection_add_smul`,
  `ProbabilityTheory.HasLaw.covarianceBilin_starProjection_add_smul`: Gaussian laws, mean, and
  covariance bilinear form of the fitted value and residual.
* `ProbabilityTheory.HasLaw.chiSquared_norm_sub_starProjection_sq_div`: `RSS(Y) / σ² ~ χ²(n - p)`.
* `ProbabilityTheory.HasLaw.gaussianReal_inner_starProjection_add_smul`,
  `ProbabilityTheory.HasLaw.gaussianReal_inner_starProjection_add_smul_of_mem`,
  `ProbabilityTheory.HasLaw.indepFun_inner_starProjection_norm_sub_starProjection_sq`: Gaussian
  law and independence from `RSS(Y)` of fitted linear functionals `⟪a, P_L Y⟫`.
* `ProbabilityTheory.HasLaw.gaussianReal_inner_adjoint_isLeastSquares`,
  `ProbabilityTheory.HasLaw.indepFun_inner_adjoint_isLeastSquares_norm_sub_sq`,
  `ProbabilityTheory.HasLaw.chiSquared_norm_sub_isLeastSquares_sq_div`: laws and independence
  for designs of arbitrary rank.
* `ProbabilityTheory.HasLaw.hasGaussianLaw_isLeastSquares`,
  `ProbabilityTheory.HasLaw.integral_isLeastSquares`,
  `ProbabilityTheory.HasLaw.covarianceBilin_isLeastSquares`,
  `ProbabilityTheory.HasLaw.covarianceBilin_isLeastSquares_ringInverse`,
  `ProbabilityTheory.HasLaw.gaussianReal_inner_isLeastSquares`,
  `ProbabilityTheory.HasLaw.indepFun_isLeastSquares_sub`,
  `ProbabilityTheory.HasLaw.indepFun_isLeastSquares_norm_sub_sq`: Gaussian law, mean,
  covariance, and independence from the residual and `RSS(Y)` of the least-squares estimator
  for an injective design, together with explicit `Ring.inverse (X† ∘ₗ X) ∘ₗ X†` corollaries.

## References

* D. Chua, *Part IB Statistics*, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  Section 3.3, Theorem, p. 44.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace NNReal

/-! ### Algebraic decomposition of fitted values and residuals -/

namespace Submodule

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- For a mean `μ` in a subspace `L`, the orthogonal projection of `μ + σ • z` onto `L` is
`μ + σ • P_L z`. -/
theorem starProjection_add_smul_of_mem {L : Submodule 𝕜 F} [L.HasOrthogonalProjection]
    {μ : F} (hμ : μ ∈ L) (σ : 𝕜) (z : F) :
    L.starProjection (μ + σ • z) = μ + σ • L.starProjection z := by
  rw [map_add, map_smul, L.starProjection_eq_self_iff.2 hμ]

/-- For a mean `μ` in a subspace `L`, the residual `(μ + σ • z) - P_L (μ + σ • z)` equals
`σ • P_{Lᗮ} z`. -/
theorem add_smul_sub_starProjection_of_mem {L : Submodule 𝕜 F} [L.HasOrthogonalProjection]
    {μ : F} (hμ : μ ∈ L) (σ : 𝕜) (z : F) :
    μ + σ • z - L.starProjection (μ + σ • z) = σ • Lᗮ.starProjection z := by
  rw [← L.starProjection_orthogonal_val, map_add, map_smul,
    Lᗮ.starProjection_apply_eq_zero_iff.2 (L.le_orthogonal_orthogonal hμ), zero_add]

end Submodule

namespace ProbabilityTheory

open TauCeti.Probability

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → F}

/-! ### Private second-order and Gram-inverse helpers -/

private theorem integral_of_isCenteredWithCovariance_sub [IsProbabilityMeasure P]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {Y : Ω → G} {m : G} {S : G →ₗ[ℝ] G}
    (h : TauCeti.IsCenteredWithCovariance (fun ω ↦ Y ω - m) S P) :
    ∫ ω, Y ω ∂P = m := by
  rcases TauCeti.isCenteredWithCovariance_iff_covarianceBilin.1 h with ⟨hLp, h0, _⟩
  have hY : Y = fun ω ↦ (Y ω - m) + m := funext fun ω ↦ (sub_add_cancel (Y ω) m).symm
  rw [hY, integral_add (hLp.integrable one_le_two) (integrable_const m), h0, zero_add]
  simp

private theorem covarianceBilin_of_isCenteredWithCovariance_sub [IsProbabilityMeasure P]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {Y : Ω → G} {m : G} {S : G →ₗ[ℝ] G}
    (h : TauCeti.IsCenteredWithCovariance (fun ω ↦ Y ω - m) S P) (u v : G) :
    covarianceBilin (P.map Y) u v = ⟪u, S v⟫ := by
  rcases TauCeti.isCenteredWithCovariance_iff_covarianceBilin.1 h with ⟨hLp, _, hcov⟩
  have hmeas : AEMeasurable (fun ω ↦ Y ω - m) P := hLp.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map fun ω ↦ Y ω - m) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hmeas .univ, Set.preimage_univ, measure_univ]⟩
  have hmap : P.map Y = (P.map fun ω ↦ Y ω - m).map (fun x ↦ m + x) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmeas]
    congr 1
    funext ω
    simp
  rw [hmap, covarianceBilin_map_const_add, hcov]

private theorem isUnit_adjoint_comp_self_of_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] F}
    (hX : Function.Injective X) : IsUnit (X.adjoint ∘ₗ X) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_adjoint_comp_self, LinearMap.ker_eq_bot]
  exact hX

private theorem ringInverse_adjoint_comp_self_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] F}
    (hX : Function.Injective X) :
    Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ X.adjoint ∘ₗ X = LinearMap.id := by
  simpa [Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.comp_assoc] using
    Ring.inverse_mul_cancel (X.adjoint ∘ₗ X) (isUnit_adjoint_comp_self_of_injective hX)

private theorem isLeastSquares_ringInverse_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] F}
    (hX : Function.Injective X) (y : F) :
    X.IsLeastSquares y (Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint y)) := by
  rw [LinearMap.isLeastSquares_iff_adjoint_apply]
  have hmul := Ring.mul_inverse_cancel (X.adjoint ∘ₗ X) (isUnit_adjoint_comp_self_of_injective hX)
  simpa [Module.End.mul_eq_comp] using LinearMap.congr_fun hmul (X.adjoint y)

private theorem isLeastSquares_ae_eq_comp_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] F} {Y : Ω → F} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (Y ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) :
    bh =ᵐ[P] fun ω ↦ (T ∘ₗ X.adjoint) (X.range.starProjection (Y ω)) := by
  filter_upwards [hbh] with ω hω
  have hfit : X (bh ω) = X.range.starProjection (Y ω) :=
    LinearMap.isLeastSquares_iff_apply_eq_starProjection.1 hω
  rw [← hfit]
  exact (LinearMap.congr_fun hT (bh ω)).symm

private theorem isLeastSquares_ae_eq_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] F} {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) :
    bh =ᵐ[P] fun ω ↦ β + σ • (T ∘ₗ X.adjoint) (Z ω) := by
  filter_upwards [hbh] with ω hω
  have hn := LinearMap.isLeastSquares_iff_adjoint_apply.1 hω
  have h1 : bh ω = T (X.adjoint (X (bh ω))) := (LinearMap.congr_fun hT (bh ω)).symm
  have h2 : T (X.adjoint (X β)) = β := LinearMap.congr_fun hT β
  rw [h1, hn, map_add, map_smul, map_add, map_smul, h2, LinearMap.comp_apply]

/-! ### Fitted value, residual, and residual sum of squares -/

section Subspace

variable [MeasurableSpace F] [BorelSpace F]

/-- **Independence of fitted value and residual.** For a standard Gaussian vector `Z`, any
subspace `L`, any mean `μ : F`, and any real `σ`, the fitted value `P_L (μ + σ • Z)` and the
residual `(μ + σ • Z) - P_L (μ + σ • Z)` are independent. -/
theorem HasLaw.indepFun_starProjection_sub_starProjection
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    IndepFun (fun ω ↦ L.starProjection (μ + σ • Z ω))
      (fun ω ↦ μ + σ • Z ω - L.starProjection (μ + σ • Z ω)) P := by
  have h := (hZ.indepFun_orthogonalProjectionOnto_stdGaussian L.isOrtho_orthogonal_right).comp
    (φ := fun y : L ↦ L.starProjection μ + σ • (y : F))
    (ψ := fun y : Lᗮ ↦ Lᗮ.starProjection μ + σ • (y : F))
    (by fun_prop) (by fun_prop)
  convert h using 2 with ω
  · simp only [Function.comp_apply, map_add, map_smul, Submodule.starProjection_apply]
  · rw [← Submodule.starProjection_orthogonal_val]
    simp only [Function.comp_apply, map_add, map_smul, Submodule.starProjection_apply]

/-- **Independence of fitted value and residual sum of squares.** For a standard Gaussian vector
`Z`, any subspace `L`, any `μ : F`, and any `σ : ℝ`, the fitted value `P_L (μ + σ • Z)` and the
residual sum of squares `‖(μ + σ • Z) - P_L (μ + σ • Z)‖²` are independent. -/
theorem HasLaw.indepFun_starProjection_norm_sub_starProjection_sq
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    IndepFun (fun ω ↦ L.starProjection (μ + σ • Z ω))
      (fun ω ↦ ‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2) P :=
  (hZ.indepFun_starProjection_sub_starProjection L μ σ).comp
    (φ := id) (ψ := fun y : F ↦ ‖y‖ ^ 2) measurable_id (by fun_prop)

/-- The fitted value `P_L (μ + σ • Z)` has a Gaussian law on `F`. -/
theorem HasLaw.hasGaussianLaw_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    HasGaussianLaw (fun ω ↦ L.starProjection (μ + σ • Z ω)) P := by
  have h := (hZ.hasGaussianLaw.map_fun (σ • L.starProjection)).add_const (L.starProjection μ)
  refine h.congr (.of_forall fun ω ↦ ?_)
  simp [map_add, map_smul, add_comm]

/-- The residual `(μ + σ • Z) - P_L (μ + σ • Z)` has a Gaussian law on `F`. -/
theorem HasLaw.hasGaussianLaw_sub_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    HasGaussianLaw (fun ω ↦ μ + σ • Z ω - L.starProjection (μ + σ • Z ω)) P := by
  simpa only [Submodule.starProjection_orthogonal_val] using
    hZ.hasGaussianLaw_starProjection_add_smul Lᗮ μ σ

/-- The centred fitted value `P_L (μ + σ • Z) - P_L μ` has covariance operator `σ² P_L`. -/
private theorem HasLaw.isCenteredWithCovariance_starProjection_sub
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    TauCeti.IsCenteredWithCovariance (fun ω ↦ L.starProjection (μ + σ • Z ω) - L.starProjection μ)
      (σ ^ 2 • L.starProjection.toLinearMap) P := by
  have hcomp := (hZ.isCenteredWithCovariance_smul_stdGaussian σ).comp L.starProjection.toLinearMap
  have hfun : (fun ω ↦ L.starProjection.toLinearMap ((σ • Z) ω)) =ᵐ[P]
      fun ω ↦ L.starProjection (μ + σ • Z ω) - L.starProjection μ :=
    .of_forall fun ω ↦ by simp [map_add, map_smul]
  have hop : L.starProjection.toLinearMap ∘ₗ (σ ^ 2 • LinearMap.id) ∘ₗ
      L.starProjection.toLinearMap.adjoint = σ ^ 2 • L.starProjection.toLinearMap := by
    ext v
    refine ext_inner_left ℝ fun u ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, inner_smul_right]
    rw [map_smul, inner_smul_right, ← Submodule.inner_starProjection_left_eq_right,
      LinearMap.adjoint_inner_right, ContinuousLinearMap.coe_coe,
      L.starProjection_eq_self_iff.2 (L.starProjection_apply_mem u),
      Submodule.inner_starProjection_left_eq_right]
  exact hop ▸ hcomp.congr_ae hfun

/-- The fitted value `P_L (μ + σ • Z)` has mean `P_L μ`. When `μ ∈ L`, this equals `μ`. -/
theorem HasLaw.integral_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    ∫ ω, L.starProjection (μ + σ • Z ω) ∂P = L.starProjection μ := by
  have := hZ.isProbabilityMeasure
  exact integral_of_isCenteredWithCovariance_sub
    (hZ.isCenteredWithCovariance_starProjection_sub L μ σ)

/-- The fitted value `P_L (μ + σ • Z)` has covariance bilinear form
`(u, v) ↦ σ² ⟪u, P_L v⟫`. -/
theorem HasLaw.covarianceBilin_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) (u v : F) :
    covarianceBilin (P.map fun ω ↦ L.starProjection (μ + σ • Z ω)) u v =
      σ ^ 2 * ⟪u, L.starProjection v⟫ := by
  have := hZ.isProbabilityMeasure
  simpa [inner_smul_right] using
    covarianceBilin_of_isCenteredWithCovariance_sub
      (hZ.isCenteredWithCovariance_starProjection_sub L μ σ) u v

/-- **Chi-squared law of the residual sum of squares.** Let `Z` be standard Gaussian, `σ ≠ 0`,
and `μ ∈ L` for a subspace `L` of dimension `p` in `F` of dimension `n`. Then the scaled residual
sum of squares `‖(μ + σ • Z) - P_L (μ + σ • Z)‖² / σ²` has the chi-squared law with `n - p`
degrees of freedom. When `p = n`, `χ²(0)` is the Dirac mass at `0`. -/
theorem HasLaw.chiSquared_norm_sub_starProjection_sq_div
    (hZ : HasLaw Z (stdGaussian F) P) {L : Submodule ℝ F} {μ : F}
    (hμ : μ ∈ L) {σ : ℝ} (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ ‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2 / σ ^ 2)
      (chiSquaredMeasure (finrank ℝ F - finrank ℝ L)) P := by
  have h := hZ.norm_sq_starProjection_add_smul_stdGaussian_div_sq Lᗮ μ hσ
  have hdim : (finrank ℝ Lᗮ : ℝ) = finrank ℝ F - finrank ℝ L := by
    rw [← L.finrank_add_finrank_orthogonal, Nat.cast_add, add_sub_cancel_left]
  rw [Lᗮ.starProjection_apply_eq_zero_iff.2 (L.le_orthogonal_orthogonal hμ), nnNorm_zero,
    zero_div, zero_pow two_ne_zero, noncentralChiSquaredMeasure_zero_noncentrality, hdim] at h
  simpa only [Submodule.starProjection_orthogonal_val] using h

end Subspace

/-! ### Fitted linear functionals and arbitrary-rank designs -/

section LinearFunctionals

variable [MeasurableSpace F] [BorelSpace F]

/-- **Gaussian law of a fitted linear functional.** For a standard Gaussian vector `Z`, a
subspace `L`, vectors `μ, a : F`, and a real `σ`, the fitted functional `⟪a, P_L (μ + σ • Z)⟫`
has the real Gaussian law `N(⟪a, P_L μ⟫, σ² ‖P_L a‖²)`. -/
theorem HasLaw.gaussianReal_inner_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ a : F) (σ : ℝ) :
    HasLaw (fun ω ↦ ⟪a, L.starProjection (μ + σ • Z ω)⟫)
      (gaussianReal ⟪a, L.starProjection μ⟫ (‖σ‖₊ ^ 2 * ‖L.starProjection a‖₊ ^ 2)) P := by
  have hcoord : HasLaw (fun ω ↦ ⟪Z ω, L.starProjection a⟫)
      (gaussianReal 0 (‖L.starProjection a‖₊ ^ 2)) P :=
    (HasLaw.mk (by fun_prop) (map_inner_stdGaussian (L.starProjection a))).comp hZ
  have haff : HasLaw (fun ω ↦ ⟪a, L.starProjection μ⟫ + σ * ⟪Z ω, L.starProjection a⟫)
      (gaussianReal (⟪a, L.starProjection μ⟫ + σ * 0)
        (NNReal.mk (σ ^ 2) (sq_nonneg σ) * ‖L.starProjection a‖₊ ^ 2)) P :=
    (HasLaw.mk (by fun_prop) (gaussianReal_map_const_add_const_mul 0
      (‖L.starProjection a‖₊ ^ 2) ⟪a, L.starProjection μ⟫ σ)).comp hcoord
  have hvar : NNReal.mk (σ ^ 2) (sq_nonneg σ) = ‖σ‖₊ ^ 2 := by
    ext
    simp
  rw [mul_zero, add_zero, hvar] at haff
  refine haff.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [map_add, map_smul, inner_add_right, inner_smul_right,
    ← L.inner_starProjection_left_eq_right a (Z ω), real_inner_comm (L.starProjection a)]

/-- **Gaussian law of a fitted linear functional when `μ ∈ L`.** For a standard Gaussian vector
`Z`, a mean `μ ∈ L`, a vector `a : F`, and a real `σ`, `⟪a, P_L (μ + σ • Z)⟫` has the real
Gaussian law `N(⟪a, μ⟫, σ² ‖P_L a‖²)`. -/
theorem HasLaw.gaussianReal_inner_starProjection_add_smul_of_mem
    (hZ : HasLaw Z (stdGaussian F) P) {L : Submodule ℝ F} {μ : F} (hμ : μ ∈ L)
    (a : F) (σ : ℝ) :
    HasLaw (fun ω ↦ ⟪a, L.starProjection (μ + σ • Z ω)⟫)
      (gaussianReal ⟪a, μ⟫ (‖σ‖₊ ^ 2 * ‖L.starProjection a‖₊ ^ 2)) P := by
  simpa [L.starProjection_eq_self_iff.2 hμ] using
    hZ.gaussianReal_inner_starProjection_add_smul L μ a σ

/-- **Independence of a fitted linear functional from `RSS(Y)`.** For a standard Gaussian vector
`Z`, any subspace `L`, any `μ, a : F`, and any `σ : ℝ`, `⟪a, P_L (μ + σ • Z)⟫` is independent
of the residual sum of squares `‖(μ + σ • Z) - P_L (μ + σ • Z)‖²`. -/
theorem HasLaw.indepFun_inner_starProjection_norm_sub_starProjection_sq
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ a : F) (σ : ℝ) :
    IndepFun (fun ω ↦ ⟪a, L.starProjection (μ + σ • Z ω)⟫)
      (fun ω ↦ ‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2) P :=
  (hZ.indepFun_starProjection_norm_sub_starProjection_sq L μ σ).comp
    (φ := fun y ↦ ⟪a, y⟫) (by fun_prop) measurable_id

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gaussian law of an estimable functional.** For a design `X : E →ₗ[ℝ] F` of any rank and
an almost-sure least-squares solution `bh` for `Y = X β + σ • Z`, the estimable functional
`⟪X† a, bh⟫` has the Gaussian law `N(⟪X† a, β⟫, σ² ‖P_{range X} a‖²)`. -/
theorem HasLaw.gaussianReal_inner_adjoint_isLeastSquares
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) (a : F) :
    HasLaw (fun ω ↦ ⟪X.adjoint a, bh ω⟫)
      (gaussianReal ⟪X.adjoint a, β⟫ (‖σ‖₊ ^ 2 * ‖X.range.starProjection a‖₊ ^ 2)) P := by
  have h := hZ.gaussianReal_inner_starProjection_add_smul_of_mem
    (L := X.range) (LinearMap.mem_range_self X β) a σ
  rw [← LinearMap.adjoint_inner_left] at h
  exact h.congr (hbh.mono fun ω hω ↦ hω.inner_adjoint_eq_inner_starProjection_right a)

/-- **Independence of an estimable functional from `RSS(Y)`.** For a design `X` of any rank and
an almost-sure least-squares solution `bh` for `Y = X β + σ • Z`, `⟪X† a, bh⟫` is independent
of the residual sum of squares `‖Y - X bh‖²`. -/
theorem HasLaw.indepFun_inner_adjoint_isLeastSquares_norm_sub_sq
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) (a : F) :
    IndepFun (fun ω ↦ ⟪X.adjoint a, bh ω⟫)
      (fun ω ↦ ‖X β + σ • Z ω - X (bh ω)‖ ^ 2) P := by
  refine (hZ.indepFun_inner_starProjection_norm_sub_starProjection_sq X.range (X β) a σ).congr
    (hbh.mono fun ω hω ↦ (hω.inner_adjoint_eq_inner_starProjection_right a).symm)
    (hbh.mono fun ω hω ↦ ?_)
  dsimp only
  rw [LinearMap.isLeastSquares_iff_apply_eq_starProjection.1 hω]

/-- **Chi-squared law of `RSS(Y) / σ²` for a design of any rank.** For `σ ≠ 0` and an
almost-sure least-squares solution `bh` for `Y = X β + σ • Z`, `‖Y - X bh‖² / σ²` has the
chi-squared law with `dim F - dim (range X)` degrees of freedom. -/
theorem HasLaw.chiSquared_norm_sub_isLeastSquares_sq_div
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} {β : E} {σ : ℝ} (hσ : σ ≠ 0)
    {bh : Ω → E} (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) :
    HasLaw (fun ω ↦ ‖X β + σ • Z ω - X (bh ω)‖ ^ 2 / σ ^ 2)
      (chiSquaredMeasure (finrank ℝ F - finrank ℝ X.range)) P := by
  refine (hZ.chiSquared_norm_sub_starProjection_sq_div
    (LinearMap.mem_range_self X β) hσ).congr (hbh.mono fun ω hω ↦ ?_)
  dsimp only
  rw [LinearMap.isLeastSquares_iff_apply_eq_starProjection.1 hω]

end LinearFunctionals

/-! ### The least-squares estimator for an injective design -/

section InjectiveDesign

variable [MeasurableSpace F] [BorelSpace F]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian law of the least-squares estimator.** Let `X : E →ₗ[ℝ] F` be an injective design
and let `bh` be almost surely a least-squares solution for `Y = X β + σ • Z`. Then `bh` has a
Gaussian law on `E` (in particular `IsGaussian (P.map bh)`). -/
theorem HasLaw.hasGaussianLaw_isLeastSquares
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} (hX : Function.Injective X)
    {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) :
    HasGaussianLaw bh P := by
  let T := Ring.inverse (X.adjoint ∘ₗ X)
  have hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id := ringInverse_adjoint_comp_self_comp hX
  let L : F →L[ℝ] E := (σ • (T ∘ₗ X.adjoint)).toContinuousLinearMap
  have hG : HasGaussianLaw (fun ω ↦ L (Z ω) + β) P :=
    (hZ.hasGaussianLaw.map_fun L).add_const β
  have heq : (fun ω ↦ L (Z ω) + β) =ᵐ[P] bh :=
    (Filter.EventuallyEq.of_eq (funext fun ω ↦ by simp [L, add_comm])).trans
      (isLeastSquares_ae_eq_add_smul hbh hT).symm
  exact hG.congr heq

/-- **Mean of the least-squares estimator.** For an injective design `X` and an almost-sure
least-squares solution `bh` for `Y = X β + σ • Z`, the Bochner mean of `bh` is `β`. -/
theorem HasLaw.integral_isLeastSquares
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} (hX : Function.Injective X)
    {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) :
    ∫ ω, bh ω ∂P = β := by
  have := hZ.isProbabilityMeasure
  exact integral_of_isCenteredWithCovariance_sub <|
    (hZ.isCenteredWithCovariance_smul_stdGaussian σ).isLeastSquares_sub hbh
      (ringInverse_adjoint_comp_self_comp hX)

/-- **Covariance of the least-squares estimator (left-inverse form).** Let `T` be a left inverse
of `X† ∘ₗ X` and let `bh` be almost surely a least-squares solution for `Y = X β + σ • Z`. Then
the covariance bilinear form of the law of `bh` is `(c, c') ↦ σ² ⟪c, T c'⟫`. -/
theorem HasLaw.covarianceBilin_isLeastSquares
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) (c c' : E) :
    covarianceBilin (P.map bh) c c' = σ ^ 2 * ⟪c, T c'⟫ := by
  have := hZ.isProbabilityMeasure
  simpa [inner_smul_right] using covarianceBilin_of_isCenteredWithCovariance_sub
    ((hZ.isCenteredWithCovariance_smul_stdGaussian σ).isLeastSquares_sub hbh hT) c c'

/-- **Covariance of the least-squares estimator (`Ring.inverse` form).** For an injective design
`X` and an almost-sure least-squares solution `bh` for `Y = X β + σ • Z`, the covariance
bilinear form of the law of `bh` is `(c, c') ↦ σ² ⟪c, (X† X)⁻¹ c'⟫`. -/
theorem HasLaw.covarianceBilin_isLeastSquares_ringInverse
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} (hX : Function.Injective X)
    {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) (c c' : E) :
    covarianceBilin (P.map bh) c c' = σ ^ 2 * ⟪c, Ring.inverse (X.adjoint ∘ₗ X) c'⟫ :=
  hZ.covarianceBilin_isLeastSquares hbh (ringInverse_adjoint_comp_self_comp hX) c c'

/-- **Gaussian law of any linear functional of `bh`.** For an injective design `X` with
`T ∘ₗ X† ∘ₗ X = id` and an almost-sure least-squares solution `bh` for `Y = X β + σ • Z`,
the coordinate `⟪c, bh⟫` has the real Gaussian law `N(⟪c, β⟫, σ² ⟪c, T c⟫)`. -/
theorem HasLaw.gaussianReal_inner_isLeastSquares
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) {T : E →ₗ[ℝ] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) (c : E) :
    HasLaw (fun ω ↦ ⟪c, bh ω⟫) (gaussianReal ⟪c, β⟫ (σ ^ 2 * ⟪c, T c⟫).toNNReal) P := by
  have := hZ.isProbabilityMeasure
  have hX : Function.Injective X := fun x y hxy ↦ by
    have h1 := LinearMap.congr_fun hT x
    have h2 := LinearMap.congr_fun hT y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hxy]
  have hG : HasGaussianLaw bh P := hZ.hasGaussianLaw_isLeastSquares hX hbh
  have hGc : HasGaussianLaw (fun ω ↦ ⟪c, bh ω⟫) P := hG.map_fun (innerSL ℝ c)
  have hmean : ∫ ω, ⟪c, bh ω⟫ ∂P = ⟪c, β⟫ := by
    rw [integral_inner hG.integrable, hZ.integral_isLeastSquares hX hbh]
  have hvar : Var[fun ω ↦ ⟪c, bh ω⟫; P] = σ ^ 2 * ⟪c, T c⟫ := by
    have hmap : MemLp id 2 (P.map bh) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hG.aemeasurable).2 hG.memLp_two
    rw [← hZ.covarianceBilin_isLeastSquares hbh hT c c, covarianceBilin_self hmap c,
      variance_map (by fun_prop) hG.aemeasurable]
    rfl
  exact ⟨hGc.aemeasurable, by rw [hGc.map_eq_gaussianReal, hmean, hvar]⟩

/-- **Independence of the least-squares estimator and the residual vector.** For an injective
design `X` and an almost-sure least-squares solution `bh` for `Y = X β + σ • Z`, `bh` is
independent of the residual `Y - X bh`. -/
theorem HasLaw.indepFun_isLeastSquares_sub
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} (hX : Function.Injective X)
    {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) :
    IndepFun bh (fun ω ↦ X β + σ • Z ω - X (bh ω)) P := by
  let T := Ring.inverse (X.adjoint ∘ₗ X)
  have hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id := ringInverse_adjoint_comp_self_comp hX
  have hlin : Continuous (T ∘ₗ X.adjoint) := LinearMap.continuous_of_finiteDimensional _
  refine ((hZ.indepFun_starProjection_sub_starProjection X.range (X β) σ).comp
    hlin.measurable measurable_id).congr
    (isLeastSquares_ae_eq_comp_starProjection hbh hT).symm
    (hbh.mono fun ω hω ↦ ?_)
  simp [LinearMap.isLeastSquares_iff_apply_eq_starProjection.1 hω]

/-- **Independence of the least-squares estimator and `RSS(Y)`.** For an injective design `X`
and an almost-sure least-squares solution `bh` for `Y = X β + σ • Z`, `bh` is independent of
the residual sum of squares `‖Y - X bh‖²`. -/
theorem HasLaw.indepFun_isLeastSquares_norm_sub_sq
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} (hX : Function.Injective X)
    {β : E} {σ : ℝ} {bh : Ω → E}
    (hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω) (bh ω)) :
    IndepFun bh (fun ω ↦ ‖X β + σ • Z ω - X (bh ω)‖ ^ 2) P :=
  (hZ.indepFun_isLeastSquares_sub hX hbh).comp
    (φ := id) (ψ := fun y : F ↦ ‖y‖ ^ 2) measurable_id (by fun_prop)

/-- Explicit `(X† X)⁻¹ X† Y` form: for an injective design `X`, `β̂(Y) = (X† X)⁻¹ X† Y` has a
Gaussian law on `E`. -/
theorem HasLaw.hasGaussianLaw_ringInverse_adjoint
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} (hX : Function.Injective X)
    (β : E) (σ : ℝ) :
    HasGaussianLaw (fun ω ↦ Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint (X β + σ • Z ω))) P :=
  hZ.hasGaussianLaw_isLeastSquares hX
    (.of_forall fun ω ↦ isLeastSquares_ringInverse_adjoint hX (X β + σ • Z ω))

/-- Explicit `(X† X)⁻¹ X† Y` form: for an injective design `X`, `β̂(Y) = (X† X)⁻¹ X† Y` has
mean `β`. -/
theorem HasLaw.integral_ringInverse_adjoint
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} (hX : Function.Injective X)
    (β : E) (σ : ℝ) :
    ∫ ω, Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint (X β + σ • Z ω)) ∂P = β :=
  hZ.integral_isLeastSquares hX
    (.of_forall fun ω ↦ isLeastSquares_ringInverse_adjoint hX (X β + σ • Z ω))

/-- Explicit `(X† X)⁻¹ X† Y` form: for an injective design `X`, `β̂(Y) = (X† X)⁻¹ X† Y` has
covariance bilinear form `(c, c') ↦ σ² ⟪c, (X† X)⁻¹ c'⟫`. -/
theorem HasLaw.covarianceBilin_ringInverse_adjoint
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} (hX : Function.Injective X)
    (β : E) (σ : ℝ) (c c' : E) :
    covarianceBilin (P.map fun ω ↦ Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint (X β + σ • Z ω)))
        c c' =
      σ ^ 2 * ⟪c, Ring.inverse (X.adjoint ∘ₗ X) c'⟫ :=
  hZ.covarianceBilin_isLeastSquares_ringInverse hX
    (.of_forall fun ω ↦ isLeastSquares_ringInverse_adjoint hX (X β + σ • Z ω)) c c'

/-- Explicit `(X† X)⁻¹ X† Y` form: for an injective design `X`, `β̂(Y) = (X† X)⁻¹ X† Y` is
independent of `RSS(Y) = ‖Y - P_{range X} Y‖²`. -/
theorem HasLaw.indepFun_ringInverse_adjoint_norm_sub_starProjection_sq
    (hZ : HasLaw Z (stdGaussian F) P) {X : E →ₗ[ℝ] F} (hX : Function.Injective X)
    (β : E) (σ : ℝ) :
    IndepFun (fun ω ↦ Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint (X β + σ • Z ω)))
      (fun ω ↦ ‖X β + σ • Z ω - X.range.starProjection (X β + σ • Z ω)‖ ^ 2) P := by
  have hbh : ∀ᵐ ω ∂P, X.IsLeastSquares (X β + σ • Z ω)
      (Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint (X β + σ • Z ω))) :=
    .of_forall fun ω ↦ isLeastSquares_ringInverse_adjoint hX (X β + σ • Z ω)
  refine (hZ.indepFun_isLeastSquares_norm_sub_sq hX hbh).congr .rfl (hbh.mono fun ω hω ↦ ?_)
  dsimp only
  rw [LinearMap.isLeastSquares_iff_apply_eq_starProjection.1 hω]

end InjectiveDesign

/-! ### Worked checks and hypothesis sharpness -/

section Checks

/-- Saturated check (`p = n`): when `L = ⊤`, `RSS = 0` and `χ²(0)` is `Measure.dirac 0`. -/
example [MeasurableSpace F] [BorelSpace F] (hZ : HasLaw Z (stdGaussian F) P) (μ : F)
    {σ : ℝ} (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ ‖μ + σ • Z ω - (⊤ : Submodule ℝ F).starProjection (μ + σ • Z ω)‖ ^ 2 / σ ^ 2)
      (Measure.dirac 0) P := by
  have h := hZ.chiSquared_norm_sub_starProjection_sq_div (L := ⊤) (μ := μ) Submodule.mem_top hσ
  simpa [finrank_top, sub_self, chiSquaredMeasure_zero] using h

/-- Two-dimensional equal-mean check: on `ℝ²` with `L` the line through `(1, 1)`,
`RSS(y) = (y 0 - y 1)² / 2` and `RSS(Y) / σ² ~ χ²(1)`. -/
example {Z : Ω → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin 2))) P) (m : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ ((m + σ * Z ω 0) - (m + σ * Z ω 1)) ^ 2 / 2 / σ ^ 2)
      (chiSquaredMeasure 1) P := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ u
  have hu0 : u ≠ 0 := fun h ↦ by simpa [u] using congrFun (congrArg WithLp.ofLp h) 0
  have hu2 : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [u, Fin.sum_univ_two]
  have hLdim : finrank ℝ L = 1 := finrank_span_singleton hu0
  have hproj (y : EuclideanSpace ℝ (Fin 2)) :
      ‖y - L.starProjection y‖ ^ 2 = (y 0 - y 1) ^ 2 / 2 := by
    rw [Submodule.starProjection_singleton, EuclideanSpace.norm_sq_eq]
    have hinner : ⟪u, y⟫ = y 0 + y 1 := by
      simp [u, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hinner, hu2, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, u,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.ofReal_real_eq_id, id_eq]
    ring
  have h := hZ.chiSquared_norm_sub_starProjection_sq_div (L := L)
    (Submodule.smul_mem L m (Submodule.mem_span_singleton_self u)) hσ
  rw [finrank_euclideanSpace, Fintype.card_fin, hLdim,
    show ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = 1 by norm_num] at h
  refine h.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [hproj]
  simp [u]

/-- Sharpness of `μ ∈ L` in `chiSquared_norm_sub_starProjection_sq_div`: for `F = ℝ`, `L = ⊥`,
`μ = 1 ∉ ⊥`, `σ = 1`, `(1 + Z)²` has mean `2`, whereas `χ²(1)` has mean `1`. -/
example :
    ¬ HasLaw (fun z : ℝ ↦
        ‖(1 : ℝ) + (1 : ℝ) • z - (⊥ : Submodule ℝ ℝ).starProjection (1 + (1 : ℝ) • z)‖ ^ 2 /
          (1 : ℝ) ^ 2)
      (chiSquaredMeasure (finrank ℝ ℝ - finrank ℝ (⊥ : Submodule ℝ ℝ))) (stdGaussian ℝ) := by
  intro h
  have hmean := h.integral_eq
  rw [Module.finrank_self, finrank_bot, Nat.cast_one, Nat.cast_zero, sub_zero,
    integral_id_chiSquaredMeasure zero_le_one] at hmean
  have h2 := ((HasLaw.id (μ := stdGaussian ℝ)).isCenteredWithCovariance_smul_stdGaussian
    1).integral_norm_starProjection_add_sq (⊤ : Submodule ℝ ℝ) (1 : ℝ)
  simp only [Pi.smul_apply, id_eq, one_smul, Submodule.starProjection_top,
    ContinuousLinearMap.id_apply, norm_one, one_pow, finrank_top, Module.finrank_self,
    Nat.cast_one, mul_one] at h2
  have h1 : ∫ z : ℝ, ‖(1 : ℝ) + (1 : ℝ) • z -
      (⊥ : Submodule ℝ ℝ).starProjection (1 + (1 : ℝ) • z)‖ ^ 2 / (1 : ℝ) ^ 2
      ∂stdGaussian ℝ = 2 := by
    simpa [Submodule.starProjection_bot] using h2.trans (by norm_num)
  linarith

/-- Sharpness of `σ ≠ 0` in `chiSquared_norm_sub_starProjection_sq_div`: for `F = ℝ`, `L = ⊥`,
`μ = 0 ∈ ⊥`, `σ = 0`, `RSS / 0² = 0` has mean `0`, whereas `χ²(1)` has mean `1`. -/
example :
    ¬ HasLaw (fun z : ℝ ↦
        ‖(0 : ℝ) + (0 : ℝ) • z - (⊥ : Submodule ℝ ℝ).starProjection (0 + (0 : ℝ) • z)‖ ^ 2 /
          (0 : ℝ) ^ 2)
      (chiSquaredMeasure (finrank ℝ ℝ - finrank ℝ (⊥ : Submodule ℝ ℝ))) (stdGaussian ℝ) := by
  intro h
  have hmean := h.integral_eq
  rw [Module.finrank_self, finrank_bot, Nat.cast_one, Nat.cast_zero, sub_zero,
    integral_id_chiSquaredMeasure zero_le_one] at hmean
  simp at hmean

/-- Sharpness of `Function.Injective X` in `indepFun_isLeastSquares_norm_sub_sq`: for the
non-injective design `X = 0` on `ℝ`, `bh ω = ‖ω‖²` is a least-squares solution for `Y = Z`,
yet `bh = RSS(Y)` has positive variance `2` and is not independent of itself. -/
example :
    ∃ (bh : ℝ → ℝ),
      (∀ ω, (0 : ℝ →ₗ[ℝ] ℝ).IsLeastSquares ((0 : ℝ →ₗ[ℝ] ℝ) 0 + (1 : ℝ) • ω) (bh ω)) ∧
      ¬ IndepFun bh
        (fun ω ↦ ‖(0 : ℝ →ₗ[ℝ] ℝ) 0 + (1 : ℝ) • ω - (0 : ℝ →ₗ[ℝ] ℝ) (bh ω)‖ ^ 2)
        (stdGaussian ℝ) := by
  refine ⟨fun ω ↦ ‖ω‖ ^ 2, fun ω ↦ by simp [LinearMap.isLeastSquares_def], fun hind ↦ ?_⟩
  have hlaw : HasLaw (fun ω : ℝ ↦ ‖ω‖ ^ 2) (chiSquaredMeasure 1) (stdGaussian ℝ) := by
    have h := (HasLaw.id (μ := stdGaussian ℝ)).chiSquared_norm_sub_starProjection_sq_div
      (L := ⊥) (Submodule.zero_mem ⊥) one_ne_zero
    rw [Module.finrank_self, finrank_bot, Nat.cast_one, Nat.cast_zero, sub_zero] at h
    simpa using h
  have hLp : MemLp (fun ω : ℝ ↦ ‖ω‖ ^ 2) 2 (stdGaussian ℝ) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by simp)]
    have h4 := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian ℝ)).memLp (p := 4) (by simp)
    rw [show (fun ω : ℝ ↦ ‖ω‖ ^ 2) = fun ω : ℝ ↦ ‖id ω‖ ^ (2 : ℝ) by funext ω; simp,
      eLpNorm_norm_rpow id aestronglyMeasurable_id zero_lt_two]
    have h4' : eLpNorm id ((2 : ENNReal) * ENNReal.ofReal 2) (stdGaussian ℝ) ≠ ⊤ := by
      rw [show (2 : ENNReal) * ENNReal.ofReal 2 = 4 by norm_num]
      exact h4.eLpNorm_lt_top.ne
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h4'
  have hind' : IndepFun (fun ω : ℝ ↦ ‖ω‖ ^ 2) (fun ω : ℝ ↦ ‖ω‖ ^ 2) (stdGaussian ℝ) := by
    simpa using hind
  have hcov : cov[fun ω : ℝ ↦ ‖ω‖ ^ 2, fun ω : ℝ ↦ ‖ω‖ ^ 2; stdGaussian ℝ] = 0 :=
    hind'.covariance_eq_zero hLp hLp
  have hvar : Var[fun ω : ℝ ↦ ‖ω‖ ^ 2; stdGaussian ℝ] = 2 := by
    rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq,
      variance_id_chiSquaredMeasure zero_le_one, mul_one]
  rw [covariance_self hlaw.aemeasurable, hvar] at hcov
  norm_num at hcov

/-- Four-point uniform white noise on `ℝ²` supported on `(±1, 0)` and `(0, ±1)`. -/
private def fourPointNoise (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![-1, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, -1]

private theorem fourPointNoise_isCenteredWithCovariance :
    TauCeti.IsCenteredWithCovariance fourPointNoise ((1 / 2 : ℝ) • LinearMap.id)
      ((4 : ENNReal)⁻¹ • Measure.count) := by
  have : IsProbabilityMeasure ((4 : ENNReal)⁻¹ • Measure.count : Measure (Fin 4)) :=
    ⟨by simp [ENNReal.inv_mul_cancel]⟩
  have hint (f : Fin 4 → ℝ) :
      ∫ ω, f ω ∂((4 : ENNReal)⁻¹ • Measure.count) = (∑ ω : Fin 4, f ω) / 4 := by
    rw [integral_smul_measure, integral_count, smul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_mul_eq_div]
  refine ⟨MemLp.of_discrete, fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [hint, Fin.sum_univ_four]
    simp [fourPointNoise, PiLp.inner_apply, Fin.sum_univ_two]
  · rw [hint, Fin.sum_univ_four]
    simp [fourPointNoise, PiLp.inner_apply, Fin.sum_univ_two]
    ring

private theorem starProjection_firstAxis (y : EuclideanSpace ℝ (Fin 2)) :
    (ℝ ∙ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).starProjection y =
      WithLp.toLp 2 ![y 0, 0] := by
  have hnorm : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [Fin.sum_univ_two]
  ext k
  rw [Submodule.starProjection_singleton, hnorm]
  have hi : ⟪(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)), y⟫ = y 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases k <;> simp [hi]

/-- Sharpness of Gaussianity: the four-point error `fourPointNoise` on `ℝ²` is white noise of
variance `1 / 2`, yet for `L = span {(1, 0)}` the fitted value `(ε₁, 0)` and residual sum of
squares `ε₂² = 1 - ε₁²` are dependent. -/
example :
    let P : Measure (Fin 4) := (4 : ENNReal)⁻¹ • Measure.count
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ℝ ∙ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
    IsProbabilityMeasure P ∧
    TauCeti.IsCenteredWithCovariance fourPointNoise ((1 / 2 : ℝ) • LinearMap.id) P ∧
    ¬ IndepFun (fun ω ↦ L.starProjection (fourPointNoise ω))
      (fun ω ↦ ‖fourPointNoise ω - L.starProjection (fourPointNoise ω)‖ ^ 2) P := by
  intro P L
  refine ⟨⟨by simp [P, ENNReal.inv_mul_cancel]⟩,
    fourPointNoise_isCenteredWithCovariance, fun hind ↦ ?_⟩
  have hrss (y : EuclideanSpace ℝ (Fin 2)) : ‖y - L.starProjection y‖ ^ 2 = y 1 ^ 2 := by
    rw [starProjection_firstAxis, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 = 0}
  let B : Set ℝ := {r | r = 0}
  have hA : MeasurableSet A := isClosed_eq (by fun_prop) continuous_const |>.measurableSet
  have hB : MeasurableSet B := isClosed_eq continuous_id continuous_const |>.measurableSet
  have heq := indepFun_iff_measure_inter_preimage_eq_mul.1 hind A B hA hB
  have hpreA : (fun ω ↦ L.starProjection (fourPointNoise ω)) ⁻¹' A = {2, 3} := by
    ext ω; fin_cases ω <;> simp [A, L, starProjection_firstAxis, fourPointNoise]
  have hpreB : (fun ω ↦ ‖fourPointNoise ω - L.starProjection (fourPointNoise ω)‖ ^ 2) ⁻¹' B =
      {0, 1} := by
    ext ω; fin_cases ω <;> simp [B, hrss, fourPointNoise]
  rw [hpreA, hpreB] at heq
  have hinter : ({2, 3} : Set (Fin 4)) ∩ {0, 1} = ∅ := by
    ext ω; fin_cases ω <;> simp
  rw [hinter, measure_empty] at heq
  have hm1 : P ({2, 3} : Set (Fin 4)) = 2 / 4 := by
    simp [P, Measure.count_apply, Set.encard_pair, div_eq_mul_inv, mul_comm]
  have hm2 : P ({0, 1} : Set (Fin 4)) = 2 / 4 := by
    simp [P, Measure.count_apply, Set.encard_pair, div_eq_mul_inv, mul_comm]
  rw [hm1, hm2] at heq
  exact (by norm_num : (0 : ENNReal) ≠ (2 / 4) * (2 / 4)) heq

end Checks

end ProbabilityTheory
