/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Nested
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Projection
public import TauCeti.Probability.Distributions.NoncentralF.Basic

/-!
# The variance ratio of a Gaussian linear model and the `F`-test

Let `Z` be a standard Gaussian vector in a finite-dimensional real inner product space `F`, let
`σ ≠ 0`, and let `Y = μ + σ Z`. For orthogonal subspaces `K` and `M` of dimensions `k ≥ 1` and
`ν ≥ 1`, a mean `μ` orthogonal to `M` and any vector `m₀`, the variance ratio
`(‖P_K (Y - m₀)‖² / k) / (‖P_M Y‖² / ν)` has the noncentral `F` law with degrees `k` and `ν`
and noncentrality `‖P_K (μ - m₀)‖² / σ²`. When `P_K (μ - m₀) = 0` it is the Fisher–Snedecor law.
The denominator may come from any subspace `M` orthogonal to the mean, not only from the whole
residual space.

In a linear model the mean lies in a subspace `L` of dimension `p < n = dim F`. For a submodel
`L₀ ≤ L` of dimension `p₀ < p` and a vector `m₀ ∈ L`, take `K = L₀ᗮ ⊓ L` and `M = Lᗮ`. With
`RSS = ‖Y - P_L Y‖²` and `RSS₀ = ‖(Y - m₀) - P_{L₀} (Y - m₀)‖²`, the statistic
`((RSS₀ - RSS) / (p - p₀)) / (RSS / (n - p))` of the `F`-test of the hypothesis `μ - m₀ ∈ L₀`
has the noncentral `F` law with degrees `p - p₀` and `n - p` and noncentrality the squared
distance from `μ - m₀` to `L₀`, divided by `σ²`. Under the hypothesis this is the Fisher–Snedecor
law, which gives the test its size, and under every alternative the noncentral law gives its
power.

With one degree of freedom, `K` the line through a nonzero `a ∈ Mᗮ`, the variance ratio is the
square of the studentized functional `(⟪a, Y⟫ - t₀) / (‖a‖ √(‖P_M Y‖² / ν))`, whose square
therefore has the noncentral `F` law with degrees `1` and `ν` and noncentrality
`((⟪a, μ⟫ - t₀) / (|σ| ‖a‖))²`.

## Main results

* `ProbabilityTheory.HasLaw.noncentralF_variance_ratio`: the noncentral `F` law of the variance
  ratio, and `ProbabilityTheory.HasLaw.fisherSnedecor_variance_ratio` its central case.
* `ProbabilityTheory.HasLaw.noncentralF_nested`,
  `ProbabilityTheory.HasLaw.fisherSnedecor_nested`: the laws of the `F` statistic of a submodel,
  under every alternative and under the hypothesis.
* `ProbabilityTheory.HasLaw.noncentralF_sq_studentized`: the law of the square of the studentized
  functional.

## References

* D. Chua, *Part IB Statistics*, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  §3.8.
* C. R. Shalizi, *The Truth About Linear Regression*, draft textbook (2025), Chapter 16.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

open TauCeti.Probability

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → F} {σ : ℝ}

/-! ### The variance ratio -/

section VarianceRatio

variable {K M : Submodule ℝ F} {μ : F}

/-- **The variance ratio.** Let `Z` be standard Gaussian and `σ ≠ 0`, and let `K` and `M` be
orthogonal subspaces of dimensions `k ≥ 1` and `ν ≥ 1`. For a mean `μ` orthogonal to `M` and any
vector `m₀`, the ratio `(‖P_K (μ + σ Z - m₀)‖² / k) / (‖P_M (μ + σ Z)‖² / ν)` has the noncentral
`F` law with degrees `k` and `ν` and noncentrality `‖P_K (μ - m₀)‖² / σ²`. -/
theorem HasLaw.noncentralF_variance_ratio (hZ : HasLaw Z (stdGaussian F) P) (hKM : K ⟂ M)
    (hK : 0 < finrank ℝ K) (hM : 0 < finrank ℝ M) (hμ : μ ∈ Mᗮ) (hσ : σ ≠ 0) (m₀ : F) :
    HasLaw (fun ω ↦ (‖K.starProjection (μ + σ • Z ω - m₀)‖ ^ 2 / finrank ℝ K) /
        (‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M))
      (noncentralFMeasure (finrank ℝ K) (finrank ℝ M)
        ((‖K.starProjection (μ - m₀)‖₊ / ‖σ‖₊) ^ 2)) P := by
  have hX := hZ.norm_sq_starProjection_add_smul_stdGaussian_div_sq K (μ - m₀) hσ
  have hY := hZ.norm_sq_starProjection_add_smul_stdGaussian_div_sq M μ hσ
  rw [M.starProjection_apply_eq_zero_iff.2 hμ, nnNorm_zero, zero_div, zero_pow two_ne_zero,
    noncentralChiSquaredMeasure_zero_noncentrality] at hY
  -- The two squared lengths are functions of the independent projections of `Z` onto `K`
  -- and `M`.
  have hind : IndepFun (fun ω ↦ ‖K.starProjection (μ - m₀ + σ • Z ω)‖ ^ 2 / σ ^ 2)
      (fun ω ↦ ‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / σ ^ 2) P := by
    have h := (hZ.indepFun_orthogonalProjectionOnto_stdGaussian hKM).comp
      (φ := fun y : K ↦ ‖K.orthogonalProjectionOnto (μ - m₀) + σ • y‖ ^ 2 / σ ^ 2)
      (ψ := fun y : M ↦ ‖M.orthogonalProjectionOnto μ + σ • y‖ ^ 2 / σ ^ 2)
      (by fun_prop) (by fun_prop)
    convert h using 2 with ω <;>
      simp only [Function.comp_apply, map_add, map_smul, Submodule.starProjection_apply,
        ← Submodule.coe_smul, ← Submodule.coe_add, Submodule.norm_coe]
  refine (hasLaw_noncentralF_of_noncentralChiSquared (by exact_mod_cast hK)
    (by exact_mod_cast hM) hind hX hY).congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [sub_add_eq_add_sub, div_right_comm _ (σ ^ 2), div_right_comm (‖_‖ ^ 2) (σ ^ 2),
    div_div_div_cancel_right₀ (pow_ne_zero 2 hσ)]

/-- **The variance ratio, central case.** Under the hypotheses of
`ProbabilityTheory.HasLaw.noncentralF_variance_ratio`, if moreover `P_K (μ - m₀) = 0`, the
variance ratio has the Fisher–Snedecor law with degrees `k` and `ν`. -/
theorem HasLaw.fisherSnedecor_variance_ratio (hZ : HasLaw Z (stdGaussian F) P) (hKM : K ⟂ M)
    (hK : 0 < finrank ℝ K) (hM : 0 < finrank ℝ M) (hμ : μ ∈ Mᗮ) (hσ : σ ≠ 0) {m₀ : F}
    (hm₀ : K.starProjection (μ - m₀) = 0) :
    HasLaw (fun ω ↦ (‖K.starProjection (μ + σ • Z ω - m₀)‖ ^ 2 / finrank ℝ K) /
        (‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M))
      (fisherSnedecorMeasure (finrank ℝ K) (finrank ℝ M)) P := by
  simpa [hm₀, noncentralFMeasure_zero_noncentrality] using
    hZ.noncentralF_variance_ratio hKM hK hM hμ hσ m₀

end VarianceRatio

/-! ### The `F`-test of a submodel -/

section Nested

variable {L₀ L : Submodule ℝ F} {μ m₀ : F}

/-- **The `F`-test of a submodel.** Let `Z` be standard Gaussian and `σ ≠ 0`, let the mean `μ`
lie in a subspace `L` of dimension `p < n = dim F`, and let `L₀ ≤ L` be a subspace of dimension
`p₀ < p` and `m₀ ∈ L`. Put `Y = μ + σ Z`, `RSS = ‖Y - P_L Y‖²` and
`RSS₀ = ‖(Y - m₀) - P_{L₀} (Y - m₀)‖²`. Then `((RSS₀ - RSS) / (p - p₀)) / (RSS / (n - p))` has
the noncentral `F` law with degrees `p - p₀` and `n - p` and noncentrality
`‖(μ - m₀) - P_{L₀} (μ - m₀)‖² / σ²`, the squared distance from `μ - m₀` to `L₀` divided by
`σ²`. -/
theorem HasLaw.noncentralF_nested (hZ : HasLaw Z (stdGaussian F) P) (hL₀L : L₀ ≤ L)
    (hp₀ : finrank ℝ L₀ < finrank ℝ L) (hp : finrank ℝ L < finrank ℝ F) (hμ : μ ∈ L)
    (hm₀ : m₀ ∈ L) (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦
        ((‖μ + σ • Z ω - m₀ - L₀.starProjection (μ + σ • Z ω - m₀)‖ ^ 2 -
            ‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2) /
          (finrank ℝ L - finrank ℝ L₀)) /
        (‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2 / (finrank ℝ F - finrank ℝ L)))
      (noncentralFMeasure (finrank ℝ L - finrank ℝ L₀) (finrank ℝ F - finrank ℝ L)
        ((‖μ - m₀ - L₀.starProjection (μ - m₀)‖₊ / ‖σ‖₊) ^ 2)) P := by
  have hdimK : (finrank ℝ (L₀ᗮ ⊓ L : Submodule ℝ F) : ℝ) = finrank ℝ L - finrank ℝ L₀ := by
    rw [← Submodule.finrank_add_inf_finrank_orthogonal hL₀L, Nat.cast_add, add_sub_cancel_left]
  have hdimM : (finrank ℝ Lᗮ : ℝ) = finrank ℝ F - finrank ℝ L := by
    rw [← L.finrank_add_finrank_orthogonal, Nat.cast_add, add_sub_cancel_left]
  have hK : 0 < finrank ℝ (L₀ᗮ ⊓ L : Submodule ℝ F) := by
    have := Submodule.finrank_add_inf_finrank_orthogonal hL₀L
    omega
  have hM : 0 < finrank ℝ Lᗮ := by
    have := L.finrank_add_finrank_orthogonal
    omega
  have hP := Submodule.starProjection_sub_starProjection_of_le hL₀L
  -- Shifting by `m₀ ∈ L` does not change the residual of `L`.
  have hres (y : F) : y - m₀ - L.starProjection (y - m₀) = y - L.starProjection y := by
    rw [map_sub, L.starProjection_eq_self_iff.2 hm₀, sub_sub_sub_cancel_right]
  have hdist : (L₀ᗮ ⊓ L).starProjection (μ - m₀) = μ - m₀ - L₀.starProjection (μ - m₀) := by
    rw [← hP, sub_apply, L.starProjection_eq_self_iff.2 (L.sub_mem hμ hm₀)]
  have h := hZ.noncentralF_variance_ratio (Submodule.isOrtho_orthogonal_right L |>.mono_left
    inf_le_right) hK hM (L.le_orthogonal_orthogonal hμ) hσ m₀
  rw [hdimK, hdimM, hdist] at h
  refine h.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  -- The extra sum of squares `RSS₀ - RSS` is the squared length of the projection onto
  -- `L₀ᗮ ⊓ L`, by Pythagoras for the nested subspaces `L₀ ≤ L`.
  rw [Submodule.starProjection_orthogonal_val, ← hP, sub_apply,
    Submodule.norm_sub_starProjection_sq_of_le hL₀L, hres, add_sub_cancel_left]

/-- **The `F`-test of a submodel, under the hypothesis.** Under the hypotheses of
`ProbabilityTheory.HasLaw.noncentralF_nested`, if moreover `μ - m₀ ∈ L₀`, the statistic
`((RSS₀ - RSS) / (p - p₀)) / (RSS / (n - p))` has the Fisher–Snedecor law with degrees `p - p₀`
and `n - p`. -/
theorem HasLaw.fisherSnedecor_nested (hZ : HasLaw Z (stdGaussian F) P) (hL₀L : L₀ ≤ L)
    (hp₀ : finrank ℝ L₀ < finrank ℝ L) (hp : finrank ℝ L < finrank ℝ F) (hμ : μ ∈ L)
    (hm₀ : m₀ ∈ L) (hσ : σ ≠ 0) (hμm₀ : μ - m₀ ∈ L₀) :
    HasLaw (fun ω ↦
        ((‖μ + σ • Z ω - m₀ - L₀.starProjection (μ + σ • Z ω - m₀)‖ ^ 2 -
            ‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2) /
          (finrank ℝ L - finrank ℝ L₀)) /
        (‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2 / (finrank ℝ F - finrank ℝ L)))
      (fisherSnedecorMeasure (finrank ℝ L - finrank ℝ L₀) (finrank ℝ F - finrank ℝ L)) P := by
  simpa [L₀.starProjection_eq_self_iff.2 hμm₀, noncentralFMeasure_zero_noncentrality] using
    hZ.noncentralF_nested hL₀L hp₀ hp hμ hm₀ hσ

end Nested

/-! ### One degree of freedom -/

section OneDegree

variable {M : Submodule ℝ F} {μ a : F}

/-- **The square of the studentized functional.** Let `Z` be standard Gaussian, `σ ≠ 0`, and
let `M` be a subspace of dimension `ν ≥ 1`. For a mean `μ` and a nonzero vector `a`, both
orthogonal to `M`, and a real `t₀`, the square of
`(⟪a, μ + σ Z⟫ - t₀) / (‖a‖ √(‖P_M (μ + σ Z)‖² / ν))` has the noncentral `F` law with degrees
`1` and `ν` and noncentrality `((⟪a, μ⟫ - t₀) / (|σ| ‖a‖))²`. It is the variance ratio of
`ProbabilityTheory.HasLaw.noncentralF_variance_ratio` for the line `K` through `a`. -/
theorem HasLaw.noncentralF_sq_studentized (hZ : HasLaw Z (stdGaussian F) P)
    (hM : 0 < finrank ℝ M) (hμ : μ ∈ Mᗮ) (ha : a ∈ Mᗮ) (ha₀ : a ≠ 0) (hσ : σ ≠ 0)
    (t₀ : ℝ) :
    HasLaw (fun ω ↦ ((⟪a, μ + σ • Z ω⟫ - t₀) /
        (‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M))) ^ 2)
      (noncentralFMeasure 1 (finrank ℝ M) (‖(⟪a, μ⟫ - t₀) / (|σ| * ‖a‖)‖₊ ^ 2)) P := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha₀
  -- The vector `m₀` on the line through `a` with `⟪a, m₀⟫ = t₀`.
  set m₀ : F := (t₀ / ‖a‖ ^ 2) • a with hm₀
  have hinner (y : F) : ⟪a, y - m₀⟫ = ⟪a, y⟫ - t₀ := by
    rw [inner_sub_right, hm₀, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 ha')]
  have hnorm (y : F) : ‖(ℝ ∙ a).starProjection (y - m₀)‖ = |⟪a, y⟫ - t₀| / ‖a‖ := by
    rw [Submodule.starProjection_singleton, norm_smul, hinner]
    simp only [RCLike.ofReal_real_eq_id, id, Real.norm_eq_abs, abs_div, abs_pow, abs_norm]
    field_simp
  have hKM : (ℝ ∙ a) ⟂ M :=
    Submodule.isOrtho_iff_le.2 ((Submodule.span_singleton_le_iff_mem a Mᗮ).2 ha)
  have h := hZ.noncentralF_variance_ratio hKM (by rw [finrank_span_singleton ha₀]; norm_num) hM
    hμ hσ m₀
  rw [finrank_span_singleton ha₀, Nat.cast_one] at h
  convert h using 2 with ω
  · rw [hnorm, div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    ring
  · congr 1
    rw [← NNReal.coe_inj]
    simp only [NNReal.coe_div, coe_nnNorm, hnorm, Real.norm_eq_abs, abs_div, abs_mul, abs_abs,
      abs_norm, div_div, mul_comm]

end OneDegree

end ProbabilityTheory
