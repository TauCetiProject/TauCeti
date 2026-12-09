/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Projection
public import TauCeti.Probability.Distributions.NoncentralT.Basic

/-!
# The studentized functional of a Gaussian linear model and the `t` law

Let `Z` be a standard Gaussian vector in a finite-dimensional real inner product space `F`, let
`σ ≠ 0`, and let `Y = μ + σ Z`. For a subspace `M` of dimension `ν ≥ 1` orthogonal to the mean
`μ`, a nonzero vector `a` orthogonal to `M` and a real `t₀`, the studentized functional
`(⟪a, Y⟫ - t₀) / (‖a‖ √(‖P_M Y‖² / ν))` has the noncentral `t` law with `ν` degrees of freedom
and noncentrality `(⟪a, μ⟫ - t₀) / (|σ| ‖a‖)`. For `t₀ = ⟪a, μ⟫` it is Student's law. Only
`|σ|` enters the noncentrality, not the sign of `σ`.

In a linear model the mean lies in a subspace `L` of dimension `p < n = dim F`, and the
denominator comes from the residual space `M = Lᗮ` of dimension `n - p`. With
`RSS = ‖Y - P_L Y‖²`, `s = √(RSS / (n - p))` and a vector `a` with `P_L a ≠ 0`, the statistic
`(⟪a, P_L Y⟫ - t₀) / (‖P_L a‖ s)` studentizes the least-squares estimator `⟪a, P_L Y⟫` of
`⟪a, μ⟫`; it has the noncentral `t` law with `n - p` degrees of freedom and noncentrality
`(⟪a, μ⟫ - t₀) / (|σ| ‖P_L a‖)`. Consequently, for every real `q`, the random interval with
endpoints `⟪a, P_L Y⟫ ± q ‖P_L a‖ s` contains `⟪a, μ⟫` with probability exactly the mass that
Student's law with `n - p` degrees of freedom gives to `[-q, q]`: this is the exact `t`
confidence interval for a linear functional of the mean.

## Main results

* `ProbabilityTheory.HasLaw.noncentralT_studentized`: the noncentral `t` law of the studentized
  functional, and `ProbabilityTheory.HasLaw.studentT_studentized` its central case.
* `ProbabilityTheory.HasLaw.measureReal_inner_mem_Icc_studentized`: the coverage probability of
  the interval `⟪a, Y⟫ ± q ‖a‖ √(‖P_M Y‖² / ν)` for `⟪a, μ⟫`.
* `ProbabilityTheory.HasLaw.noncentralT_studentized_starProjection`,
  `ProbabilityTheory.HasLaw.measureReal_inner_mem_Icc_starProjection`: the same two statements
  for the least-squares estimator `⟪a, P_L Y⟫` in a linear model, studentized by the residual
  sum of squares.

## References

* D. Chua, *Part IB Statistics*, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  §§3.5–3.6.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

open TauCeti.Probability

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → F} {σ : ℝ}

/-! ### The studentized functional -/

section Studentized

variable {M : Submodule ℝ F} {μ a : F}

/-- **The studentized functional.** Let `Z` be standard Gaussian, `σ ≠ 0`, and let `M` be a
subspace of dimension `ν ≥ 1`. For a mean `μ` and a nonzero vector `a`, both orthogonal to `M`,
and a real `t₀`, the statistic `(⟪a, μ + σ Z⟫ - t₀) / (‖a‖ √(‖P_M (μ + σ Z)‖² / ν))` has the
noncentral `t` law with `ν` degrees of freedom and noncentrality `(⟪a, μ⟫ - t₀) / (|σ| ‖a‖)`. -/
theorem HasLaw.noncentralT_studentized (hZ : HasLaw Z (stdGaussian F) P)
    (hM : 0 < finrank ℝ M) (hμ : μ ∈ Mᗮ) (ha : a ∈ Mᗮ) (ha₀ : a ≠ 0) (hσ : σ ≠ 0) (t₀ : ℝ) :
    HasLaw (fun ω ↦ (⟪a, μ + σ • Z ω⟫ - t₀) /
        (‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M)))
      (noncentralTMeasure (finrank ℝ M) ((⟪a, μ⟫ - t₀) / (|σ| * ‖a‖))) P := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha₀
  have hσ' : |σ| ≠ 0 := abs_ne_zero.2 hσ
  -- The unit vector along `a`, turned by the sign of `σ`: `⟪Z, u⟫` is standard normal.
  set u : F := (σ / (|σ| * ‖a‖)) • a with hu
  have hu₁ : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_norm]
    field_simp
  have hW : HasLaw (fun ω ↦ ⟪Z ω, u⟫) (gaussianReal 0 1) P :=
    (HasLaw.mk (by fun_prop) (map_inner_stdGaussian_of_norm_eq_one hu₁)).fun_comp hZ
  have hV := hZ.norm_sq_orthogonalProjectionOnto_stdGaussian M
  -- `⟪Z, u⟫` only sees the projection of `Z` onto `Mᗮ`, which is independent of its projection
  -- onto `M`.
  have hind : IndepFun (fun ω ↦ ⟪Z ω, u⟫)
      (fun ω ↦ ‖M.orthogonalProjectionOnto (Z ω)‖ ^ 2) P := by
    have h := (hZ.indepFun_orthogonalProjectionOnto_stdGaussian M.isOrtho_orthogonal_left).comp
      (φ := fun y : Mᗮ ↦ ⟪(y : F), u⟫) (ψ := fun y : M ↦ ‖y‖ ^ 2) (by fun_prop) (by fun_prop)
    convert h using 2 with ω
    · rw [Function.comp_apply, ← Submodule.starProjection_apply,
        Submodule.inner_starProjection_left_eq_right,
        Mᗮ.starProjection_eq_self_iff.2 (Mᗮ.smul_mem _ ha)]
    · rfl
  refine (hasLaw_noncentralT_of_gaussian_chiSquared (by exact_mod_cast hM) hind hW hV).congr
    (.of_forall fun ω ↦ ?_)
  -- Since `μ ⊥ M`, the denominator is `|σ| ‖a‖ √(‖P_M Z‖² / ν)`.
  have hden : ‖M.starProjection (μ + σ • Z ω)‖ = |σ| * ‖M.orthogonalProjectionOnto (Z ω)‖ := by
    rw [map_add, M.starProjection_apply_eq_zero_iff.2 hμ, zero_add, map_smul, norm_smul,
      Real.norm_eq_abs, Submodule.starProjection_apply, Submodule.norm_coe]
  dsimp only
  rw [hden, mul_pow, sq_abs, mul_div_assoc, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq_eq_abs,
    hu, inner_smul_right, inner_add_right, inner_smul_right, real_inner_comm (Z ω)]
  field_simp
  ring

/-- **The studentized functional, central case.** Under the hypotheses of
`ProbabilityTheory.HasLaw.noncentralT_studentized`, the statistic
`(⟪a, μ + σ Z⟫ - ⟪a, μ⟫) / (‖a‖ √(‖P_M (μ + σ Z)‖² / ν))` has Student's law with `ν` degrees of
freedom. -/
theorem HasLaw.studentT_studentized (hZ : HasLaw Z (stdGaussian F) P)
    (hM : 0 < finrank ℝ M) (hμ : μ ∈ Mᗮ) (ha : a ∈ Mᗮ) (ha₀ : a ≠ 0) (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ (⟪a, μ + σ • Z ω⟫ - ⟪a, μ⟫) /
        (‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M)))
      (studentTMeasure (finrank ℝ M)) P := by
  simpa [noncentralTMeasure_zero_noncentrality] using
    hZ.noncentralT_studentized hM hμ ha ha₀ hσ ⟪a, μ⟫

/-- **The `t` confidence interval.** Under the hypotheses of
`ProbabilityTheory.HasLaw.noncentralT_studentized`, for every real `q` the random interval with
endpoints `⟪a, μ + σ Z⟫ ± q ‖a‖ √(‖P_M (μ + σ Z)‖² / ν)` contains `⟪a, μ⟫` with probability the
mass that Student's law with `ν` degrees of freedom gives to `[-q, q]`. -/
theorem HasLaw.measureReal_inner_mem_Icc_studentized (hZ : HasLaw Z (stdGaussian F) P)
    (hM : 0 < finrank ℝ M) (hμ : μ ∈ Mᗮ) (ha : a ∈ Mᗮ) (ha₀ : a ≠ 0) (hσ : σ ≠ 0) (q : ℝ) :
    P.real {ω | ⟪a, μ⟫ ∈ Icc
        (⟪a, μ + σ • Z ω⟫ - q * (‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M)))
        (⟪a, μ + σ • Z ω⟫ + q * (‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M)))} =
      (studentTMeasure (finrank ℝ M)).real (Icc (-q) q) := by
  have hT := hZ.studentT_studentized hM hμ ha ha₀ hσ
  -- Almost surely the denominator is positive, since `‖P_M Y‖² / σ²` has a chi-squared law
  -- with `ν ≥ 1` degrees of freedom, which has no atom at `0`.
  have hpos : ∀ᵐ ω ∂P,
      0 < ‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M) := by
    have hV := hZ.norm_sq_starProjection_add_smul_stdGaussian_div_sq M μ hσ
    rw [M.starProjection_apply_eq_zero_iff.2 hμ, nnNorm_zero, zero_div, zero_pow two_ne_zero,
      noncentralChiSquaredMeasure_zero_noncentrality] at hV
    have h₀ : P {ω | ‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / σ ^ 2 = 0} = 0 := by
      rw [hV.measure_eq (p := (· = 0)) (measurableSet_singleton 0)]
      exact chiSquaredMeasure_singleton (by exact_mod_cast hM) 0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₀] with ω hω
    have hω' : 0 < ‖M.starProjection (μ + σ • Z ω)‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) fun h ↦ hω (by rw [← h, zero_div])
    exact mul_pos (norm_pos_iff.2 ha₀) (Real.sqrt_pos.2 (div_pos hω' (by exact_mod_cast hM)))
  have h := hT.measureReal_eq (p := (· ∈ Icc (-q) q)) measurableSet_Icc
  rw [ofPred_mem_eq] at h
  rw [← h]
  refine measureReal_congr (hpos.mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, mem_Icc, le_div_iff₀ hω, div_le_iff₀ hω]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end Studentized

/-! ### The least-squares estimator of a functional of the mean -/

section LinearModel

variable {L : Submodule ℝ F} {μ a : F}

/-- **The studentized least-squares estimator.** Let `Z` be standard Gaussian and `σ ≠ 0`, let
the mean `μ` lie in a subspace `L` of dimension `p < n = dim F`, and put `Y = μ + σ Z` and
`RSS = ‖Y - P_L Y‖²`. For a vector `a` with `P_L a ≠ 0` and a real `t₀`, the statistic
`(⟪a, P_L Y⟫ - t₀) / (‖P_L a‖ √(RSS / (n - p)))` has the noncentral `t` law with `n - p` degrees
of freedom and noncentrality `(⟪a, μ⟫ - t₀) / (|σ| ‖P_L a‖)`. -/
theorem HasLaw.noncentralT_studentized_starProjection (hZ : HasLaw Z (stdGaussian F) P)
    (hp : finrank ℝ L < finrank ℝ F) (hμ : μ ∈ L) (ha : L.starProjection a ≠ 0) (hσ : σ ≠ 0)
    (t₀ : ℝ) :
    HasLaw (fun ω ↦ (⟪a, L.starProjection (μ + σ • Z ω)⟫ - t₀) /
        (‖L.starProjection a‖ *
          √(‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2 / (finrank ℝ F - finrank ℝ L))))
      (noncentralTMeasure (finrank ℝ F - finrank ℝ L)
        ((⟪a, μ⟫ - t₀) / (|σ| * ‖L.starProjection a‖))) P := by
  have hdimM : (finrank ℝ Lᗮ : ℝ) = finrank ℝ F - finrank ℝ L := by
    rw [← L.finrank_add_finrank_orthogonal, Nat.cast_add, add_sub_cancel_left]
  have hM : 0 < finrank ℝ Lᗮ := by
    have := L.finrank_add_finrank_orthogonal
    omega
  have h := hZ.noncentralT_studentized (M := Lᗮ) hM
    (L.le_orthogonal_orthogonal hμ) (L.le_orthogonal_orthogonal (L.starProjection_apply_mem a))
    ha hσ t₀
  rw [hdimM] at h
  simp_rw [Submodule.inner_starProjection_left_eq_right, L.starProjection_eq_self_iff.2 hμ,
    Submodule.starProjection_orthogonal_val] at h
  exact h

/-- **The `t` confidence interval for a functional of the mean.** Under the hypotheses of
`ProbabilityTheory.HasLaw.noncentralT_studentized_starProjection`, for every real `q` the random
interval with endpoints `⟪a, P_L Y⟫ ± q ‖P_L a‖ √(RSS / (n - p))` contains `⟪a, μ⟫` with
probability the mass that Student's law with `n - p` degrees of freedom gives to `[-q, q]`. -/
theorem HasLaw.measureReal_inner_mem_Icc_starProjection (hZ : HasLaw Z (stdGaussian F) P)
    (hp : finrank ℝ L < finrank ℝ F) (hμ : μ ∈ L) (ha : L.starProjection a ≠ 0) (hσ : σ ≠ 0)
    (q : ℝ) :
    P.real {ω | ⟪a, μ⟫ ∈ Icc
        (⟪a, L.starProjection (μ + σ • Z ω)⟫ - q * (‖L.starProjection a‖ *
          √(‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2 / (finrank ℝ F - finrank ℝ L))))
        (⟪a, L.starProjection (μ + σ • Z ω)⟫ + q * (‖L.starProjection a‖ *
          √(‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2 /
            (finrank ℝ F - finrank ℝ L))))} =
      (studentTMeasure (finrank ℝ F - finrank ℝ L)).real (Icc (-q) q) := by
  have hdimM : (finrank ℝ Lᗮ : ℝ) = finrank ℝ F - finrank ℝ L := by
    rw [← L.finrank_add_finrank_orthogonal, Nat.cast_add, add_sub_cancel_left]
  have hM : 0 < finrank ℝ Lᗮ := by
    have := L.finrank_add_finrank_orthogonal
    omega
  have h := hZ.measureReal_inner_mem_Icc_studentized (M := Lᗮ) hM
    (L.le_orthogonal_orthogonal hμ) (L.le_orthogonal_orthogonal (L.starProjection_apply_mem a))
    ha hσ q
  rw [hdimM] at h
  simp_rw [Submodule.inner_starProjection_left_eq_right, L.starProjection_eq_self_iff.2 hμ,
    Submodule.starProjection_orthogonal_val] at h
  exact h

end LinearModel

end ProbabilityTheory
