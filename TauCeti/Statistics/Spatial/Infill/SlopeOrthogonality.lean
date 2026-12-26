/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.GaussianField.Law
public import TauCeti.Statistics.Spatial.Infill.QuadraticVariation
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Different slopes give orthogonal Gaussian laws on `[0, 1]`

Let `K` be a stationary covariance on `ℝ` with `K(t) = C - D |t| + o(|t|)` near `0` and a
bounded second derivative on `(0, 1]`. Half the quadratic variation
`U_n = ½ ∑_{j < n} (Z ((j + 1) / n) - Z (j / n))²` of a centred stationary Gaussian process with
covariance `K` converges to the slope `D` in mean square. Since `U_n` only reads the path on
`[0, 1]`, the slope `D` is determined, almost surely, by one path observed on `[0, 1]`. Two
centred Gaussian laws on `[0, 1]` whose covariances have different slopes are therefore mutually
singular.

## Main results

* `TauCeti.tendsto_quadraticVariation_of_contDiffOn`: for a stationary Gaussian process whose
  stationary covariance is `C - D |t| + o(|t|)` with a bounded second derivative on `(0, 1]`,
  `E (U_n - D)² → 0`.
* `TauCeti.tendstoInMeasure_halfQuadraticVariation_gaussianFieldLaw`: under the centred Gaussian
  law on `[0, 1] → ℝ` with covariance `K (s - t)`, the statistic `U_n` of the path (extended
  constantly outside `[0, 1]`) converges in measure to `D`.
* `TauCeti.gaussianFieldLaw_mutuallySingular_of_slope_ne_of_contDiffOn`: if `K₀` and `K₁` are of
  this form with slopes `D₀ ≠ D₁`, the centred Gaussian laws on `[0, 1] → ℝ` with covariances
  `K₀ (s - t)` and `K₁ (s - t)` are mutually singular.

The slopes may have any sign; for a positive semidefinite `K` the slope `D` is automatically
nonnegative, and `D = 0` is allowed.

The proof follows `tendsto_quadraticVariation`,
`tendstoInMeasure_halfQuadraticVariationOnUnitInterval` and
`gaussianFieldLaw_mutuallySingular_of_slope_ne` in `MSSS/Geostatistics/Equivalence.lean` of
B. Braams, `lean-MSSS`, <https://github.com/bjbraams/lean-MSSS>, which assume `D₀, D₁ > 0`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §4.2, pp. 113–114.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Asymptotics
open Set (Icc Ioc)

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ → Ω → ℝ}

/-- **Mean-square convergence of the quadratic variation** under a bounded second derivative: for
a second-order stationary Gaussian process whose stationary covariance is
`K(t) = C - D |t| + o(|t|)` near `0` and has a bounded second derivative on `(0, 1]`,
`E (U_n - D)² → 0`. -/
theorem tendsto_quadraticVariation_of_contDiffOn (hG : IsGaussianProcess Z P)
    (hZ : IsSecondOrderStationary Z P) {C D : ℝ}
    (hK : (fun t ↦ stationaryCov Z P t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 (stationaryCov Z P) (Ioc 0 1))
    (hK2b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (stationaryCov Z P) (Ioc 0 1) t| ≤ M) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (halfQuadraticVariation Z n ω - D) ^ 2 ∂P) atTop (𝓝 0) := by
  have := hG.isProbabilityMeasure
  obtain ⟨hE, hV⟩ := halfQuadraticVariation_rates hG hZ hK hK2 hK2b
  have hE0 := hE.trans_tendsto tendsto_inv_atTop_nhds_zero_nat
  have hV0 : Tendsto (fun n : ℕ ↦ Var[halfQuadraticVariation Z n; P]) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
        tendsto_natCast_atTop_atTop)
    have h := (hV.trans_tendsto h2).add (tendsto_const_div_atTop_nhds_zero_nat (2 * D ^ 2))
    rw [add_zero] at h
    exact h.congr fun n ↦ sub_add_cancel _ _
  have h := hV0.add (hE0.pow 2)
  rw [zero_pow two_ne_zero, add_zero] at h
  -- The mean square deviation from `D` is the variance plus the squared bias.
  refine h.congr fun n ↦ ?_
  have hU := memLp_two_halfQuadraticVariation hG n
  have hUD : MemLp (fun ω ↦ halfQuadraticVariation Z n ω - D) 2 P := hU.sub (memLp_const D)
  rw [← variance_sub_const hU.aestronglyMeasurable D, variance_eq_sub hUD,
    integral_sub (hU.integrable one_le_two) (integrable_const D), integral_const, probReal_univ,
    one_smul, sub_add_cancel]
  simp only [Pi.pow_apply]

/-- **The slope is the limit in measure of the quadratic variation on `[0, 1]`.** Let
`K(s - t)` be a positive semidefinite kernel on `ℝ` with `K(t) = C - D |t| + o(|t|)` near `0` and
a bounded second derivative on `(0, 1]`. Under the centred Gaussian law on `[0, 1] → ℝ` with
covariance `K (s - t)`, half the quadratic variation of the path, extended constantly outside
`[0, 1]`, converges in measure to `D`. -/
theorem tendstoInMeasure_halfQuadraticVariation_gaussianFieldLaw {K : ℝ → ℝ}
    (hK : (Matrix.of fun s t : ℝ ↦ K (s - t)).PosSemidef) {C D : ℝ}
    (hK0 : (fun t ↦ K t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 K (Ioc 0 1))
    (hK2b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 K (Ioc 0 1) t| ≤ M) :
    TendstoInMeasure (gaussianFieldLaw (D := Icc (0 : ℝ) 1) 0 fun s t ↦ K (s - t))
      (halfQuadraticVariation fun t y ↦ Set.IccExtend zero_le_one y t) atTop fun _ ↦ D := by
  obtain ⟨μ, hμ⟩ : ∃ μ, IsGaussianFieldLaw 0 (fun s t : ℝ ↦ K (s - t)) μ :=
    ⟨_, isGaussianFieldLaw_gaussianFieldLaw 0 hK⟩
  have := hμ.isProbabilityMeasure
  -- The coordinate process under `μ` is stationary Gaussian with stationary covariance `K`.
  have hstat : IsSecondOrderStationary (fun t (x : ℝ → ℝ) ↦ x t) μ :=
    isSecondOrderStationary_iff.2 ⟨hμ.isGaussianProcess.isSecondOrderField, fun s t ↦ by
      rw [hμ.integral_eval, hμ.integral_eval, Pi.zero_apply, Pi.zero_apply], fun s t h ↦ by
      rw [hμ.covariance_eval, hμ.covariance_eval, add_sub_add_right_eq_sub]⟩
  have hcov : stationaryCov (fun t (x : ℝ → ℝ) ↦ x t) μ = K :=
    funext fun t ↦ by rw [stationaryCov_def, hμ.covariance_eval, sub_zero]
  have hL2 := tendsto_quadraticVariation_of_contDiffOn (C := C) (D := D) hμ.isGaussianProcess
    hstat (by rwa [hcov]) (by rwa [hcov]) (by rwa [hcov])
  -- The law on `[0, 1]` is the image of `μ` under restriction of paths.
  set r : (ℝ → ℝ) → Icc (0 : ℝ) 1 → ℝ := fun x t ↦ x t
  have hr : Measurable r := by fun_prop
  have hlaw : μ.map r = gaussianFieldLaw (D := Icc (0 : ℝ) 1) 0 fun s t ↦ K (s - t) := by
    have h := (hμ.isGaussianProcess.restrict (Icc (0 : ℝ) 1)).isGaussianFieldLaw_map
      hr.aemeasurable
    simp only [hμ.integral_eval, hμ.covariance_eval, Pi.zero_apply] at h
    exact h.eq_gaussianFieldLaw
  -- On restricted paths the statistic is the quadratic variation of the coordinate process.
  have hcomp (n : ℕ) (x : ℝ → ℝ) : halfQuadraticVariation (fun t y ↦ Set.IccExtend zero_le_one y t)
      n (r x) = halfQuadraticVariation (fun t (x : ℝ → ℝ) ↦ x t) n x := by
    simp only [halfQuadraticVariation_def]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
    rw [Set.IccExtend_of_mem _ _ (unitInterval.div_mem (by positivity) (by positivity) hj'),
      Set.IccExtend_of_mem _ _ (unitInterval.div_mem (by positivity) (by positivity) (by linarith))]
  have hmeas (n : ℕ) : Measurable fun y ↦
      ‖halfQuadraticVariation (fun t y ↦ Set.IccExtend zero_le_one y t) n y - D‖ ^ 2 := by
    simp only [halfQuadraticVariation_def, Set.IccExtend_apply]
    fun_prop
  rw [← hlaw]
  refine tendstoInMeasure_of_tendsto_integral_norm_sq (.of_forall fun n ↦ ?_) ?_
  · rw [integrable_map_measure (hmeas n).aestronglyMeasurable hr.aemeasurable]
    simpa only [Function.comp_def, hcomp, Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
      ((memLp_two_halfQuadraticVariation hμ.isGaussianProcess n).sub (memLp_const D)).integrable_sq
  · refine hL2.congr fun n ↦ ?_
    rw [integral_map hr.aemeasurable (hmeas n).aestronglyMeasurable]
    simp only [hcomp, Real.norm_eq_abs, sq_abs]

/-- **Different slopes give orthogonal laws**, for covariances with a bounded second derivative:
let `K₀ (s - t)` and `K₁ (s - t)` be positive semidefinite kernels on `ℝ` with
`Kⱼ(t) = Cⱼ - Dⱼ |t| + o(|t|)` near `0` and a bounded second derivative on `(0, 1]`. If
`D₀ ≠ D₁`, the centred Gaussian laws on `[0, 1] → ℝ` with covariances `K₀ (s - t)` and
`K₁ (s - t)` are mutually singular. -/
theorem gaussianFieldLaw_mutuallySingular_of_slope_ne_of_contDiffOn {K₀ K₁ : ℝ → ℝ}
    (hK₀ : (Matrix.of fun s t : ℝ ↦ K₀ (s - t)).PosSemidef)
    (hK₁ : (Matrix.of fun s t : ℝ ↦ K₁ (s - t)).PosSemidef) {C₀ C₁ D₀ D₁ : ℝ} (hne : D₀ ≠ D₁)
    (h₀ : (fun t ↦ K₀ t - (C₀ - D₀ * |t|)) =o[𝓝 0] fun t ↦ t)
    (h₁ : (fun t ↦ K₁ t - (C₁ - D₁ * |t|)) =o[𝓝 0] fun t ↦ t)
    (h₀2 : ContDiffOn ℝ 2 K₀ (Ioc 0 1))
    (h₀b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 K₀ (Ioc 0 1) t| ≤ M)
    (h₁2 : ContDiffOn ℝ 2 K₁ (Ioc 0 1))
    (h₁b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 K₁ (Ioc 0 1) t| ≤ M) :
    gaussianFieldLaw (D := Icc (0 : ℝ) 1) 0 (fun s t ↦ K₀ ((s : ℝ) - t)) ⟂ₘ
      gaussianFieldLaw (D := Icc (0 : ℝ) 1) 0 (fun s t ↦ K₁ ((s : ℝ) - t)) :=
  (tendstoInMeasure_halfQuadraticVariation_gaussianFieldLaw hK₀ h₀ h₀2 h₀b).mutuallySingular
    (tendstoInMeasure_halfQuadraticVariation_gaussianFieldLaw hK₁ h₁ h₁2 h₁b)
    (.of_forall fun _ ↦ hne)

end TauCeti
