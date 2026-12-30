/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.GaussianField.Law
public import TauCeti.Statistics.Spatial.Infill.QuadraticVariation
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.PositiveDefinite.RealValued
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Different slopes give orthogonal Gaussian laws on `[0, 1]`

Let `K` be a stationary covariance on `ℝ` with `K(t) = C - D |t| + o(|t|)` near `0`.
Assume `K` is C² with bounded second derivative on `(0, 1]`. For a stationary Gaussian
process with covariance `K`, half the quadratic variation
`U_n = ½ ∑_{j < n} (Z ((j + 1) / n) - Z (j / n))²` converges to `D` in mean square by
`ProbabilityTheory.IsGaussianProcess.tendsto_quadraticVariation_of_contDiffOn`.
The statistic only reads the path on `[0, 1]`, and constant shifts cancel in each increment.

## Main results

* `Matrix.PosSemidef.tendstoInMeasure_halfQuadraticVariation_gaussianFieldLaw` gives
  convergence of `U_n` in measure to `D` under the Gaussian law on `[0, 1] → ℝ` with
  constant mean and covariance `K (s - t)`.
* `Matrix.PosSemidef.gaussianFieldLaw_mutuallySingular_of_slope_ne_of_contDiffOn` shows
  that two such laws with different slopes are mutually singular, even for different means.

No explicit positivity hypothesis is needed. The slopes are automatically nonnegative,
and zero is allowed.

The proof follows `tendstoInMeasure_halfQuadraticVariationOnUnitInterval` and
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

/-- **The slope is the limit in measure of the quadratic variation on `[0, 1]`.** Let
`K(s - t)` be a positive semidefinite kernel on `ℝ` with `K(t) = C - D |t| + o(|t|)` near `0` and
a continuous, bounded second derivative on `(0, 1]`. Under the Gaussian law on `[0, 1] → ℝ`
with constant mean `m` and covariance `K (s - t)`, half the quadratic variation of the path,
extended constantly outside `[0, 1]`, converges in measure to `D`. -/
theorem _root_.Matrix.PosSemidef.tendstoInMeasure_halfQuadraticVariation_gaussianFieldLaw
    {K : ℝ → ℝ}
    (hK : (Matrix.of fun s t : ℝ ↦ K (s - t)).PosSemidef) (m : ℝ) {C D : ℝ}
    (hK0 : (fun t ↦ K t - (C - D * |t|)) =o[𝓝 0] fun t ↦ t)
    (hK2 : ContDiffOn ℝ 2 K (Ioc 0 1))
    (hK2b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 K (Ioc 0 1) t| ≤ M) :
    TendstoInMeasure (gaussianFieldLaw (D := Icc (0 : ℝ) 1) (fun _ ↦ m) fun s t ↦ K (s - t))
      (halfQuadraticVariation fun t y ↦ Set.IccExtend zero_le_one y t) atTop fun _ ↦ D := by
  obtain ⟨μ, hP, hG, hmean, hstat, hcov⟩ :=
    exists_isGaussianProcess_stationaryCov K (isPositiveDefiniteSub_ofReal_iff_posSemidef.2 hK)
  have hL2 := hG.tendsto_quadraticVariation_of_contDiffOn (C := C) (D := D)
    hstat (by rwa [hcov]) (by rwa [hcov]) (by rwa [hcov])
  -- Restrict the centred process to the interval and shift its mean.
  let r₀ : (ℝ → ℝ) → Icc (0 : ℝ) 1 → ℝ := fun x t ↦ x t
  have hr₀ : Measurable r₀ := by fun_prop
  let r : (ℝ → ℝ) → Icc (0 : ℝ) 1 → ℝ := fun x t ↦ x t + m
  have hr : Measurable r := by fun_prop
  have hlaw : μ.map r = gaussianFieldLaw (D := Icc (0 : ℝ) 1) (fun _ ↦ m) fun s t ↦
      K (s - t) := by
    have h := (hG.restrict (Icc (0 : ℝ) 1)).isGaussianFieldLaw_map hr₀.aemeasurable
    simp only [hmean, hstat.covariance_eq, hcov] at h
    have he := (h.map_add_right (fun _ ↦ m)).eq_gaussianFieldLaw
    rw [Measure.map_map (measurable_add_const _) hr₀] at he
    simpa only [Function.comp_def, r₀, r, Pi.add_def, zero_add] using he
  -- On restricted paths the statistic is the quadratic variation of the coordinate process.
  have hcomp (n : ℕ) (x : ℝ → ℝ) : halfQuadraticVariation (fun t y ↦ Set.IccExtend zero_le_one y t)
      n (r x) = halfQuadraticVariation (fun t (x : ℝ → ℝ) ↦ x t) n x := by
    simp only [halfQuadraticVariation_def]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
    rw [Set.IccExtend_of_mem _ _ (unitInterval.div_mem (by positivity) (by positivity) hj'),
      Set.IccExtend_of_mem _ _ (unitInterval.div_mem (by positivity) (by positivity) (by linarith))]
    simp only [r, add_sub_add_right_eq_sub]
  have hmeas (n : ℕ) : Measurable fun y ↦
      ‖halfQuadraticVariation (fun t y ↦ Set.IccExtend zero_le_one y t) n y - D‖ ^ 2 := by
    simp only [halfQuadraticVariation_def, Set.IccExtend_apply]
    fun_prop
  rw [← hlaw]
  refine tendstoInMeasure_of_tendsto_integral_norm_sq (.of_forall fun n ↦ ?_) ?_
  · rw [integrable_map_measure (hmeas n).aestronglyMeasurable hr.aemeasurable]
    simpa only [Function.comp_def, hcomp, Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
      ((memLp_two_halfQuadraticVariation hG n).sub (memLp_const D)).integrable_sq
  · refine hL2.congr fun n ↦ ?_
    rw [integral_map hr.aemeasurable (hmeas n).aestronglyMeasurable]
    simp only [hcomp, Real.norm_eq_abs, sq_abs]

/-- **Different slopes give orthogonal laws.** Let `K₀ (s - t)` and `K₁ (s - t)` be positive
semidefinite kernels on `ℝ` with `Kⱼ(t) = Cⱼ - Dⱼ |t| + o(|t|)` near `0`. Assume each `Kⱼ`
is C² with bounded second derivative on `(0, 1]`. If `D₀ ≠ D₁`, the Gaussian laws on
`[0, 1] → ℝ` with constant means `m₀`, `m₁` and these covariances are mutually singular. -/
theorem _root_.Matrix.PosSemidef.gaussianFieldLaw_mutuallySingular_of_slope_ne_of_contDiffOn
    {K₀ K₁ : ℝ → ℝ}
    (hK₀ : (Matrix.of fun s t : ℝ ↦ K₀ (s - t)).PosSemidef)
    (hK₁ : (Matrix.of fun s t : ℝ ↦ K₁ (s - t)).PosSemidef)
    (m₀ m₁ : ℝ) {C₀ C₁ D₀ D₁ : ℝ} (hne : D₀ ≠ D₁)
    (h₀ : (fun t ↦ K₀ t - (C₀ - D₀ * |t|)) =o[𝓝 0] fun t ↦ t)
    (h₁ : (fun t ↦ K₁ t - (C₁ - D₁ * |t|)) =o[𝓝 0] fun t ↦ t)
    (h₀2 : ContDiffOn ℝ 2 K₀ (Ioc 0 1))
    (h₀b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 K₀ (Ioc 0 1) t| ≤ M)
    (h₁2 : ContDiffOn ℝ 2 K₁ (Ioc 0 1))
    (h₁b : ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 K₁ (Ioc 0 1) t| ≤ M) :
    gaussianFieldLaw (D := Icc (0 : ℝ) 1) (fun _ ↦ m₀) (fun s t ↦ K₀ ((s : ℝ) - t)) ⟂ₘ
      gaussianFieldLaw (D := Icc (0 : ℝ) 1) (fun _ ↦ m₁) (fun s t ↦ K₁ ((s : ℝ) - t)) :=
  (hK₀.tendstoInMeasure_halfQuadraticVariation_gaussianFieldLaw m₀ h₀ h₀2 h₀b).mutuallySingular
    (hK₁.tendstoInMeasure_halfQuadraticVariation_gaussianFieldLaw m₁ h₁ h₁2 h₁b)
    (.of_forall fun _ ↦ hne)

end TauCeti
