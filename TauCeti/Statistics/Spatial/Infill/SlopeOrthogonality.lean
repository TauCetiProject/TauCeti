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
import TauCeti.MeasureTheory.Measure.MutuallySingular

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
* `Matrix.PosSemidef.gaussianFieldLaw_mutuallySingular_of_deriv_ne` treats covariances `f |t|`
  with `f` of class C² on `ℝ`, for any index set that contains an interval of positive length:
  the laws are mutually singular if the derivatives of the two functions `f` at `0` differ.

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

/-- If `f` is of class C² on `ℝ`, then `t ↦ f |t|` has the expansion at `0`, with slope `-f' 0`, and
the regularity on `(0, 1]` which the results on quadratic variations ask of a covariance. -/
private theorem isLittleO_contDiffOn_bounded_comp_abs {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (fun t ↦ f |t| - (f 0 - -deriv f 0 * |t|)) =o[𝓝 0] (fun t ↦ t) ∧
      ContDiffOn ℝ 2 (fun t ↦ f |t|) (Ioc 0 1) ∧
      ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, |iteratedDerivWithin 2 (fun t ↦ f |t|) (Ioc 0 1) t| ≤ M := by
  have heq : Set.EqOn (fun t ↦ f |t|) f (Ioc 0 1) := fun t ht ↦ congrArg f (abs_of_pos ht.1)
  refine ⟨?_, hf.contDiffOn.congr heq, ?_⟩
  · have h := (hf.differentiable two_ne_zero 0).hasDerivAt.isLittleO
    have habs : Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs (G := ℝ)).tendsto 0
    refine ((h.comp_tendsto habs).congr (fun t ↦ ?_) fun t ↦ ?_).of_abs_right
    · simp only [Function.comp_apply, sub_zero, smul_eq_mul]
      ring
    · simp
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv' 2).continuousOn
    refine ⟨M, fun t ht ↦ ?_⟩
    rw [iteratedDerivWithin_congr heq ht,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 1) hf.contDiffAt ht]
    exact hM t (Set.Ioc_subset_Icc_self ht)

/-- **Different one-sided derivatives at lag zero give orthogonal laws.** Let `f₀` and `f₁` be of
class C² on `ℝ`, with `f₀ |s - t|` and `f₁ |s - t|` positive semidefinite kernels on `ℝ`. If
`f₀' 0 ≠ f₁' 0`, the Gaussian laws with constant means `m₀`, `m₁` and these covariances are mutually
singular on every index set `S` that contains an interval of positive length. -/
theorem _root_.Matrix.PosSemidef.gaussianFieldLaw_mutuallySingular_of_deriv_ne {f₀ f₁ : ℝ → ℝ}
    (hK₀ : (Matrix.of fun s t : ℝ ↦ f₀ |s - t|).PosSemidef)
    (hK₁ : (Matrix.of fun s t : ℝ ↦ f₁ |s - t|).PosSemidef) (m₀ m₁ : ℝ)
    (hf₀ : ContDiff ℝ 2 f₀) (hf₁ : ContDiff ℝ 2 f₁) (hne : deriv f₀ 0 ≠ deriv f₁ 0)
    {S : Set ℝ} {a b : ℝ} (hab : a < b) (hS : Icc a b ⊆ S) :
    gaussianFieldLaw (D := S) (fun _ ↦ m₀) (fun s t ↦ f₀ |(s : ℝ) - t|) ⟂ₘ
      gaussianFieldLaw (D := S) (fun _ ↦ m₁) (fun s t ↦ f₁ |(s : ℝ) - t|) := by
  -- Read the paths on `[a, b]`, rescaled to `[0, 1]`: this multiplies both derivatives by `b - a`.
  have hL : 0 < b - a := sub_pos.2 hab
  let e (t : Icc (0 : ℝ) 1) : S := ⟨a + (b - a) * t, hS
    ⟨by nlinarith [unitInterval.nonneg t], by nlinarith [unitInterval.le_one t]⟩⟩
  have he (s t : Icc (0 : ℝ) 1) : |(e s : ℝ) - e t| = (b - a) * |(s : ℝ) - t| := by
    simp only [e, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hL]
  have hr : Measurable fun (x : S → ℝ) t ↦ x (e t) := by fun_prop
  have hmap (f : ℝ → ℝ) (hK : (Matrix.of fun s t : ℝ ↦ f |s - t|).PosSemidef) (m : ℝ) :
      (gaussianFieldLaw (D := S) (fun _ ↦ m) (fun s t ↦ f |(s : ℝ) - t|)).map (fun x t ↦ x (e t)) =
        gaussianFieldLaw (D := Icc (0 : ℝ) 1) (fun _ ↦ m)
          fun s t ↦ f ((b - a) * |(s : ℝ) - t|) := by
    have h : IsGaussianFieldLaw (fun _ : S ↦ m) (fun s t ↦ f |(s : ℝ) - t|) _ :=
      isGaussianFieldLaw_gaussianFieldLaw _ (hK.submatrix ((↑) : S → ℝ))
    have h' := (h.isGaussianProcess.comp_right e).isGaussianFieldLaw_map hr.aemeasurable
    simp only [Function.comp_apply, h.integral_eval, h.covariance_eval, he] at h'
    exact h'.eq_gaussianFieldLaw
  have hpos (f : ℝ → ℝ) (hK : (Matrix.of fun s t : ℝ ↦ f |s - t|).PosSemidef) :
      (Matrix.of fun s t : ℝ ↦ f ((b - a) * |s - t|)).PosSemidef := by
    convert hK.submatrix fun t ↦ (b - a) * t using 1
    ext s t
    simp [← mul_sub, abs_mul, abs_of_pos hL]
  have hder (f : ℝ → ℝ) : deriv (fun t ↦ f ((b - a) * t)) 0 = (b - a) * deriv f 0 := by
    simp [deriv_comp_mul_left]
  have hmul : ContDiff ℝ 2 fun t ↦ (b - a) * t := by fun_prop
  have hg₀ := isLittleO_contDiffOn_bounded_comp_abs (hf₀.comp hmul)
  have hg₁ := isLittleO_contDiffOn_bounded_comp_abs (hf₁.comp hmul)
  refine .of_map hr.aemeasurable hr.aemeasurable ?_
  rw [hmap f₀ hK₀, hmap f₁ hK₁]
  refine (hpos f₀ hK₀).gaussianFieldLaw_mutuallySingular_of_slope_ne_of_contDiffOn (hpos f₁ hK₁)
    m₀ m₁ ?_ hg₀.1 hg₁.1 hg₀.2.1 hg₀.2.2 hg₁.2.1 hg₁.2.2
  simpa [hder, Function.comp_def, hL.ne'] using hne

end TauCeti
