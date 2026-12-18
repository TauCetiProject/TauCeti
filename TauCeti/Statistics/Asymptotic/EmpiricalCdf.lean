/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.Statistics.Samples.EmpiricalCdf
import TauCeti.Analysis.Convex.FiniteMean.Sqrt
import TauCeti.Probability.Cdf
import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Probability.Moments.Variance

/-!
# Limits of empirical distribution functions

* `HasDerivAt.tendstoInProbability_sqrt_mul_empiricalCdf_sub`: the local increments of the empirical
  distribution function at scale `1 / √n`.
* `TauCeti.tendstoInDistribution_sqrt_mul_empiricalCdf_sub_cdf`: the joint central limit theorem
  for weighted empirical distribution functions at finitely many points.

The local increment proof is adapted from B. Braams,
`lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), `CKSD/Asymptotics/Quantiles.lean`,
where the observations form an i.i.d. sequence on one probability space.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

open TauCeti

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **Local increments of the empirical distribution function.** If the distribution function of
`P` has derivative `f` at `ξ`, then for every real `t` the increments
`√n (Fₙ(ξ + t / √n) - Fₙ(ξ))` of the empirical distribution function of `n` independent
observations from `P` converge to `f t` in probability. -/
theorem HasDerivAt.tendstoInProbability_sqrt_mul_empiricalCdf_sub {ξ f : ℝ}
    (hderiv : HasDerivAt (cdf P) f ξ) (t : ℝ) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) (x : Fin n → ℝ) ↦
        √n * (empiricalCdf x (ξ + t / √n) - empiricalCdf x ξ)) atTop (f * t) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hmem (n : ℕ) (s : ℝ) : MemLp (fun x : Fin n → ℝ ↦ empiricalCdf x s) 2
      (Measure.pi fun _ ↦ P) :=
    .of_bound (by fun_prop) 1 (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (empiricalCdf_nonneg x s)]
      exact empiricalCdf_le_one x s)
  -- The means are the increments of the distribution function.
  have hmean : Tendsto (fun n : ℕ ↦ ∫ x, √n * (empiricalCdf x (ξ + t / √n) - empiricalCdf x ξ)
      ∂(Measure.pi fun _ : Fin n ↦ P)) atTop (𝓝 (f * t)) := by
    have h := (hderiv.hasFDerivAt.lim_real t).comp hsqrt
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm t f] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : NeZero n := ⟨hn⟩
    rw [integral_const_mul, integral_sub ((hmem n _).integrable one_le_two)
      ((hmem n _).integrable one_le_two), Measure.integral_empiricalCdf_pi,
      Measure.integral_empiricalCdf_pi, Function.comp_apply, inv_mul_eq_div]
  -- The variances are `d (1 - d)`, where `d` is the absolute CDF increment.
  have hvar : Tendsto (fun n : ℕ ↦ Var[fun x : Fin n → ℝ ↦
      √n * (empiricalCdf x (ξ + t / √n) - empiricalCdf x ξ); Measure.pi fun _ ↦ P]) atTop
      (𝓝 0) := by
    have hpt : Tendsto (fun n : ℕ ↦ ξ + t / √n) atTop (𝓝 ξ) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt)
    have hd : Tendsto (fun n : ℕ ↦ |cdf P (ξ + t / √n) - cdf P ξ|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, Function.comp_def] using
        ((hderiv.continuousAt.tendsto.comp hpt).sub_const (cdf P ξ)).abs
    have h := hd.mul (hd.const_sub 1)
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [variance_const_mul, Measure.variance_empiricalCdf_sub_pi, Fintype.card_fin,
      Real.sq_sqrt n.cast_nonneg, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
  exact .of_tendsto_center hmean fun ε hε ↦
    Probability.tendsto_measure_abs_sub_integral_ge_of_tendsto_variance
      (fun n ↦ ((hmem n _).sub (hmem n _)).const_mul _) hvar hε

namespace TauCeti

/-- **Joint central limit theorem for empirical distribution functions.** For points `tᵢ` and
weights `cᵢ`, finite in number, the vector with entries `√n cᵢ (Fₙ(tᵢ) - F(tᵢ))` formed from the
empirical distribution function of `n` independent observations from `P` converges in distribution
to the centred Gaussian vector with covariances `cᵢ cⱼ (F(min tᵢ tⱼ) - F(tᵢ) F(tⱼ))`. -/
theorem tendstoInDistribution_sqrt_mul_empiricalCdf_sub_cdf {κ : Type*} [Fintype κ]
    [DecidableEq κ] (c t : κ → ℝ) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Z : Ω' → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (multivariateGaussian 0 (.of fun i j ↦
      c i * c j * (cdf P (min (t i) (t j)) - cdf P (t i) * cdf P (t j)))) μ') :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) ↦
        WithLp.toLp 2 fun i ↦ √n * (c i * (empiricalCdf x (t i) - cdf P (t i)))) atTop Z
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P) μ' := by
  -- The statistic of one observation, whose normalized sums these are.
  let s : ℝ → EuclideanSpace ℝ κ := fun x ↦
    WithLp.toLp 2 fun i ↦ c i * (Iic (t i)).indicator 1 x
  have hs_apply (x : ℝ) (i : κ) : s x i = c i * (Iic (t i)).indicator 1 x :=
    PiLp.toLp_apply 2 (fun _ : κ ↦ ℝ) _ i
  have hcoord (i : κ) : Measurable fun x ↦ c i * (Iic (t i)).indicator (1 : ℝ → ℝ) x :=
    (measurable_one.indicator measurableSet_Iic).const_mul _
  have hsm : Measurable s :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval hcoord)
  have hmem (i : κ) : MemLp ((Iic (t i)).indicator (1 : ℝ → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Iic.nullMeasurableSet
  have hs : MemLp s 2 P := .of_eval_piLp fun i ↦ by
    simp only [hs_apply]
    exact (hmem i).const_mul _
  have hcov : covMatrix (P.map s) = .of fun i j ↦
      c i * c j * (cdf P (min (t i) (t j)) - cdf P (t i) * cdf P (t j)) := by
    ext i j
    rw [covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hsm.aemeasurable]
    simp only [hs_apply, Matrix.of_apply]
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_eq_sub (hmem i) (hmem j),
      ← Set.inter_indicator_one, Iic_inter_Iic]
    simp only [Measure.integral_indicator_Iic_one_eq_cdf, mul_assoc]
  have hmean (i : κ) : (∫ a, s a ∂P) i = c i * cdf P (t i) := by
    rw [eval_integral_piLp fun i ↦ (hs.eval_piLp i).integrable one_le_two]
    simp only [hs_apply]
    rw [integral_const_mul, Measure.integral_indicator_Iic_one_eq_cdf]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_pi s hs (hcov ▸ hZ)
  convert hclt using 3 with n x
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, hmean,
    empiricalCdf_eq_finiteMean, smul_eq_mul, hs_apply]
  have h := sqrt_mul_finiteMean_sub (cdf P (t i)) (fun j ↦ (Iic (t i)).indicator 1 (x j))
  rw [Fintype.card_fin] at h
  rw [mul_left_comm (√n) (c i), h, mul_left_comm (c i) (√n)⁻¹, Finset.mul_sum]
  simp only [mul_sub]

end TauCeti
