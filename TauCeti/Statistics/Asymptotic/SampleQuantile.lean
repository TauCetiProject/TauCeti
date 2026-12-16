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
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Probability.Moments.Variance

/-!
# The Bahadur representation and asymptotic normality of sample quantiles

Let `P` be a probability measure on `ℝ` with distribution function `F`, and let `ξ` be a point with
`F(ξ) = p` at which `F` has a derivative `f > 0`; this forces `0 < p < 1`. For a sample `x` of `n`
independent observations from `P`, with empirical distribution function `Fₙ`, the sample
`p`-quantile satisfies

`√n (Fₙ⁻¹(p) - ξ - (p - Fₙ(ξ)) / f) → 0` in probability,

the *Bahadur representation*. It reduces the sample quantile to a normalized sum of independent
terms. Hence `√n (Fₙ⁻¹(p) - ξ)` converges in distribution to `N(0, p (1 - p) / f²)`, and finitely
many sample quantiles, at levels `pᵢ` with `F(ξᵢ) = pᵢ` and `F'(ξᵢ) = fᵢ > 0`, are jointly
asymptotically normal with covariances `(min pᵢ pⱼ - pᵢ pⱼ) / (fᵢ fⱼ)`.

A statistic of a sample of size `n` is a function on `Fin n → ℝ` under the product law
`Measure.pi fun _ ↦ P`, so the probability spaces vary with `n`. The derivative of `F` is only
assumed at the point `ξ`; `P` need not have a density.

The proof is Ghosh's. The local increments `√n (Fₙ(ξ + t / √n) - Fₙ(ξ))` converge to `f t` in
probability, by Chebyshev's inequality, because their means converge to `f t` and their variances
vanish. By the Galois inequality `Fₙ⁻¹(p) ≤ t ↔ p ≤ Fₙ(t)`, if `√n (Fₙ⁻¹(p) - ξ)` and
`√n (p - Fₙ(ξ)) / f` lie on opposite sides of an interval `[s, t]`, then one of these increments
is at a fixed distance from its limit; the crossing criterion
`TauCeti.IsBoundedInProbabilityAlong.tendstoInProbability_sub_of_crossing` concludes.

## Main results

* `TauCeti.tendstoInProbability_sqrt_mul_empiricalCdf_sub`: the local increments of the empirical
  distribution function at scale `1 / √n`.
* `TauCeti.tendstoInDistribution_sqrt_mul_empiricalCdf_sub_cdf`: the joint central limit theorem
  for weighted empirical distribution functions at finitely many points.
* `TauCeti.tendstoInProbability_bahadur_remainder`: the Bahadur representation.
* `TauCeti.tendstoInDistribution_sampleQuantile_joint`: joint asymptotic normality of finitely
  many sample quantiles.
* `TauCeti.tendstoInDistribution_sampleQuantile`: asymptotic normality of one sample quantile.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Corollary 21.5,
  p. 307.
* J. K. Ghosh, "A new proof of the Bahadur representation of quantiles and an application",
  *Annals of Mathematical Statistics* 42 (1971), 1957–1961.

The proofs of the Bahadur representation and of the normal limit are adapted from B. Braams,
`lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), `CKSD/Asymptotics/Quantiles.lean`,
where they are stated for an i.i.d. sequence on one probability space.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace TauCeti

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **Local increments of the empirical distribution function.** If the distribution function of
`P` has derivative `f` at `ξ`, then for every real `t` the increments
`√n (Fₙ(ξ + t / √n) - Fₙ(ξ))` of the empirical distribution function of `n` independent
observations from `P` converge to `f t` in probability. -/
theorem tendstoInProbability_sqrt_mul_empiricalCdf_sub {ξ f : ℝ}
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
  -- The variances are `d (1 - d)`, for `d` the increment of the distribution function.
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

/-- The normalized centred sum of `n` reals is `√n` times their centred mean. -/
private theorem sqrt_mul_mean_sub (n : ℕ) (c F : ℝ) (a : Fin n → ℝ) :
    √n * (c * ((n : ℝ)⁻¹ * ∑ j, a j - F)) = (√n)⁻¹ * ∑ j, (c * a j - c * F) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← Real.sqrt_div_self]
  field_simp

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
  have hcoord (i : κ) : Measurable fun x ↦ c i * (Iic (t i)).indicator (1 : ℝ → ℝ) x :=
    (measurable_one.indicator measurableSet_Iic).const_mul _
  have hsm : Measurable s :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval hcoord)
  have hnull (i : κ) : NullMeasurableSet (Iic (t i)) P := measurableSet_Iic.nullMeasurableSet
  have hs : MemLp s 2 P := .of_eval_piLp fun i ↦
    ((memLp_const (1 : ℝ)).indicator (hnull i)).const_mul _
  have hcov : covMatrix (P.map s) = .of fun i j ↦
      c i * c j * (cdf P (min (t i) (t j)) - cdf P (t i) * cdf P (t j)) := by
    ext i j
    rw [covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hsm.aemeasurable]
    simp only [s, Matrix.of_apply]
    rw [covariance_const_mul_left, covariance_const_mul_right]
    have h := covariance_indicator_one (hnull i) (hnull j)
    rw [Iic_inter_Iic, ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real] at h
    rw [h, mul_assoc]
  have hmean (i : κ) : (∫ a, s a ∂P) i = c i * cdf P (t i) := by
    rw [eval_integral_piLp fun i ↦ (hs.eval_piLp i).integrable one_le_two]
    simp only [s]
    rw [integral_const_mul, integral_indicator_one measurableSet_Iic, cdf_eq_real]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_pi s hs (hcov ▸ hZ)
  convert hclt using 3 with n x
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, hmean,
    empiricalCdf_eq_finiteMean, finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
  exact sqrt_mul_mean_sub n (c i) _ _

omit [IsProbabilityMeasure P] in
/-- Where a distribution function has a positive derivative, its value is strictly between `0` and
`1`: at a point with value `0` or `1` it has a local extremum. -/
private theorem cdf_mem_Ioo_of_hasDerivAt {ξ f : ℝ} (hderiv : HasDerivAt (cdf P) f ξ) (hf : 0 < f) :
    cdf P ξ ∈ Ioo 0 1 := by
  refine ⟨(cdf_nonneg P ξ).lt_of_ne fun h ↦ hf.ne' ?_, (cdf_le_one P ξ).lt_of_ne fun h ↦ hf.ne' ?_⟩
  · have hmin : IsLocalMin (cdf P) ξ := .of_forall fun x ↦ h.symm.trans_le (cdf_nonneg P x)
    exact hmin.hasDerivAt_eq_zero hderiv
  · have hmax : IsLocalMax (cdf P) ξ := .of_forall fun x ↦ (cdf_le_one P x).trans_eq h.symm
    exact hmax.hasDerivAt_eq_zero hderiv

/-- For a level `p ≤ 1`, if `√n (Fₙ⁻¹(p) - ξ) ≤ s`, then the empirical distribution function reaches
`p` at `ξ + s / √n`. For `n = 0` the conclusion is `0 ≤ 0`. -/
private theorem sqrt_mul_sub_le_of_le {n : ℕ} (x : Fin n → ℝ) {p ξ s : ℝ} (hp1 : p ≤ 1)
    (h : √n * (sampleQuantile x p - ξ) ≤ s) :
    √n * (p - empiricalCdf x ξ) ≤ √n * (empiricalCdf x (ξ + s / √n) - empiricalCdf x ξ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  gcongr
  rcases le_or_gt p 0 with hp0 | hp0
  · exact hp0.trans (empiricalCdf_nonneg x _)
  refine (sampleQuantile_le_iff x hp0 hp1).1 ?_
  rw [← sub_le_iff_le_add', le_div_iff₀' hsqrt]
  exact h

/-- For a level `p > 0`, if `s < √n (Fₙ⁻¹(p) - ξ)`, then the empirical distribution function is at
most `p` at `ξ + s / √n`. For `n = 0` the conclusion is `0 ≤ 0`. -/
private theorem le_sqrt_mul_sub_of_lt {n : ℕ} (x : Fin n → ℝ) {p ξ s : ℝ} (hp0 : 0 < p)
    (h : s < √n * (sampleQuantile x p - ξ)) :
    √n * (empiricalCdf x (ξ + s / √n) - empiricalCdf x ξ) ≤ √n * (p - empiricalCdf x ξ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  gcongr
  rcases le_or_gt p 1 with hp1 | hp1
  · refine ((lt_sampleQuantile_iff x hp0 hp1).1 ?_).le
    rw [← lt_sub_iff_add_lt', div_lt_iff₀' hsqrt]
    exact h
  · exact (empiricalCdf_le_one x _).trans hp1.le

/-- **The Bahadur representation of a sample quantile.** Let `ξ` be a point with `F(ξ) = p` at which
the distribution function `F` of `P` has derivative `f > 0`; then `0 < p < 1`. The sample
`p`-quantile `Fₙ⁻¹(p)` of `n` independent observations from `P` satisfies
`√n (Fₙ⁻¹(p) - ξ - (p - Fₙ(ξ)) / f) → 0` in probability. -/
theorem tendstoInProbability_bahadur_remainder {p ξ f : ℝ} (hξ : cdf P ξ = p)
    (hderiv : HasDerivAt (cdf P) f ξ) (hf : 0 < f) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) (x : Fin n → ℝ) ↦
        √n * (sampleQuantile x p - ξ - (p - empiricalCdf x ξ) / f)) atTop 0 := by
  obtain ⟨hp0, hp1⟩ := hξ ▸ cdf_mem_Ioo_of_hasDerivAt hderiv hf
  -- The normalized linear term is bounded in probability, by the central limit theorem.
  have hbdd : IsBoundedInProbabilityAlong (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √n * (p - empiricalCdf x ξ) / f) atTop := by
    have h := (tendstoInDistribution_sqrt_mul_empiricalCdf_sub_cdf (P := P) (κ := Unit)
      (fun _ ↦ -f⁻¹) (fun _ ↦ ξ) HasLaw.id).isBoundedInProbabilityAlong
    refine h.mono (.of_forall fun n ↦ .of_forall fun x ↦ ?_)
    refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ ())
    rw [hξ]
    congr 1
    ring
  have hcross {r s : ℝ} (hrs : r < s) (A : ∀ n, Set (Fin n → ℝ)) (u : ℝ)
      (hA : ∀ n, ∀ x ∈ A n, f * (s - r) ≤
        |√n * (empiricalCdf x (ξ + u / √n) - empiricalCdf x ξ) - f * u|) :
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P) (A n)) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInProbability_iff_dist.1 (tendstoInProbability_sqrt_mul_empiricalCdf_sub hderiv u)
        _ (mul_pos hf (sub_pos.2 hrs))) (fun _ ↦ bot_le) fun n ↦ measure_mono (hA n)
  have hmain := hbdd.tendstoInProbability_sub_of_crossing (Ω := fun n ↦ Fin n → ℝ)
    (X := fun n x ↦ √n * (sampleQuantile x p - ξ)) (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · convert hmain using 3 with n x
    ring
  · refine hcross hst _ s fun n x hx ↦ ?_
    have h1 := sqrt_mul_sub_le_of_le x hp1.le hx.1
    have h2 := (le_div_iff₀ hf).1 hx.2
    refine le_trans ?_ (le_abs_self _)
    linarith
  · obtain ⟨u, hsu, hut⟩ := exists_between hst
    refine hcross hsu _ u fun n x hx ↦ ?_
    have h1 := le_sqrt_mul_sub_of_lt x hp0 (hut.trans_le hx.2)
    have h2 := (div_le_iff₀ hf).1 hx.1
    refine le_trans ?_ (neg_le_abs _)
    linarith

/-- **Joint asymptotic normality of finitely many sample quantiles.** Let `ξᵢ` be points with
`F(ξᵢ) = pᵢ` at which the distribution function `F` of `P` has derivative `fᵢ > 0`. Then the
vector with entries `√n (Fₙ⁻¹(pᵢ) - ξᵢ)`, formed from the sample quantiles of `n` independent
observations from `P`, converges in distribution to the centred Gaussian vector with
covariances `(min pᵢ pⱼ - pᵢ pⱼ) / (fᵢ fⱼ)`. -/
theorem tendstoInDistribution_sampleQuantile_joint {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p ξ f : κ → ℝ} (hξ : ∀ i, cdf P (ξ i) = p i)
    (hderiv : ∀ i, HasDerivAt (cdf P) (f i) (ξ i)) (hf : ∀ i, 0 < f i)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → EuclideanSpace ℝ κ}
    (hZ : HasLaw Z (multivariateGaussian 0 (.of fun i j ↦
      (min (p i) (p j) - p i * p j) / (f i * f j))) μ') :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) ↦
        WithLp.toLp 2 fun i ↦ √n * (sampleQuantile x (p i) - ξ i)) atTop Z
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P) μ' := by
  have hcov : (.of fun i j ↦ (min (p i) (p j) - p i * p j) / (f i * f j) : Matrix κ κ ℝ) =
      .of fun i j ↦ -(f i)⁻¹ * -(f j)⁻¹ *
        (cdf P (min (ξ i) (ξ j)) - cdf P (ξ i) * cdf P (ξ j)) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, (monotone_cdf P).map_min, hξ, hξ]
    field
  refine (tendstoInDistribution_sqrt_mul_empiricalCdf_sub_cdf (fun i ↦ -(f i)⁻¹) ξ
    (hcov ▸ hZ)).of_tendstoInProbability_dist (fun n ↦ ?_) ?_
  · exact ((PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun i ↦ by fun_prop)).aemeasurable
  have h : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) (x : Fin n → ℝ) ↦
        (WithLp.toLp 2 fun i ↦ √n * (sampleQuantile x (p i) - ξ i) : EuclideanSpace ℝ κ) -
          WithLp.toLp 2 fun i ↦ √n * (-(f i)⁻¹ * (empiricalCdf x (ξ i) - cdf P (ξ i))))
      atTop 0 := by
    refine (tendstoInProbability_piLp_iff 2).2 fun i ↦ ?_
    convert tendstoInProbability_bahadur_remainder (hξ i) (hderiv i) (hf i) using 3 with n x
    · simp only [PiLp.sub_apply, hξ]
      ring
    · simp
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  simpa only [dist_eq_norm, sub_zero, norm_norm] using tendstoInProbability_iff_dist.1 h ε hε

/-- **Asymptotic normality of a sample quantile.** Let `ξ` be a point with `F(ξ) = p` at which the
distribution function `F` of `P` has derivative `f > 0`; then `0 < p < 1`. The sample `p`-quantile
`Fₙ⁻¹(p)` of `n` independent observations from `P` satisfies
`√n (Fₙ⁻¹(p) - ξ) → N(0, p (1 - p) / f²)` in distribution. -/
theorem tendstoInDistribution_sampleQuantile {p ξ f : ℝ} (hξ : cdf P ξ = p)
    (hderiv : HasDerivAt (cdf P) f ξ) (hf : 0 < f)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (p * (1 - p) / f ^ 2).toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) ↦ √n * (sampleQuantile x p - ξ)) atTop Z
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P) μ' := by
  obtain ⟨hp0, hp1⟩ := hξ ▸ cdf_mem_Ioo_of_hasDerivAt hderiv hf
  have hjoint := tendstoInDistribution_sampleQuantile_joint (κ := Unit) (P := P) (fun _ ↦ hξ)
    (fun _ ↦ hderiv) (fun _ ↦ hf) HasLaw.id
  have hcov : (Matrix.of fun _ _ : Unit ↦ (min p p - p * p) / (f * f)).PosSemidef := by
    have hdiag : (Matrix.of fun _ _ : Unit ↦ (min p p - p * p) / (f * f)) =
        Matrix.diagonal fun _ ↦ (p - p * p) / (f * f) := by ext; simp
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    exact fun _ ↦ div_nonneg (by nlinarith) (mul_self_nonneg f)
  refine (hjoint.continuous_comp (g := fun v ↦ v ()) (by fun_prop)).congr_map
    (fun n ↦ by fun_prop) hZ.aemeasurable (.of_forall fun n ↦ rfl) ?_
  rw [Function.comp_id, (measurePreserving_eval_multivariateGaussian hcov).map_eq, hZ.map_eq,
    Matrix.of_apply, min_self, PiLp.zero_apply, pow_two, mul_one_sub]

end TauCeti
