/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Asymptotic.EmpiricalCdf
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Cdf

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
  obtain ⟨hp0, hp1⟩ := hξ ▸ hderiv.cdf_mem_Ioo hf
  -- The normalized linear term is bounded in probability, by the central limit theorem.
  have hbdd : IsBoundedInProbabilityAlong (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √n * (p - empiricalCdf x ξ) / f) atTop := by
    have h := (tendstoInDistribution_sqrt_mul_empiricalCdf_sub_cdf (P := P) (κ := Unit)
      (fun _ ↦ -f⁻¹) (fun _ ↦ ξ) HasLaw.id).isBoundedInProbabilityAlong
    refine h.mono (.of_forall fun n ↦ .of_forall fun x ↦ ?_)
    refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ ())
    rw [PiLp.toLp_apply, hξ]
    congr 1
    ring
  have hcross {r s : ℝ} (hrs : r < s) (A : ∀ n, Set (Fin n → ℝ)) (u : ℝ)
      (hA : ∀ n, ∀ x ∈ A n, f * (s - r) ≤
        |√n * (empiricalCdf x (ξ + u / √n) - empiricalCdf x ξ) - f * u|) :
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P) (A n)) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInProbability_iff_dist.1 (hderiv.tendstoInProbability_sqrt_mul_empiricalCdf_sub u)
        _ (mul_pos hf (sub_pos.2 hrs))) (fun _ ↦ bot_le) fun n ↦
        measure_mono fun x hx ↦ by
          simpa only [mem_ofPred_eq, Real.dist_eq] using hA n x hx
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
    · rw [PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply, hξ]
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
  obtain ⟨hp0, hp1⟩ := hξ ▸ hderiv.cdf_mem_Ioo hf
  have hjoint := tendstoInDistribution_sampleQuantile_joint (κ := Unit) (P := P) (fun _ ↦ hξ)
    (fun _ ↦ hderiv) (fun _ ↦ hf) HasLaw.id
  have hcov : (Matrix.of fun _ _ : Unit ↦ (min p p - p * p) / (f * f)).PosSemidef := by
    have hdiag : (Matrix.of fun _ _ : Unit ↦ (min p p - p * p) / (f * f)) =
        Matrix.diagonal fun _ ↦ (p - p * p) / (f * f) := by ext; simp
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    exact fun _ ↦ div_nonneg (by nlinarith) (mul_self_nonneg f)
  refine (hjoint.continuous_comp (g := fun v ↦ v ()) (by fun_prop)).congr_map
    (fun n ↦ by fun_prop) hZ.aemeasurable
    (.of_forall fun n ↦ by
      refine Measure.map_congr (.of_forall fun x ↦ ?_)
      rw [Function.comp_apply, PiLp.toLp_apply]) ?_
  rw [Function.comp_id, (measurePreserving_eval_multivariateGaussian hcov).map_eq, hZ.map_eq,
    Matrix.of_apply, min_self, PiLp.zero_apply, pow_two, mul_one_sub]

end TauCeti
