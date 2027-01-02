/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.Probability.Distributions.Uniform.Sphere.RayleighLimit
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Rayleigh test and its chi-squared limit

The Rayleigh test rejects uniformity on the sphere for a long resultant, as produced by
von Mises–Fisher alternatives. For independent uniform directions in dimension `d`, the
statistic `(d / n) ‖X₀ + ⋯ + X_{n-1}‖²` has mean `d` and variance `2 d (n - 1) / n` for
positive sample sizes. Its limiting chi-squared law gives asymptotic p-values and critical
values under the null.

* `TauCeti.Probability.integral_rayleigh_eq_finrank` and
  `TauCeti.Probability.variance_rayleigh_eq` give the finite-sample moments.
* `TauCeti.Probability.tendstoInDistribution_rayleigh` gives the i.i.d. limit,
  `ProbabilityTheory.iIndepFun.tendstoInDistribution_rayleigh` allows any realization
  of the limiting law, and `ProbabilityTheory.HasLaw.tendstoInDistribution_rayleigh_pi`
  gives the limit on finite product sample spaces.
* `ProbabilityTheory.iIndepFun.tendsto_measure_rayleigh_gt` and the analogous non-strict
  tail and cdf results work at every real threshold. In dimension two the upper tail
  at `c ≥ 0` tends to `exp (-c/2)`. In angle coordinates this is
  `ProbabilityTheory.iIndepFun.tendsto_measure_rayleigh_gt_haarAddCircle_trig`.

## References

* E. García-Portugués and T. Verdebout, *An overview of uniformity tests on the hypersphere*,
  arXiv:1804.00286v1, Sections 2.5 and 3.1.
* K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley, 2000, Sections 6.3 and 10.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Metric Set Real AddCircle
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

section Moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Exact mean of the Rayleigh statistic.** For `n ≠ 0` and pairwise independent uniform unit
vectors `X₀, …, X_{n-1}` in `E`, `(d / n) ‖X₀ + ⋯ + X_{n-1}‖²` has mean `d`. -/
theorem integral_rayleigh_eq_finrank {n : ℕ} (hn : n ≠ 0) {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : (Finset.range n : Set ℕ).Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hlaw : ∀ i ∈ Finset.range n, HasLaw (X i) (uniformSphereMeasure E) μ) :
    ∫ ω, ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2 ∂μ =
      (Module.finrank ℝ E : ℝ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Module.finrank_zero_of_subsingleton]
  have : IsProbabilityMeasure μ :=
    (hlaw 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.2 inferInstance
  rw [integral_const_mul, integral_norm_sum_sq_uniformSphereMeasure (Finset.range n) hindep hlaw,
    Finset.card_range]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn; field_simp [hn']

/-- **Exact variance of the Rayleigh statistic.** For every `n : ℕ` and mutually independent
uniform unit vectors `X₀, …, X_{n-1}` in `E`, `Var[(d / n) ‖X₀ + ⋯ + X_{n-1}‖²] = 2 d (n - 1) / n`.
-/
theorem variance_rayleigh_eq (n : ℕ) {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun ((Finset.range n).restrict X) μ)
    (hlaw : ∀ i ∈ Finset.range n, HasLaw (X i) (uniformSphereMeasure E) μ) :
    Var[fun ω ↦ ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2; μ] =
      2 * (Module.finrank ℝ E : ℝ) * ((n : ℝ) - 1) / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [variance_eq_integral aemeasurable_const]
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2
    (isProbabilityMeasure_uniformSphereMeasure_iff.1
      ((hlaw 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hn))).isProbabilityMeasure_iff.1 ‹_›)).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [variance_const_mul, variance_norm_sum_sq_uniformSphereMeasure (Finset.range n) hindep hlaw,
    Finset.card_range]; field_simp [hd_ne, hn']

end Moments

section CentralLimitTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The Rayleigh limit theorem (general `HasLaw` form).** For independent uniform unit vectors
`X₀, X₁, …` in `E`, `(d / n) ‖X₀ + ⋯ + X_{n-1}‖²` converges in distribution to any `W` with law
`chiSquaredMeasure d`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_rayleigh
    {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure (Module.finrank ℝ E)) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2)
      atTop W (fun _ ↦ μ) μ' := by
  have hsq := (hindep.tendstoInDistribution_sqrt_finrank_div_smul_sum_uniformSphereMeasure hlaw
    (HasLaw.id (μ := stdGaussian E))).continuous_comp (g := fun y : E ↦ ‖y‖ ^ 2)
    (continuous_norm.pow 2)
  have hgauss := hsq.congr (fun n ↦ Eventually.of_forall fun ω ↦ by
    rw [Function.comp_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))])
    (Eventually.of_forall fun _ ↦ rfl)
  exact hgauss.congr_map hgauss.forall_aemeasurable hW.aemeasurable
    (Eventually.of_forall fun _ ↦ rfl) ((stdGaussian_map_norm_sq E).trans hW.map_eq.symm)

/-- **The Rayleigh limit theorem.** For an i.i.d. sequence `X` of uniform directions on the sphere
of `E`, `(d / n) ‖X₀ + ⋯ + X_{n-1}‖²` converges in distribution to `‖Z‖²` for `Z ~ stdGaussian E`
(whose law is `chiSquaredMeasure d`). -/
theorem tendstoInDistribution_rayleigh (X : ℕ → Ω → sphere (0 : E) 1)
    (hX : IsIndependentIdenticallyDistributed μ X (uniformSphereMeasure E)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2)
      atTop (fun z : E ↦ ‖z‖ ^ 2) (fun _ ↦ μ) (stdGaussian E) :=
  iIndepFun.tendstoInDistribution_rayleigh hX.iIndepFun hX.hasLaw
    (HasLaw.id (μ := stdGaussian E)).norm_sq_stdGaussian

/-- **Sample-space Rayleigh limit theorem on finite products.** In positive dimension, the Rayleigh
statistic on `(Fin n → sphere (0 : E) 1, Measure.pi (fun _ ↦ uniformSphereMeasure E))` converges in
distribution to any random variable with law `chiSquaredMeasure d`. -/
theorem _root_.ProbabilityTheory.HasLaw.tendstoInDistribution_rayleigh_pi [Nontrivial E]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure (Module.finrank ℝ E)) μ') :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → sphere (0 : E) 1) ↦
        ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i : Fin n, (x i : E)‖ ^ 2)
      atTop W (fun n ↦ Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E) μ' := by
  let σ := uniformSphereMeasure E
  let Q : Measure (ℕ → sphere (0 : E) 1) := Measure.infinitePi fun _ : ℕ ↦ σ
  have hseq := iIndepFun.tendstoInDistribution_rayleigh
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ σ))
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩) hW
  have hT (n : ℕ) : AEMeasurable (fun x : Fin n → sphere (0 : E) 1 ↦
      ((Module.finrank ℝ E : ℝ) / n) * ‖∑ i : Fin n, (x i : E)‖ ^ 2)
      (Measure.pi fun _ : Fin n ↦ σ) :=
    (show Continuous _ by fun_prop).measurable.aemeasurable
  refine hseq.congr_map hT hW.aemeasurable (Eventually.of_forall fun n ↦ ?_) rfl
  let f : (ℕ → sphere (0 : E) 1) → (Fin n → sphere (0 : E) 1) := fun ω i ↦ ω i
  have hf : Measurable f := Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)
  have hproj : Q.map f = Measure.pi fun _ : Fin n ↦ σ := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [← hproj, AEMeasurable.map_map_of_aemeasurable (by rw [hproj]; exact hT n) hf.aemeasurable]
  exact Measure.map_congr (Eventually.of_forall fun ω ↦ by
    simp only [Function.comp_apply, f, Fin.sum_univ_eq_sum_range (fun k ↦ (ω k : E))])

end CentralLimitTheorem

section AsymptoticTails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Helper transferring a null-frontier portmanteau limit of the Rayleigh statistic to
`chiSquaredMeasure d`. -/
private theorem tendsto_measure_rayleigh_mem {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) {s : Set ℝ}
    (hs : (0 : ℝ) < Module.finrank ℝ E → chiSquaredMeasure (Module.finrank ℝ E) (frontier s) = 0) :
    Tendsto (fun n : ℕ ↦ μ {ω | ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2 ∈ s})
      atTop (𝓝 (chiSquaredMeasure (Module.finrank ℝ E) s)) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2
    (isProbabilityMeasure_uniformSphereMeasure_iff.1 ((hlaw 0).isProbabilityMeasure_iff.1 ‹_›))
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Module.finrank ℝ E)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have h := (hindep.tendstoInDistribution_rayleigh hlaw
    (HasLaw.id (μ := chiSquaredMeasure (Module.finrank ℝ E))))
    |>.tendsto_measure_preimage_of_null_frontier (s := s) (hs hd)
  rw [Set.preimage_id_eq] at h; exact h.congr fun _ ↦ rfl

/-- **Asymptotic upper-tail (strict rejection) probability of the Rayleigh test.** At every real
threshold `c`, `μ {(d / n) ‖X₀ + ⋯ + X_{n-1}‖² > c}` converges to `chiSquaredMeasure d (Ioi c)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_measure_rayleigh_gt
    {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ μ {ω | c < ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2})
      atTop (𝓝 (chiSquaredMeasure (Module.finrank ℝ E) (Ioi c))) :=
  tendsto_measure_rayleigh_mem hindep hlaw fun hd ↦ by
    rw [frontier_Ioi, chiSquaredMeasure_singleton hd]

/-- **Asymptotic non-strict upper-tail probability of the Rayleigh test.** At every real threshold
`c`, `μ {(d / n) ‖X₀ + ⋯ + X_{n-1}‖² ≥ c}` converges to `chiSquaredMeasure d (Ioi c)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_measure_rayleigh_ge
    {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ μ {ω | c ≤ ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2})
      atTop (𝓝 (chiSquaredMeasure (Module.finrank ℝ E) (Ioi c))) := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2
    (isProbabilityMeasure_uniformSphereMeasure_iff.1
      ((hlaw 0).isProbabilityMeasure_iff.1 hindep.isProbabilityMeasure))
  have hIci : chiSquaredMeasure (Module.finrank ℝ E) (Ici c) =
      chiSquaredMeasure (Module.finrank ℝ E) (Ioi c) :=
    (measure_congr (Ioi_ae_eq_Ici' (chiSquaredMeasure_singleton hd c))).symm
  rw [← hIci]; exact tendsto_measure_rayleigh_mem hindep hlaw fun hd ↦ by
    rw [frontier_Ici, chiSquaredMeasure_singleton hd]

/-- **Asymptotic lower-tail probability of the Rayleigh test.** At every real threshold `c`,
`μ {(d / n) ‖X₀ + ⋯ + X_{n-1}‖² ≤ c}` converges to `chiSquaredMeasure d (Iic c)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_measure_rayleigh_le
    {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ μ {ω | ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2 ≤ c})
      atTop (𝓝 (chiSquaredMeasure (Module.finrank ℝ E) (Iic c))) :=
  tendsto_measure_rayleigh_mem hindep hlaw fun hd ↦ by
    rw [frontier_Iic, chiSquaredMeasure_singleton hd]

/-- **Asymptotic cumulative distribution function of the Rayleigh statistic.** At every real `c`,
`μ.real {ω | (d / n) ‖X₀ + ⋯ + X_{n-1}‖² ≤ c}` converges to `cdf (chiSquaredMeasure d) c`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_measureReal_rayleigh_le
    {X : ℕ → Ω → sphere (0 : E) 1}
    (hindep : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | ((Module.finrank ℝ E : ℝ) / n) *
        ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2 ≤ c})
      atTop (𝓝 (cdf (chiSquaredMeasure (Module.finrank ℝ E)) c)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Module.finrank ℝ E)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  rw [cdf_eq_real, Measure.real_def]
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
    (hindep.tendsto_measure_rayleigh_le hlaw c)

end AsymptoticTails

section SpecialDimensions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Two-dimensional (circular) Rayleigh limit.** In dimension two, `(2 / n) ‖X₀ + ⋯ + X_{n-1}‖²`
converges in distribution to `expMeasure (1 / 2)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_rayleigh_of_finrank_eq_two
    [IsProbabilityMeasure μ]
    (hd : Module.finrank ℝ E = 2) {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (expMeasure (1 / 2)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (2 / (n : ℝ)) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2)
      atTop W (fun _ ↦ μ) μ' := by
  simpa only [hd, Nat.cast_ofNat] using hindep.tendstoInDistribution_rayleigh hlaw
    (by simpa only [hd, Nat.cast_ofNat, chiSquaredMeasure_two] using hW)

/-- **Asymptotic circular Rayleigh p-value.** In dimension two, for `c ≥ 0`,
`μ {(2 / n) ‖X₀ + ⋯ + X_{n-1}‖² > c}` converges to `exp (-c / 2)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_measure_rayleigh_gt_of_finrank_eq_two
    (hd : Module.finrank ℝ E = 2)
    {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ μ {ω | c < (2 / (n : ℝ)) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-c / 2)))) := by
  have h := hindep.tendsto_measure_rayleigh_gt hlaw c
  rw [hd, Nat.cast_ofNat, chiSquaredMeasure_two, measure_Ioi_expMeasure one_half_pos,
    ite_eq_left hc,
    show -(1 / 2 * c) = -c / 2 by ring] at h
  exact h

/-- **Asymptotic level-`α` circular Rayleigh test.** In dimension two, for `α ∈ (0, 1]`, the
threshold `c = 2 log (1 / α)` gives asymptotic rejection probability `α`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_measure_rayleigh_gt_critical_of_finrank_eq_two
    (hd : Module.finrank ℝ E = 2)
    {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun n : ℕ ↦ μ {ω | 2 * Real.log (1 / α) <
        (2 / (n : ℝ)) * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2})
      atTop (𝓝 (ENNReal.ofReal α)) := by
  have hc : 0 ≤ 2 * Real.log (1 / α) :=
    mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hα0).2 hα1))
  have hexp : Real.exp (-(2 * Real.log (1 / α)) / 2) = α := by
    rw [show -(2 * Real.log (1 / α)) / 2 = -Real.log (1 / α) by ring, Real.exp_neg,
      Real.exp_log (one_div_pos.2 hα0), one_div, inv_inv]
  simpa only [hexp] using iIndepFun.tendsto_measure_rayleigh_gt_of_finrank_eq_two hd hindep hlaw hc

local instance factTwoPiPosRayleigh : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The squared norm of the planar resultant equals the sum of squared cosine and sine sums. -/
private theorem norm_sum_circleSphereHomeomorph_sq (θ : ℕ → AddCircle (2 * π)) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, (circleSphereHomeomorph (θ i) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (∑ i ∈ Finset.range n, Real.Angle.cos (θ i)) ^ 2 +
        (∑ i ∈ Finset.range n, Real.Angle.sin (θ i)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_apply]
  simp only [circleSphereHomeomorph_apply_zero, circleSphereHomeomorph_apply_one]

/-- **Rayleigh limit on the additive circle.** For independent Haar-uniform angles `Θ₀, Θ₁, …`,
the circular Rayleigh statistic converges in distribution to `expMeasure (1 / 2)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_rayleigh_haarAddCircle
    [IsProbabilityMeasure μ]
    {Θ : ℕ → Ω → AddCircle (2 * π)} (hindep : iIndepFun Θ μ)
    (hlaw : ∀ i, HasLaw (Θ i) haarAddCircle μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (expMeasure (1 / 2)) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (2 / (n : ℝ)) *
        ‖∑ i ∈ Finset.range n, (circleSphereHomeomorph (Θ i ω) : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
      atTop W (fun _ ↦ μ) μ' :=
  iIndepFun.tendstoInDistribution_rayleigh_of_finrank_eq_two (finrank_euclideanSpace_fin (n := 2))
    (hindep.comp (fun _ ↦ circleSphereHomeomorph) fun _ ↦ circleSphereHomeomorph.measurable)
    (fun i ↦ (hlaw i).circleSphereHomeomorph_haarAddCircle) hW

/-- **Trigonometric form of the circular Rayleigh limit.** For independent Haar-uniform angles
`Θ₀, Θ₁, …`, `(2 / n) ((∑ cos Θᵢ)² + (∑ sin Θᵢ)²)` tends in distribution to `expMeasure (1 / 2)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_rayleigh_haarAddCircle_trig
    [IsProbabilityMeasure μ]
    {Θ : ℕ → Ω → AddCircle (2 * π)} (hindep : iIndepFun Θ μ)
    (hlaw : ∀ i, HasLaw (Θ i) haarAddCircle μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (expMeasure (1 / 2)) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (2 / (n : ℝ)) *
        ((∑ i ∈ Finset.range n, Real.Angle.cos (Θ i ω)) ^ 2 +
          (∑ i ∈ Finset.range n, Real.Angle.sin (Θ i ω)) ^ 2))
      atTop W (fun _ ↦ μ) μ' :=
  (iIndepFun.tendstoInDistribution_rayleigh_haarAddCircle hindep hlaw hW).congr
    (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [norm_sum_circleSphereHomeomorph_sq (fun i ↦ Θ i ω)])
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Asymptotic rejection probability on the additive circle.** For independent Haar-uniform
angles `Θ₀, Θ₁, …` and `c ≥ 0`, the circular Rayleigh upper tail tends to `exp (-c / 2)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_measure_rayleigh_gt_haarAddCircle_trig
    {Θ : ℕ → Ω → AddCircle (2 * π)} (hindep : iIndepFun Θ μ)
    (hlaw : ∀ i, HasLaw (Θ i) haarAddCircle μ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ μ {ω | c < (2 / (n : ℝ)) *
        ((∑ i ∈ Finset.range n, Real.Angle.cos (Θ i ω)) ^ 2 +
          (∑ i ∈ Finset.range n, Real.Angle.sin (Θ i ω)) ^ 2)})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-c / 2)))) := by
  refine (iIndepFun.tendsto_measure_rayleigh_gt_of_finrank_eq_two
    (finrank_euclideanSpace_fin (n := 2))
    (hindep.comp (fun _ ↦ circleSphereHomeomorph) fun _ ↦ circleSphereHomeomorph.measurable)
    (fun i ↦ (hlaw i).circleSphereHomeomorph_haarAddCircle) hc).congr fun n ↦ congrArg μ ?_
  ext ω
  simp only [Set.mem_ofPred_eq, Function.comp_apply,
    norm_sum_circleSphereHomeomorph_sq (fun i ↦ Θ i ω)]

/-- **One-dimensional (antipodal) Rayleigh limit.** In dimension one, `n⁻¹ ‖X₀ + ⋯ + X_{n-1}‖²`
converges in distribution to `chiSquaredMeasure 1`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_rayleigh_of_finrank_eq_one
    [IsProbabilityMeasure μ]
    (hd : Module.finrank ℝ E = 1) {X : ℕ → Ω → sphere (0 : E) 1} (hindep : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure E) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, (X i ω : E)‖ ^ 2)
      atTop W (fun _ ↦ μ) μ' := by
  simpa only [hd, Nat.cast_one, one_div] using
    hindep.tendstoInDistribution_rayleigh hlaw (by simpa only [hd, Nat.cast_one] using hW)

end SpecialDimensions

section Checks

/-- Boundary checks at `n = 0` (`0`) and `n = 1` (`d`), plus `n ≠ 0` sharpness on `ℝ`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : ℕ → sphere (0 : E) 1) :
    ((Module.finrank ℝ E : ℝ) / (0 : ℕ)) * ‖∑ i ∈ Finset.range 0, (X i : E)‖ ^ 2 = 0 ∧
    ((Module.finrank ℝ E : ℝ) / (1 : ℕ)) * ‖∑ i ∈ Finset.range 1, (X i : E)‖ ^ 2 =
      Module.finrank ℝ E ∧
    ∫ _ : sphere (0 : ℝ) 1, ((Module.finrank ℝ ℝ : ℝ) / (0 : ℕ)) *
        ‖∑ _ ∈ Finset.range 0, ((0 : ℝ))‖ ^ 2 ∂uniformSphereMeasure ℝ ≠
      (Module.finrank ℝ ℝ : ℝ) := by simp

/-- Level-`5%` circular check: `expMeasure (1 / 2) (Ioi (2 log 20)) = 1 / 20`. -/
example : expMeasure (1 / 2) (Ioi (2 * Real.log 20)) = ENNReal.ofReal (1 / 20) := by
  rw [measure_Ioi_expMeasure one_half_pos,
    ite_eq_left (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))),
    show -(1 / 2 * (2 * Real.log 20)) = -Real.log 20 by ring, Real.exp_neg,
    Real.exp_log (by norm_num), one_div]

/-- For `integral_norm_sum_sq_uniformSphereMeasure` a probability law matters. On `Ω = Empty`
with `μ = 0` and `E = PUnit`, `HasLaw` and pairwise independence hold, yet the integral is `0 ≠ 1`.
-/
example :
    ∃ (X : ℕ → Empty → sphere (0 : PUnit) 1),
      (({0} : Finset ℕ) : Set ℕ).Pairwise (fun i j ↦ X i ⟂ᵢ[(0 : Measure Empty)] X j) ∧
      (∀ i ∈ ({0} : Finset ℕ), HasLaw (X i) (uniformSphereMeasure PUnit) (0 : Measure Empty)) ∧
      ∫ ω, ‖∑ i ∈ ({0} : Finset ℕ), (X i ω : PUnit)‖ ^ 2 ∂(0 : Measure Empty) ≠
        (({0} : Finset ℕ).card : ℝ) :=
  ⟨fun _ e ↦ Empty.elim e, by simp,
    fun _ _ ↦ ⟨aemeasurable_zero_measure, by simp [Measure.map_zero]⟩, by simp⟩

/-- If the one-dimensional statistic equals `n` for every `n ≥ 1`, it does not converge in
distribution to `‖Z‖²` for `Z ~ stdGaussian ℝ`. -/
private theorem not_tendstoInDistribution_of_rayleigh_eq_nat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → sphere (0 : ℝ) 1}
    (hX : ∀ n ≥ 1, ∀ ω,
      ((Module.finrank ℝ ℝ : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : ℝ)‖ ^ 2 = n) :
    ¬ TendstoInDistribution (fun (n : ℕ) ω ↦
        ((Module.finrank ℝ ℝ : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : ℝ)‖ ^ 2)
      atTop (fun z : ℝ ↦ ‖z‖ ^ 2) (fun _ ↦ μ) (stdGaussian ℝ) := by
  intro hlim
  obtain ⟨R, hR⟩ := hlim.exists_measure_nnnorm_ge_le (ε := 1 / 2) (by norm_num)
  obtain ⟨n, hnR, hn⟩ := (hR.and (eventually_ge_atTop (max 1 (Nat.ceil (R : ℝ))))).exists
  have hset : {ω : Ω | R ≤ ‖((Module.finrank ℝ ℝ : ℝ) / n) *
      ‖∑ i ∈ Finset.range n, (X i ω : ℝ)‖ ^ 2‖₊} = univ := eq_univ_of_forall fun ω ↦ by
    simp only [Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnNorm,
      hX n (le_of_max_le_left hn) ω, Real.norm_natCast]
    exact (Nat.le_ceil (R : ℝ)).trans (Nat.cast_le.2 (le_of_max_le_right hn))
  rw [hset, measure_univ] at hnR; norm_num at hnR

/-- Sharpness of independence: identical copies `X i x = x` of one uniform point in `ℝ` share law
`uniformSphereMeasure ℝ`, yet `E[‖X₀ + X₁‖²] = 4 ≠ 2` and the statistic equals `n`, so it does
not converge in distribution to `‖Z‖²` for `Z ~ stdGaussian ℝ`. -/
example :
    let X : ℕ → sphere (0 : ℝ) 1 → sphere (0 : ℝ) 1 := fun _ x ↦ x
    (∀ i, HasLaw (X i) (uniformSphereMeasure ℝ) (uniformSphereMeasure ℝ)) ∧
    ∫ x, ‖∑ i ∈ Finset.range 2, (X i x : ℝ)‖ ^ 2 ∂uniformSphereMeasure ℝ = 4 ∧
    ¬ TendstoInDistribution (fun (n : ℕ) (x : sphere (0 : ℝ) 1) ↦
        ((Module.finrank ℝ ℝ : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i x : ℝ)‖ ^ 2)
      atTop (fun z : ℝ ↦ ‖z‖ ^ 2) (fun _ ↦ uniformSphereMeasure ℝ) (stdGaussian ℝ) := by
  refine ⟨fun _ ↦ HasLaw.id, ?_, not_tendstoInDistribution_of_rayleigh_eq_nat fun n hn x ↦ ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, norm_mul,
      Real.norm_ofNat, norm_eq_of_mem_sphere, mul_one]; norm_num
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [Module.finrank_self, Nat.cast_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, norm_mul, Real.norm_natCast, norm_eq_of_mem_sphere, mul_one]; field_simp [hn_ne]

/-- Sharpness of uniformity: constant unit vectors `X i _ = 1` in `ℝ` are independent, yet
the statistic equals `n`, so it does not converge in distribution to `‖Z‖²` for
`Z ~ stdGaussian ℝ`. -/
example :
    let e : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    let X : ℕ → PUnit → sphere (0 : ℝ) 1 := fun _ _ ↦ e
    iIndepFun X (Measure.dirac PUnit.unit) ∧
    ¬ TendstoInDistribution (fun (n : ℕ) (ω : PUnit) ↦
        ((Module.finrank ℝ ℝ : ℝ) / n) * ‖∑ i ∈ Finset.range n, (X i ω : ℝ)‖ ^ 2)
      atTop (fun z : ℝ ↦ ‖z‖ ^ 2) (fun _ ↦ Measure.dirac PUnit.unit) (stdGaussian ℝ) := by
  intro e X
  refine ⟨?_, not_tendstoInDistribution_of_rayleigh_eq_nat fun n hn _ ↦ ?_⟩
  · exact iIndepFun_of_ae_eq_const_outside_subsingleton (s := ∅) Set.subsingleton_empty
      fun _ _ ↦ ⟨e, Filter.EventuallyEq.rfl⟩
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [X, e, Module.finrank_self, Nat.cast_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Real.norm_natCast]; field_simp [hn_ne]

/-- Integration against the symmetric two-point antipodal law on a sphere. -/
private theorem integral_antipodal_two_point {E G : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G]
    (e : sphere (0 : E) 1) (f : sphere (0 : E) 1 → G) :
    ∫ x, f x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac e + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e)) =
      (2 : ℝ)⁻¹ • f e + (2 : ℝ)⁻¹ • f (-e) := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp

/-- Integration against the product of two symmetric two-point antipodal laws on a sphere. -/
private theorem integral_prod_antipodal_two_point {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (e : sphere (0 : E) 1) (f : sphere (0 : E) 1 × sphere (0 : E) 1 → ℝ) :
    let ν := (1 / 2 : ℝ≥0∞) • Measure.dirac e + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e)
    ∫ p, f p ∂(ν.prod ν) = (f (e, e) + f (e, -e) + f (-e, e) + f (-e, -e)) / 4 := by
  intro ν
  have hi (p : sphere (0 : E) 1 × sphere (0 : E) 1) :
      Integrable f ((1 / 2 : ℝ≥0∞) • (1 / 2 : ℝ≥0∞) • Measure.dirac p) :=
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).smul_measure (by simp)
  simp only [ν, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_add]
  rw [integral_add_measure ((hi _).add_measure (hi _)) ((hi _).add_measure (hi _)),
    integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  norm_num
  ring

/-- Sharpness of isotropy in `variance_rayleigh_eq`: two independent symmetric antipodal draws
on `{±e₀} ⊂ S¹ ⊂ ℝ²` are centered, yet their Rayleigh statistic has variance `4 ≠ 2`. -/
example :
    let R2 := EuclideanSpace ℝ (Fin 2)
    let e₀ : sphere (0 : R2) 1 := ⟨EuclideanSpace.single 0 1, by simp [R2]⟩
    let ν : Measure (sphere (0 : R2) 1) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
    (∫ x, (x : R2) ∂ν = 0) ∧
    Var[fun p : sphere (0 : R2) 1 × sphere (0 : R2) 1 ↦
        ((Module.finrank ℝ R2 : ℝ) / (2 : ℕ)) * ‖(p.fst : R2) + (p.snd : R2)‖ ^ 2; ν.prod ν] =
      4 := by
  intro R2 e₀ ν
  have hadd : ‖(e₀ : R2) + (e₀ : R2)‖ = 2 := by
    rw [← two_smul ℝ (e₀ : R2), norm_smul, Real.norm_ofNat, norm_eq_of_mem_sphere, mul_one]
  have hneg : ‖-(e₀ : R2) + -(e₀ : R2)‖ = 2 := by rw [← neg_add, norm_neg, hadd]
  refine ⟨by rw [integral_antipodal_two_point e₀ _]; simp [smul_neg], ?_⟩
  let g : sphere (0 : R2) 1 × sphere (0 : R2) 1 → ℝ :=
    fun p ↦ ((Module.finrank ℝ R2 : ℝ) / (2 : ℕ)) * ‖(p.fst : R2) + (p.snd : R2)‖ ^ 2
  have hmean : ∫ p, g p ∂(ν.prod ν) = 2 := by
    rw [integral_prod_antipodal_two_point e₀ g]; simp [g, R2, hadd, hneg]; norm_num
  rw [variance_eq_integral (by fun_prop : Continuous g).measurable.aemeasurable, hmean,
    integral_prod_antipodal_two_point e₀ (fun p ↦ (g p - 2) ^ 2)]
  simp [g, R2, hadd, hneg]; norm_num

end Checks

end TauCeti.Probability
