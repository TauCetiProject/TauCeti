/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Risk and empirical risk of a loss indexed by hypotheses

A loss `ℓ : Θ → Z → ℝ` assigns to each hypothesis `θ` and data point `z` a real number. Its
*risk* at `θ` is the mean loss `∫ ℓ θ z dP(z)` under a data law `P`, and its *empirical risk*
on a sample `S : Fin n → Z` is the sample mean `(∑ i, ℓ θ (S i)) / n`. PAC-Bayesian bounds
compare the two, averaged over a distribution on hypotheses, so this file also records that
they lie in `[0, 1]` for a loss with values there, that the empirical risk is an unbiased
estimator of the risk under the product law `Measure.pi fun _ ↦ P`, that it is the risk under
the empirical measure `TauCeti.Probability.empiricalFiniteMeasure` of the sample, and that both are
measurable in the hypothesis (jointly with the sample, for the empirical risk) when the loss is
jointly measurable, and that both are integrable against a finite measure on hypotheses when the
loss is bounded, so that their averages over a posterior are meaningful and the average of their
difference is the difference of their averages. Averaged over a distribution on hypotheses fixed
before the sample, the empirical risk is still an unbiased estimator of the risk. For a loss with
values in `[0, 1]`, a risk of `0` or `1` is attained by the empirical risk on almost every sample.

The definitions live in the namespace `TauCeti.PACBayes`. They are the plain mean and sample mean
of a loss; the risk of a randomized decision rule, which integrates against the law of an action
kernel, is `TauCeti.risk`.

## References

* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in
  Machine Learning 17 (2024), arXiv:2110.11216, §1.1.1.
-/

public section

open MeasureTheory Finset Function

namespace TauCeti.PACBayes

variable {Θ Z : Type*}

/-- The risk of the hypothesis `θ` for the loss `ℓ`: its mean loss `∫ ℓ θ z dP(z)` under the data
law `P`. -/
noncomputable def risk [MeasurableSpace Z] (P : Measure Z) (ℓ : Θ → Z → ℝ) (θ : Θ) : ℝ :=
  ∫ z, ℓ θ z ∂P

/-- The empirical risk of the hypothesis `θ` for the loss `ℓ` on the sample `S` of size `n`: the
sample mean `(∑ i, ℓ θ (S i)) / n`. For `n = 0` it is the junk value `0`. -/
noncomputable def empiricalRisk {n : ℕ} (ℓ : Θ → Z → ℝ) (S : Fin n → Z) (θ : Θ) : ℝ :=
  (∑ i, ℓ θ (S i)) / n

/-- The integral defining the risk. -/
theorem risk_def [MeasurableSpace Z] (P : Measure Z) (ℓ : Θ → Z → ℝ) (θ : Θ) :
    risk P ℓ θ = ∫ z, ℓ θ z ∂P := (rfl)

/-- The sample mean defining the empirical risk. -/
theorem empiricalRisk_def {n : ℕ} (ℓ : Θ → Z → ℝ) (S : Fin n → Z) (θ : Θ) :
    empiricalRisk ℓ S θ = (∑ i, ℓ θ (S i)) / n := (rfl)

/-- On the empty sample the empirical risk is the junk value `0`. -/
@[simp]
theorem empiricalRisk_fin_zero (ℓ : Θ → Z → ℝ) (S : Fin 0 → Z) (θ : Θ) :
    empiricalRisk ℓ S θ = 0 := by
  simp [empiricalRisk_def]

variable {ℓ : Θ → Z → ℝ} {θ : Θ}

/-- A loss that is nonnegative at `θ` has nonnegative empirical risk at `θ` on every sample. -/
theorem empiricalRisk_nonneg {n : ℕ} (h : ∀ z, 0 ≤ ℓ θ z) (S : Fin n → Z) :
    0 ≤ empiricalRisk ℓ S θ :=
  div_nonneg (sum_nonneg fun i _ ↦ h (S i)) n.cast_nonneg

/-- A loss that is at most `1` at `θ` has empirical risk at most `1` at `θ` on every sample. -/
theorem empiricalRisk_le_one {n : ℕ} (h : ∀ z, ℓ θ z ≤ 1) (S : Fin n → Z) :
    empiricalRisk ℓ S θ ≤ 1 := by
  refine div_le_one_of_le₀ ?_ n.cast_nonneg
  simpa using sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h (S i)

/-- On a nonempty sample, a loss bounded in norm by `C` at `θ` has empirical risk at `θ` bounded in
norm by `C`. -/
theorem norm_empiricalRisk_le {n : ℕ} (hn : n ≠ 0) {C : ℝ} (h : ∀ z, ‖ℓ θ z‖ ≤ C)
    (S : Fin n → Z) : ‖empiricalRisk ℓ S θ‖ ≤ C := by
  rw [empiricalRisk_def, norm_div, Real.norm_natCast, div_le_iff₀ (by positivity)]
  calc ‖∑ i, ℓ θ (S i)‖ ≤ ∑ i, ‖ℓ θ (S i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, C := sum_le_sum fun i _ ↦ h (S i)
    _ = C * n := by simp [mul_comm]

/-- A loss with values in `[0, 1]` is bounded in norm by `1`. -/
theorem norm_le_one_of_mem_Icc (hb : ∀ θ z, ℓ θ z ∈ Set.Icc 0 1) (θ : Θ) (z : Z) :
    ‖ℓ θ z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hb θ z).1], (hb θ z).2⟩

/-- On a fixed sample `S`, the empirical risk is integrable in the hypothesis as soon as the loss
at each point of the sample is. -/
theorem integrable_empiricalRisk [MeasurableSpace Θ] {ρ : Measure Θ} {n : ℕ} {S : Fin n → Z}
    (hℓ : ∀ i, Integrable (fun θ ↦ ℓ θ (S i)) ρ) :
    Integrable (empiricalRisk ℓ S) ρ := by
  exact ((integrable_finsetSum _ fun i _ ↦ hℓ i).div_const (n : ℝ)).congr
    (ae_of_all _ fun θ ↦ (empiricalRisk_def ℓ S θ).symm)

variable [MeasurableSpace Z] {P : Measure Z}

/-- A loss that is almost surely nonnegative at `θ` has nonnegative risk at `θ`. -/
theorem risk_nonneg (h : ∀ᵐ z ∂P, 0 ≤ ℓ θ z) : 0 ≤ risk P ℓ θ := by
  rw [risk_def]
  exact integral_nonneg_of_ae h

/-- Under a probability law (or the zero measure), a loss that is almost surely at most `1` at `θ`
has risk at most `1` at `θ`. -/
theorem risk_le_one [IsZeroOrProbabilityMeasure P] (h : ∀ᵐ z ∂P, ℓ θ z ≤ 1) :
    risk P ℓ θ ≤ 1 := by
  rw [risk_def]
  by_cases hint : Integrable (ℓ θ) P
  · exact (integral_mono_ae hint (integrable_const (1 : ℝ)) h).trans (by simp)
  · simp [integral_undef hint]

/-- Under a probability law (or the zero measure), a loss with values almost surely in `[0, 1]` at
`θ` has risk in `[0, 1]` at `θ`. -/
theorem risk_mem_Icc [IsZeroOrProbabilityMeasure P] (h : ∀ᵐ z ∂P, ℓ θ z ∈ Set.Icc 0 1) :
    risk P ℓ θ ∈ Set.Icc 0 1 :=
  ⟨risk_nonneg (h.mono fun _ hz ↦ hz.1), risk_le_one (h.mono fun _ hz ↦ hz.2)⟩

/-- Under a probability law, a loss bounded in norm by `C` almost surely at `θ` has risk at `θ`
bounded in norm by `C`. -/
theorem norm_risk_le [IsProbabilityMeasure P] {C : ℝ} (h : ∀ᵐ z ∂P, ‖ℓ θ z‖ ≤ C) :
    ‖risk P ℓ θ‖ ≤ C := by
  simpa [risk_def] using norm_integral_le_of_norm_le_const h

/-- Under a probability law (or the zero measure), for a loss with values in `[0, 1]` at `θ`, the
difference of the risk and the empirical risk at `θ` lies in `[-1, 1]`. -/
theorem risk_sub_empiricalRisk_mem_Icc [IsZeroOrProbabilityMeasure P]
    (h : ∀ z, ℓ θ z ∈ Set.Icc 0 1) {n : ℕ} (S : Fin n → Z) :
    risk P ℓ θ - empiricalRisk ℓ S θ ∈ Set.Icc (-1) 1 := by
  have hR := risk_mem_Icc (P := P) (ae_of_all _ h)
  have h0 := empiricalRisk_nonneg (fun z ↦ (h z).1) S
  have h1 := empiricalRisk_le_one (fun z ↦ (h z).2) S
  exact ⟨by linarith [hR.1], by linarith [hR.2]⟩

/-- The empirical risk is the risk under the empirical measure of the sample, for a measurable
loss. -/
theorem risk_empiricalFiniteMeasure {n : ℕ} (hℓ : Measurable (ℓ θ)) (S : Fin n → Z) :
    risk (Probability.empiricalFiniteMeasure S : Measure Z) ℓ θ = empiricalRisk ℓ S θ := by
  rw [risk_def, Probability.integral_empiricalFiniteMeasure hℓ.stronglyMeasurable,
    empiricalRisk_def]
  simp [div_eq_inv_mul]

/-- **Unbiasedness of the empirical risk.** For a nonempty sample drawn from the product of a
probability law `P`, the mean of the empirical risk at `θ` is the risk at `θ`. -/
theorem integral_empiricalRisk [IsProbabilityMeasure P] {n : ℕ} (hn : n ≠ 0)
    (hℓ : Integrable (ℓ θ) P) :
    ∫ S, empiricalRisk ℓ S θ ∂(Measure.pi fun _ : Fin n ↦ P) = risk P ℓ θ := by
  simp_rw [empiricalRisk_def]
  rw [integral_div, integral_finsetSum _ fun i _ ↦ integrable_comp_eval (i := i) hℓ]
  simp_rw [integral_comp_eval (μ := fun _ : Fin n ↦ P) hℓ.aestronglyMeasurable]
  simp [risk_def, hn]

/-- A loss with values almost surely in `[0, 1]` at `θ` whose risk at `θ` is `0` or `1` is almost
surely constant, so on almost every nonempty sample its empirical risk at `θ` equals its risk. -/
theorem ae_empiricalRisk_eq_risk_of_risk_eq_zero_or_one [IsZeroOrProbabilityMeasure P] {n : ℕ}
    (hn : n ≠ 0) (hℓ : AEStronglyMeasurable (ℓ θ) P) (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Set.Icc 0 1)
    (hR : risk P ℓ θ = 0 ∨ risk P ℓ θ = 1) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), empiricalRisk ℓ S θ = risk P ℓ θ := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · have h0 : Measure.pi (fun _ : Fin n ↦ (0 : Measure Z)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      simp [hn]
    simp [h0]
  have hint : Integrable (ℓ θ) P := .of_mem_Icc 0 1 hℓ.aemeasurable hb
  have hconst : ∀ᵐ z ∂P, ℓ θ z = risk P ℓ θ := by
    rw [risk_def] at hR ⊢
    rcases hR with h | h
    · rw [h]
      exact (integral_eq_zero_iff_of_nonneg_ae (hb.mono fun _ hz ↦ hz.1) hint).1 h
    · rw [h]
      exact (integral_eq_iff_of_ae_le hint (integrable_const 1) (hb.mono fun _ hz ↦ hz.2)).1
        (by simpa using h)
  filter_upwards [ae_all_iff.2 fun i ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ P) i).ae hconst] with S hS
  simp only [eval] at hS
  rw [empiricalRisk_def, sum_congr rfl fun i _ ↦ hS i]
  simp [hn]

/-- The risk of a jointly measurable loss is measurable in the hypothesis. -/
theorem measurable_risk [MeasurableSpace Θ] [SFinite P] (hℓ : Measurable (uncurry ℓ)) :
    Measurable (risk P ℓ) := by
  simpa only [← risk_def] using hℓ.stronglyMeasurable.integral_prod_right.measurable

/-- The empirical risk of a jointly measurable loss is jointly measurable in the hypothesis and
the sample. -/
theorem measurable_empiricalRisk [MeasurableSpace Θ] {n : ℕ} (hℓ : Measurable (uncurry ℓ)) :
    Measurable (uncurry fun θ (S : Fin n → Z) ↦ empiricalRisk ℓ S θ) := by
  simp_rw [uncurry_def, empiricalRisk_def]
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ ↦ ?_) _
  exact hℓ.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Under a finite measure on hypotheses, the risk of a jointly measurable loss that is almost
surely bounded in norm by `C` at every hypothesis is integrable in the hypothesis. -/
theorem integrable_risk [MeasurableSpace Θ] [IsFiniteMeasure P] {ρ : Measure Θ}
    [IsFiniteMeasure ρ] (hℓ : Measurable (uncurry ℓ)) {C : ℝ}
    (hb : ∀ θ, ∀ᵐ z ∂P, ‖ℓ θ z‖ ≤ C) :
    Integrable (risk P ℓ) ρ :=
  .of_bound (measurable_risk hℓ).aestronglyMeasurable (C * P.real Set.univ)
    (ae_of_all _ fun θ ↦ norm_integral_le_of_norm_le_const (hb θ))

/-- Under a finite measure on hypotheses, the empirical risk on a fixed sample of a jointly
measurable loss bounded in norm by `C` is integrable in the hypothesis. -/
theorem integrable_empiricalRisk_of_norm_le [MeasurableSpace Θ] {ρ : Measure Θ}
    [IsFiniteMeasure ρ] (hℓ : Measurable (uncurry ℓ)) {C : ℝ} (hb : ∀ θ z, ‖ℓ θ z‖ ≤ C) {n : ℕ}
    (S : Fin n → Z) :
    Integrable (empiricalRisk ℓ S) ρ :=
  integrable_empiricalRisk fun i ↦ .of_bound hℓ.of_uncurry_right.aestronglyMeasurable C
    (ae_of_all _ fun θ ↦ hb θ (S i))

/-- Under a finite measure on hypotheses, for a jointly measurable loss bounded in norm by `C`, the
average of the difference of the risk and the empirical risk on a sample `S` is the difference of
their averages. -/
theorem integral_risk_sub_empiricalRisk [MeasurableSpace Θ] [IsFiniteMeasure P] {ρ : Measure Θ}
    [IsFiniteMeasure ρ] (hℓ : Measurable (uncurry ℓ)) {C : ℝ} (hb : ∀ θ z, ‖ℓ θ z‖ ≤ C) {n : ℕ}
    (S : Fin n → Z) :
    ∫ θ, risk P ℓ θ - empiricalRisk ℓ S θ ∂ρ =
      ∫ θ, risk P ℓ θ ∂ρ - ∫ θ, empiricalRisk ℓ S θ ∂ρ :=
  integral_sub (integrable_risk hℓ fun θ ↦ ae_of_all _ (hb θ))
    (integrable_empiricalRisk_of_norm_le hℓ hb S)

/-- **Unbiasedness of the average empirical risk.** For a jointly measurable loss bounded in norm by
`C`, a finite measure `ρ` on hypotheses fixed before the sample and a nonempty sample drawn from the
product of a probability law `P`, the mean over samples of the empirical risk averaged over `ρ` is
the risk averaged over `ρ`. -/
theorem integral_integral_empiricalRisk [MeasurableSpace Θ] [IsProbabilityMeasure P]
    {ρ : Measure Θ} [IsFiniteMeasure ρ] {n : ℕ} (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    {C : ℝ} (hb : ∀ θ z, ‖ℓ θ z‖ ≤ C) :
    ∫ S, ∫ θ, empiricalRisk ℓ S θ ∂ρ ∂(Measure.pi fun _ : Fin n ↦ P) = ∫ θ, risk P ℓ θ ∂ρ := by
  rw [integral_integral_swap (.of_bound
    ((measurable_empiricalRisk hℓ).comp measurable_swap).aestronglyMeasurable C
    (ae_of_all _ fun p ↦ norm_empiricalRisk_le hn (hb p.2) p.1))]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ integral_empiricalRisk hn
    (.of_bound hℓ.of_uncurry_left.aestronglyMeasurable C (ae_of_all _ (hb θ))))

end TauCeti.PACBayes
