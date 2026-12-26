/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
public import TauCeti.Statistics.PACBayes.Risk
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Statistics.PACBayes.ChangeOfMeasure
import TauCeti.Statistics.PACBayes.Maurer.Inequality

/-!
# The Seeger–Maurer and McAllester PAC-Bayesian bounds

For a loss with values almost surely in `[0, 1]`, a prior `π` on the hypotheses, which may be any
finite measure, an i.i.d. sample of size `n ≥ 1` and `δ > 0`, let `R(ρ)` and `r(ρ)` be the risk and
the empirical risk averaged over a posterior `ρ`. With probability at least `1 − δ`, every posterior
of finite relative entropy to `π` satisfies the Seeger–Maurer bound
`klBin (r(ρ)) (R(ρ)) ≤ (KL(ρ‖π) + log (2√n / δ)) / n`,
where `klBin` is the binary relative entropy, and McAllester's bound
`R(ρ) ≤ r(ρ) + √((KL(ρ‖π) + log (2√n / δ)) / (2n))`.
Unlike Catoni's bounds (`TauCeti.PACBayes.catoni_bound`), these have no inverse temperature to
choose before seeing the sample.

The Seeger–Maurer bound is the change of measure inequality for the exponent
`n klBin (r(θ)) (R(θ)) − log (2√n)`, whose exponential moment is at most `1` by Maurer's inequality
(`TauCeti.PACBayes.lintegral_exp_mul_klBin_le`), followed by Jensen's inequality for `klBin`. The
exponent is unbounded above and need not be integrable for the posterior, so both steps go through
integrable lower bounds
(`TauCeti.measure_exists_integral_gt_klDiv_add_log_le_of_ae_le` and
`TauCeti.exists_integrable_le_klBin_of_lt_klBin_integral`). At a reference risk `0` or `1`, `klBin`
takes a junk value unless the two risks agree; on almost every sample they do agree there, for
`π`-almost every hypothesis. McAllester's bound follows by Pinsker's inequality for `klBin`.

## Main results

* `TauCeti.PACBayes.seeger_maurer_bound`: the Seeger–Maurer bound.
* `TauCeti.PACBayes.mcallester_bound`: McAllester's bound with Maurer's constant.

## References

* A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099 (2004), Theorem 5 (p. 7).
* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in
  Machine Learning 17 (2024), arXiv:2110.11216, Theorem 3.1 (p. 27), Theorem 3.3 (p. 28) and the
  remark of §3.2.3 (p. 29).

Maurer's Theorem 5 is for finite sets of data points and hypotheses and `n ≥ 8`. Alquier's Theorem
3.1 has McAllester's original constants.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Function
open Real (exp log)
open scoped ENNReal

namespace TauCeti.PACBayes

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] (P : Measure Z)
  [IsZeroOrProbabilityMeasure P] {ℓ : Θ → Z → ℝ} {n : ℕ}

/-- On almost every nonempty sample, for `π`-almost every hypothesis, the empirical risk and the
risk form a pair in the domain of joint convexity of `klBin`: the risk is in `(0, 1)`, or the two
agree. -/
private lemma ae_ae_mem_klBin_domain (π : Measure Θ) [SFinite π] (hn : n ≠ 0)
    (hℓ : Measurable (uncurry ℓ)) (hb : ∀ᵐ θ ∂π, ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), ∀ᵐ θ ∂π, (empiricalRisk ℓ S θ, risk P ℓ θ) ∈
      (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ)) := by
  have hD : MeasurableSet (Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} : Set (ℝ × ℝ)) :=
    (measurableSet_Icc.prod measurableSet_Ioo).union (toFinite _).measurableSet
  refine (Measure.ae_ae_comm (((measurable_empiricalRisk hℓ).prodMk
    ((measurable_risk hℓ).comp measurable_fst)) hD)).1 (hb.mono fun θ hθ ↦ ?_)
  have hR : risk P ℓ θ ∈ Icc 0 1 := risk_mem_Icc hθ
  by_cases h : risk P ℓ θ = 0 ∨ risk P ℓ θ = 1
  · filter_upwards [ae_empiricalRisk_eq_risk_of_risk_eq_zero_or_one hn
      hℓ.of_uncurry_left.aestronglyMeasurable hθ h] with S hS
    exact .inr (by rcases h with h | h <;> simp [hS, h])
  · rw [not_or] at h
    filter_upwards [ae_all_iff.2 fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ P) i).ae hθ] with S hS
    refine .inl ⟨?_, hR.1.lt_of_ne' h.1, hR.2.lt_of_ne h.2⟩
    simpa [empiricalRisk_def] using Finset.univ.sum_div_card_mem_Icc fun i _ ↦ hS i

omit [MeasurableSpace Θ] in
/-- Maurer's inequality for the empirical risk, normalized to an exponential moment at most `1`, the
form the change of measure inequality takes. For the empty sample the exponent is `0`. -/
private lemma lintegral_exp_mul_klBin_sub_log_le {θ : Θ}
    (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) :
    ∫⁻ S, ENNReal.ofReal (exp (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ) - log (2 * √n)))
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · have h0 : Measure.pi (fun _ : Fin n ↦ (0 : Measure Z)) = 0 :=
      Measure.measure_univ_eq_zero.1 (by simp [Measure.pi_univ, hn])
    simp [h0]
  have hpos : 0 < 2 * √(n : ℝ) := by positivity
  simp_rw [Real.exp_sub, Real.exp_log hpos, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hpos).ne'),
    ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  simpa only [one_mul, empiricalRisk_def, risk_def] using
    lintegral_exp_mul_klBin_le (P := P) hb hn

variable (π : Measure Θ) [IsFiniteMeasure π]

/-- **The Seeger–Maurer bound.** Let `π` be a prior, which may be any finite measure, and let the
loss be jointly measurable, with values `P`-almost surely in `[0, 1]` for `π`-almost every
hypothesis. For a sample of size `n ≠ 0` drawn from the product of `P` and `δ > 0`, the samples on
which some posterior `ρ` of finite relative entropy to `π` has
`(KL(ρ‖π) + log (2√n / δ)) / n < klBin (r(ρ)) (R(ρ))` have outer probability at most `δ`, where
`R(ρ)` and `r(ρ)` are the risk and the empirical risk averaged over `ρ`. -/
theorem seeger_maurer_bound (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ᵐ θ ∂π, ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧
      klDiv ρ π ≠ ∞ ∧ ((klDiv ρ π).toReal + log (2 * √n / δ)) / n <
        klBin (∫ θ, empiricalRisk ℓ S θ ∂ρ) (∫ θ, risk P ℓ θ ∂ρ)} ≤ ENNReal.ofReal δ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hlog : log (2 * √n / δ) = log (2 * √n) + log (1 / δ) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
  refine (measure_mono_ae ?_).trans (measure_exists_integral_gt_klDiv_add_log_le_of_ae_le _ π
    (f := fun θ S ↦ n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ) - log (2 * √n))
    (((measurable_klBin.comp ((measurable_empiricalRisk hℓ).prodMk
      ((measurable_risk hℓ).comp measurable_fst))).const_mul _).sub_const _)
    (hb.mono fun θ hθ ↦ lintegral_exp_mul_klBin_sub_log_le P hθ) hδ)
  filter_upwards [ae_ae_mem_klBin_domain P π hn hℓ hb] with S hS
  rintro ⟨ρ, hρ, hKL, hbad⟩
  have hρS : ∀ᵐ θ ∂ρ, _ := (klDiv_ne_top_iff.1 hKL).1.ae_le hS
  obtain ⟨φ, hφ, hle, hlt⟩ := exists_integrable_le_klBin_of_lt_klBin_integral
    (.of_mem_Icc 0 1 (measurable_empiricalRisk hℓ).of_uncurry_right.aemeasurable
      (hρS.mono fun _ hθ ↦ (mem_klBin_domain_iff.1 hθ).1)) hρS hbad
  refine ⟨ρ, fun θ ↦ n * φ θ - log (2 * √n), hρ, hKL,
    (hφ.const_mul _).sub (integrable_const _), ?_, ?_⟩
  · filter_upwards [hle] with θ hθ
    gcongr
  · rw [integral_sub (hφ.const_mul _) (integrable_const _), integral_const_mul]
    rw [div_lt_iff₀' hn', hlog] at hlt
    simp only [integral_const, probReal_univ, one_smul]
    linarith

/-- **McAllester's bound** with Maurer's constant. Let `π` be a prior, which may be any finite
measure, and let the loss be jointly measurable, with values `P`-almost surely in `[0, 1]` for
`π`-almost every hypothesis. For a sample of size `n ≠ 0` drawn from the product of `P` and `δ > 0`,
the samples on which some posterior `ρ` of finite relative entropy to `π` has
`r(ρ) + √((KL(ρ‖π) + log (2√n / δ)) / (2n)) < R(ρ)` have outer probability at most `δ`, where
`R(ρ)` and `r(ρ)` are the risk and the empirical risk averaged over `ρ`. -/
theorem mcallester_bound (hn : n ≠ 0) (hℓ : Measurable (uncurry ℓ))
    (hb : ∀ᵐ θ ∂π, ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin n ↦ P) {S | ∃ ρ : Measure Θ, IsProbabilityMeasure ρ ∧
      klDiv ρ π ≠ ∞ ∧ ∫ θ, empiricalRisk ℓ S θ ∂ρ +
        √(((klDiv ρ π).toReal + log (2 * √n / δ)) / (2 * n)) < ∫ θ, risk P ℓ θ ∂ρ} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono_ae ?_).trans (seeger_maurer_bound P π hn hℓ hb hδ)
  filter_upwards [ae_ae_mem_klBin_domain P π hn hℓ hb] with S hS
  rintro ⟨ρ, hρ, hKL, hbad⟩
  have hρS : ∀ᵐ θ ∂ρ, _ := (klDiv_ne_top_iff.1 hKL).1.ae_le hS
  refine ⟨ρ, hρ, hKL, lt_of_lt_of_le ?_ (two_mul_sq_sub_le_klBin (integral_mem_klBin_domain
    (.of_mem_Icc 0 1 (measurable_risk hℓ).aemeasurable
      (hρS.mono fun _ hθ ↦ (mem_klBin_domain_iff.1 hθ).2.1)) hρS))⟩
  have h := Real.lt_sq_of_sqrt_lt (lt_sub_iff_add_lt'.2 hbad)
  rw [← neg_sq, neg_sub, ← div_lt_iff₀' two_pos, div_div, mul_comm _ (2 : ℝ)]
  exact h

/-- The Seeger–Maurer bound fails for the empty sample: the empirical risk is `0` and the right side
is the junk value `x / 0 = 0`, so at risk `1 / 2` the bound would read `log 2 ≤ 0`. -/
example {A : Set Z} (hA : MeasurableSet A) (hPA : P.real A = 1 / 2) {δ : ℝ} (hδ : δ < 1) :
    ¬ Measure.pi (fun _ : Fin 0 ↦ P) {S | ∃ ρ : Measure Unit, IsProbabilityMeasure ρ ∧
      klDiv ρ (Measure.dirac ()) ≠ ∞ ∧
        ((klDiv ρ (Measure.dirac ())).toReal + log (2 * √(0 : ℕ) / δ)) / (0 : ℕ) <
          klBin (∫ θ, empiricalRisk (fun _ ↦ A.indicator 1) S θ ∂ρ)
            (∫ θ, risk P (fun _ ↦ A.indicator 1) θ ∂ρ)} ≤ ENNReal.ofReal δ := by
  have hR : risk P (fun _ : Unit ↦ A.indicator 1) () = 1 / 2 := by
    rw [risk_def, integral_indicator_one hA, hPA]
  rw [not_le]
  refine lt_of_lt_of_eq (b := 1) (by simpa using hδ) (Eq.symm ?_)
  rw [← (by simp : Measure.pi (fun _ : Fin 0 ↦ P) univ = 1)]
  refine congrArg _ (eq_univ_of_forall fun S ↦ ?_)
  have hlog : log (1 - 2⁻¹) < 0 := Real.log_neg (by norm_num) (by norm_num)
  exact ⟨Measure.dirac (), inferInstance, by simp, by simpa [hR] using hlog⟩

/-- McAllester's bound fails for the empty sample: at risk `1 / 2` it would read `1 / 2 ≤ 0`. -/
example {A : Set Z} (hA : MeasurableSet A) (hPA : P.real A = 1 / 2) {δ : ℝ} (hδ : δ < 1) :
    ¬ Measure.pi (fun _ : Fin 0 ↦ P) {S | ∃ ρ : Measure Unit, IsProbabilityMeasure ρ ∧
      klDiv ρ (Measure.dirac ()) ≠ ∞ ∧ ∫ θ, empiricalRisk (fun _ ↦ A.indicator 1) S θ ∂ρ +
        √(((klDiv ρ (Measure.dirac ())).toReal + log (2 * √(0 : ℕ) / δ)) / (2 * (0 : ℕ))) <
          ∫ θ, risk P (fun _ ↦ A.indicator 1) θ ∂ρ} ≤ ENNReal.ofReal δ := by
  have hR : risk P (fun _ : Unit ↦ A.indicator 1) () = 1 / 2 := by
    rw [risk_def, integral_indicator_one hA, hPA]
  rw [not_le]
  refine lt_of_lt_of_eq (b := 1) (by simpa using hδ) (Eq.symm ?_)
  rw [← (by simp : Measure.pi (fun _ : Fin 0 ↦ P) univ = 1)]
  refine congrArg _ (eq_univ_of_forall fun S ↦ ?_)
  exact ⟨Measure.dirac (), inferInstance, by simp, by simp [hR]⟩

/-- For one hypothesis, a sample of size `1` and empirical risk `0`, the Seeger–Maurer bound on the
risk `R` is `R ≤ 1 − δ / 2`, which is not vacuous. -/
example {δ R : ℝ} (hR : R < 1) (h : klBin 0 R ≤ (0 + log (2 * √(1 : ℕ) / δ)) / (1 : ℕ))
    (hδ : 0 < δ) : R ≤ 1 - δ / 2 := by
  rw [klBin_zero_left] at h
  have h1 : 0 < 1 - R := sub_pos.2 hR
  have h2 : log (δ / 2) ≤ log (1 - R) := by
    rw [← neg_le_neg_iff, ← Real.log_inv (δ / 2), inv_div]
    simpa using h
  linarith [(Real.log_le_log_iff (by positivity) h1).1 h2]

end TauCeti.PACBayes
