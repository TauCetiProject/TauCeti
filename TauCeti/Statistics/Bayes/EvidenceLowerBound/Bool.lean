/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.HasLaw

/-!
# The importance-weighted bounds on a two-point latent space

When the importance weight `w = TauCeti.isWeight p q` takes only two values, `a` on a set `A`
(null-measurable for `q`) and `b` off it, the importance-weighted bound `L_k`
(`MeasureTheory.Measure.iwElbo`) is a finite sum. Among `k` independent samples of the proposal
`q`, the number `j` of samples in `A` is binomial with parameters `k` and `q A`
(`TauCeti.Probability.hasLaw_card_filter_mem_pi`), and the average of the `k` importance weights
is `((k - j) b + j a) / k`. So

  `L_k = ∑_{j ≤ k} C(k, j) (q A)^j (q Aᶜ)^(k - j) log (((k - j) b + j a) / k)`

(`MeasureTheory.Measure.iwElbo_eq_sum_choose_of_isWeight_ae_eq_ite`). This is always the case on
the latent space `Bool`, with `A = {true}`
(`MeasureTheory.Measure.iwElbo_bool_eq_sum_choose`). No hypothesis on the model `p` is needed:
the junk values `Real.log 0 = 0` and `0 / 0 = 0` enter on both sides alike, so the formula also
computes the bounds when `q ≪ p` fails. This gives the exact values of the bounds in the small
examples that show which hypotheses of the theorems on `L_k` are needed.

## References

* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, eq. (8), p. 3.
-/

public section

open MeasureTheory Finset TauCeti ProbabilityTheory

namespace MeasureTheory.Measure

variable {Z : Type*} [MeasurableSpace Z]

/-- **The importance-weighted bounds of a two-valued weight.** For a probability measure `q` and
any measure `p` whose importance weight `w = TauCeti.isWeight p q` is `q`-almost everywhere `a`
on a `q`-null-measurable set `A` and `b` off it, the importance-weighted bound `L_k` is the
expectation, over the binomial number `j` of the first `k` samples in `A`, of the logarithm of the
average weight `((k - j) b + j a) / k`. -/
theorem iwElbo_eq_sum_choose_of_isWeight_ae_eq_ite {p q : Measure Z} [IsProbabilityMeasure q]
    {A : Set Z} [DecidablePred (· ∈ A)] (hA : NullMeasurableSet A q) {a b : ℝ}
    (hw : ∀ᵐ z ∂q, isWeight p q z = if z ∈ A then a else b) (k : ℕ) :
    iwElbo p q k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q.real A ^ j * q.real Aᶜ ^ (k - j) *
      Real.log (((k - j : ℕ) * b + j * a) / k) := by
  let g : ℕ → ℝ := fun j ↦ Real.log (((k - j : ℕ) * b + j * a) / k)
  -- The integrand only depends on the first `k` coordinates.
  have hk : iwElbo p q k = ∫ y, Real.log ((k : ℝ)⁻¹ * ∑ i, isWeight p q (y i))
      ∂Measure.pi fun _ : range k ↦ q := by
    rw [iwElbo_def, ← integral_restrict_infinitePi (fun _ : ℕ ↦ q)
      (Measurable.log (by fun_prop)).aestronglyMeasurable]
    congr 1 with ω
    rw [isEstimator_one, ← sum_coe_sort]
    simp only [Finset.restrict_def]
  -- Almost surely, the integrand is `g` of the number of samples in `A`.
  have hg : (fun y : range k → Z ↦ Real.log ((k : ℝ)⁻¹ * ∑ i, isWeight p q (y i))) =ᵐ[
      Measure.pi fun _ : range k ↦ q] fun y ↦ g #{i | y i ∈ A} := by
    filter_upwards [ae_all_iff.2 fun i ↦
      (measurePreserving_eval (fun _ : range k ↦ q) i).hasLaw.ae hw] with y hy
    have hc : #{i | y i ∉ A} = k - #{i | y i ∈ A} := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (range k))) fun i ↦ y i ∈ A
      simp only [card_univ, Fintype.card_coe, card_range] at h
      omega
    rw [Finset.sum_congr rfl fun i _ ↦ hy i, sum_ite, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, hc]
    simp only [g, Function.eval]
    rw [div_eq_inv_mul, add_comm (_ * a)]
  -- The number of samples in `A` is binomial; the two proofs that its success probability lies in
  -- `[0, 1]` agree by proof irrelevance.
  have hlaw : HasLaw (fun y : range k → Z ↦ #{i | y i ∈ A})
      (Probability.poissonBinomialMeasure fun _ : range k ↦ ⟨q.real A, by simp⟩)
      (Measure.pi fun _ : range k ↦ q) :=
    Probability.hasLaw_card_filter_mem_pi (fun _ : range k ↦ q) (s := fun _ ↦ A)
      fun _ ↦ hA
  rw [Probability.poissonBinomialMeasure_const, Fintype.card_coe, card_range] at hlaw
  rw [hk, integral_congr_ae hg, ← Function.comp_def g, hlaw.integral_comp (by fun_prop),
    integral_binomial, ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [probReal_compl_eq_one_sub₀ hA, smul_eq_mul, g]

/-- **The importance-weighted bounds on `Bool`.** For a probability measure `q` on `Bool` and any
measure `p`, the importance-weighted bound `L_k` is the expectation, over the binomial number `j`
of the first `k` samples equal to `true`, of the logarithm of the average weight
`((k - j) w(false) + j w(true)) / k`, with `w = TauCeti.isWeight p q`. -/
theorem iwElbo_bool_eq_sum_choose (p q : Measure Bool) [IsProbabilityMeasure q] (k : ℕ) :
    iwElbo p q k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q.real {true} ^ j *
      q.real {false} ^ (k - j) *
        Real.log (((k - j : ℕ) * isWeight p q false + j * isWeight p q true) / k) := by
  rw [iwElbo_eq_sum_choose_of_isWeight_ae_eq_ite (A := {true}) (a := isWeight p q true)
    (b := isWeight p q false) (measurableSet_singleton _).nullMeasurableSet
    (ae_of_all _ fun z ↦ by cases z <;> simp), Bool.compl_singleton, Bool.not_true]

end MeasureTheory.Measure
