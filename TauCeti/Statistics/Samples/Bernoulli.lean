/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Statistics.Sufficiency.Factorization
public import TauCeti.Statistics.Completeness.Symmetric
public import Mathlib.Analysis.Convex.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# The number of successes in Bernoulli trials

In a sample of independent Bernoulli trials with a common success probability, the number
of successes is sufficient. It is also complete when the probabilities range over any
nondegenerate interval, including both the open and closed unit intervals. Thus unbiased
estimators based on the count are unique up to almost sure equality.

The likelihood factors through the count even at the deterministic endpoints. For completeness
we use Pfanzagl, *Parametric Statistical Theory* (1994), Theorem 1.5.10, in the form
`TauCeti.ae_eq_zero_pi_of_isCompleteStatistic_of_convex`. The two ingredients for one trial
are the affine dependence of its law on the parameter and the fact that an affine function
vanishing at two distinct points vanishes identically.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval NNReal

namespace TauCeti

/-- The density of a Bernoulli sample relative to counting measure, expressed in terms
of the number of successes. This includes the empty sample and probabilities zero and one. -/
theorem hasDensity_pi_bernoulliMeasure {ι : Type*} [Fintype ι] (p : I) :
    HasDensity (Measure.pi fun _ : ι ↦ Ber(true, false, p)) Measure.count
      (fun x ↦ (p : ℝ) ^ #{i | x i = true} *
        (1 - p : ℝ) ^ (Fintype.card ι - #{i | x i = true})) := by
  let P := Measure.pi fun _ : ι ↦ Ber(true, false, p)
  have hmass (x : ι → Bool) : P.real {x} =
      (p : ℝ) ^ #{i | x i = true} * (1 - p : ℝ) ^ (Fintype.card ι - #{i | x i = true}) := by
    rw [Probability.measureReal_pi_bernoulliMeasure_singleton, prod_ite, prod_const, prod_const]
    have h := card_filter_add_card_filter_not (s := univ) (fun i ↦ x i = true)
    rw [card_univ] at h
    rw [← h, Nat.add_sub_cancel_left]
  refine ⟨measurable_of_countable _, ae_of_all _ fun x ↦ ?_, ?_⟩
  · dsimp only
    rw [← hmass]
    exact measureReal_nonneg
  · have he (x : ι → Bool) : ENNReal.ofReal (P.real {x}) = P {x} := ofReal_measureReal
    simp_rw [← hmass, he, count_withDensity, Measure.sum_smul_dirac]
    rfl

/-- The success count is sufficient for any family of Bernoulli success probabilities. -/
theorem isSufficientStatistic_card_filter_pi_bernoulliMeasure {Θ ι : Type*} [Fintype ι]
    (p : Θ → I) :
    IsSufficientStatistic (fun θ ↦ Measure.pi fun _ : ι ↦ Ber(true, false, p θ))
      (fun x ↦ #{i | x i = true}) := by
  -- Factor once on the full model so the same kernel works for every parameterization.
  have h :
      IsSufficientStatistic (fun p : I ↦ Measure.pi fun _ : ι ↦ Ber(true, false, p))
        (fun x ↦ #{i | x i = true}) := by
    refine isSufficientStatistic_of_exists_factorization _ Measure.count _
      (fun p ↦ hasDensity_pi_bernoulliMeasure p) _ (measurable_of_countable _)
      (fun p k ↦ (p : ℝ) ^ k * (1 - p : ℝ) ^ (Fintype.card ι - k)) (fun _ ↦ 1)
      (fun p ↦ ⟨measurable_of_countable _, fun k ↦ ?_⟩) measurable_const
      (fun p ↦ ae_of_all _ fun x ↦ by simp)
    exact mul_nonneg (pow_nonneg p.property.1 _) (pow_nonneg (sub_nonneg.mpr p.property.2) _)
  obtain ⟨hm, K, hK, hdis⟩ := isSufficientStatistic_def.mp h
  exact isSufficientStatistic_def.mpr ⟨hm, K, hK, fun θ ↦ hdis (p θ)⟩

variable {Θ : Type*} {p : Θ → I}

/-- For one Bernoulli observation, two distinct success probabilities already give
completeness of the identity statistic. -/
theorem isCompleteStatistic_id_bernoulliMeasure
    (hne : (Set.range fun θ ↦ (p θ : ℝ)).Nontrivial) :
    IsCompleteStatistic (fun θ ↦ Ber(true, false, p θ)) id := by
  rw [isCompleteStatistic_iff]
  rintro g _ hg θ
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := hne
  have h (k : Θ) : (p k : ℝ) * g true + (1 - p k : ℝ) * g false = 0 := by
    simpa only [id_eq, integral_bernoulliMeasure, smul_eq_mul] using (hg k).2
  have heq : g true = g false := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hij)
    linear_combination h i - h j
  have hz : g false = 0 := by simpa [heq, sub_mul] using h i
  exact ae_of_all _ fun b ↦ by cases b <;> simp [heq, hz]

/-- The success count in a Bernoulli sample is complete whenever the success probabilities
range over a nondegenerate interval. The parameterization need not be injective. -/
theorem isCompleteStatistic_card_filter_pi_bernoulliMeasure (n : ℕ)
    (hconv : Convex ℝ (Set.range fun θ ↦ (p θ : ℝ)))
    (hne : (Set.range fun θ ↦ (p θ : ℝ)).Nontrivial) :
    IsCompleteStatistic (fun θ ↦ Measure.pi fun _ : Fin n ↦ Ber(true, false, p θ))
      (fun x ↦ #{i | x i = true}) := by
  let B : Θ → ProbabilityMeasure Bool := fun θ ↦ ⟨Ber(true, false, p θ), inferInstance⟩
  have hc : IsCompleteStatistic
      (fun Q : Set.range B ↦ ((Q : ProbabilityMeasure Bool) : Measure Bool)) id := by
    rw [isCompleteStatistic_iff]
    rintro g hg hzero ⟨_, θ, rfl⟩
    exact isCompleteStatistic_iff.mp (isCompleteStatistic_id_bernoulliMeasure hne) g hg
      (fun i ↦ hzero ⟨B i, i, rfl⟩) θ
  rw [isCompleteStatistic_iff]
  intro g hg hzero θ
  refine ae_eq_zero_pi_of_isCompleteStatistic_of_convex hc ?_
    (hg.comp (measurable_of_countable _)) ?_ ?_ (Set.mem_range_self θ)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ a ha
    have hab := add_tsub_cancel_of_le ha
    have hab' : (a : ℝ) + ((1 - a : ℝ≥0) : ℝ) = 1 := by exact_mod_cast hab
    obtain ⟨k, hk⟩ := hconv (Set.mem_range_self i) (Set.mem_range_self j)
      a.coe_nonneg (1 - a : ℝ≥0).coe_nonneg hab'
    exact ⟨B k, Set.mem_range_self k, Probability.bernoulliMeasure_eq_smul_add_smul
      true false hab hk⟩
  · intro _ _
    simp only [Function.comp_apply, card_filter_comp_perm]
  · rintro _ ⟨i, rfl⟩
    exact hzero i

end TauCeti
