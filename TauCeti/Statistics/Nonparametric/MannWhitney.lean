/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Statistics.Nonparametric.LinearRankStatistic
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Mann–Whitney statistic

For two samples `x 1, …, x m` and `y 1, …, y n`, the *Mann–Whitney statistic*
`U = mannWhitney x y` is the number of pairs `(i, j)` with `x i < y j`. If no observation of `y` is
equal to an observation of `x` or to another observation of `y`, then `U` is the sum of the ranks
of `y` in the pooled sample minus `n(n + 1)/2`, so it is a linear rank statistic up to a constant.

When both samples are drawn independently from one probability law with null singletons, this
gives `E U = mn/2` and `Var U = mn(m + n + 1)/12`.

## Main definitions

* `TauCeti.mannWhitney x y`: the Mann–Whitney statistic `#{(i, j) | x i < y j}`.

## Main results

* `TauCeti.mannWhitney_eq_sum`: `U = ∑ⱼ #{i | x i < y j}`.
* `TauCeti.measurable_mannWhitney`: the statistic is measurable.
* `TauCeti.mannWhitney_eq_rankSum`, `TauCeti.mannWhitney_eq_linearRankStatistic`: `U` as a rank
  sum and as a linear rank statistic.
* `MeasureTheory.Measure.identDistrib_mannWhitney`: for two samples from a common law, `U` has the
  law of a linear rank statistic of one sample of size `m + n`, up to a constant.
* `MeasureTheory.Measure.integral_variance_mannWhitney`: the null mean and variance of `U`.

## References

* M. Hollander, D. A. Wolfe and E. Chicken, *Nonparametric Statistical Methods*, 3rd edition,
  Wiley, 2014, (4.15)–(4.16) and (4.18)–(4.19), p. 119.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

section Definition

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

/-- The **Mann–Whitney statistic** of two samples: the number of pairs `(i, j)` with
`x i < y j`. Ties `x i = y j` are not counted. -/
def mannWhitney [LT α] [DecidableLT α] (x : ι → α) (y : κ → α) : ℝ :=
  #{p : ι × κ | x p.1 < y p.2}

/-- The defining formula of the Mann–Whitney statistic. -/
theorem mannWhitney_def [LT α] [DecidableLT α] (x : ι → α) (y : κ → α) :
    mannWhitney x y = #{p : ι × κ | x p.1 < y p.2} :=
  (rfl)

/-- The Mann–Whitney statistic is the sum over the second sample of the number of observations of
the first sample below the given one. -/
theorem mannWhitney_eq_sum [LT α] [DecidableLT α] (x : ι → α) (y : κ → α) :
    mannWhitney x y = ∑ j, (#{i | x i < y j} : ℝ) := by
  simp only [mannWhitney_def, card_filter, Fintype.sum_prod_type_right, Nat.cast_sum]

/-- The Mann–Whitney statistic is a measurable function of the two samples. -/
@[fun_prop]
theorem measurable_mannWhitney [Preorder α] [DecidableLT α] [TopologicalSpace α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] : Measurable fun z : (ι → α) × (κ → α) ↦ mannWhitney z.1 z.2 := by
  simp only [mannWhitney_def, card_filter, Nat.cast_sum]
  refine Finset.measurable_sum _ fun p _ ↦ measurable_from_nat.comp ?_
  -- In a preorder `a < b` is `a ≤ b ∧ ¬ b ≤ a`, and `≤` has a closed graph.
  have hle (i j : (ι → α) × (κ → α) → α) (hi : Measurable i) (hj : Measurable j) :
      MeasurableSet {z | i z ≤ j z} :=
    OrderClosedTopology.isClosed_le'.measurableSet.preimage (hi.prodMk hj)
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [lt_iff_le_not_ge, Set.ofPred_and, ← Set.compl_ofPred]
  exact (hle _ _ (by fun_prop) (by fun_prop)).inter (hle _ _ (by fun_prop) (by fun_prop)).compl

end Definition

variable {m n : ℕ}

/-- The Mann–Whitney statistic is the sum of the ranks of the second sample in the pooled sample
minus `n(n + 1)/2`. This needs that no observation of the second sample is tied with any other
observation; ties within the first sample are allowed. -/
theorem mannWhitney_eq_rankSum {α : Type*} [LinearOrder α] {x : Fin m → α} {y : Fin n → α}
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    mannWhitney x y =
      (∑ j : Fin n, (rank (Fin.append x y) (Fin.natAdd m j) : ℝ)) - n * (n + 1) / 2 := by
  have hsum : ∑ j, (rank y j : ℝ) = ∑ k ∈ range n, ((k : ℝ) + 1) := by
    simpa using sum_comp_rank_of_injective hy fun k ↦ (k : ℝ)
  have hrange := sum_range_natCast_add_one_mul_two (R := ℝ) n
  rw [mannWhitney_eq_sum]
  simp only [rank_append_natAdd, fun i j ↦ (hxy i j).le_iff_lt, Nat.cast_add, sum_add_distrib]
  rw [hsum]
  linarith

/-- The Mann–Whitney statistic is the linear rank statistic of the pooled sample with the
coefficients `0` on the first and `1` on the second sample and the scores `a k = k`, minus
`n(n + 1)/2`. This needs that no observation of the second sample is tied with any other
observation; ties within the first sample are allowed. -/
theorem mannWhitney_eq_linearRankStatistic {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    mannWhitney x y =
      linearRankStatistic (fun i ↦ if m ≤ (i : ℕ) then 1 else 0) (fun k ↦ k)
        (Fin.append x y) - n * (n + 1) / 2 := by
  rw [mannWhitney_eq_rankSum hy hxy]
  simp [linearRankStatistic_def, Fin.sum_univ_add, fun i : Fin m ↦ i.isLt.not_ge]

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {m n : ℕ}

/-- The Mann–Whitney statistic of two independent i.i.d. samples of sizes `m` and `n` from a common
σ-finite measure with null singletons has the law of a linear rank statistic, minus `n(n + 1)/2`,
of one i.i.d. sample of size `m + n`. -/
theorem identDistrib_mannWhitney (P : Measure ℝ) [SigmaFinite P] [NullSingletonClass P] :
    IdentDistrib (fun z : (Fin m → ℝ) × (Fin n → ℝ) ↦ mannWhitney z.1 z.2)
      (fun x ↦ linearRankStatistic (fun i : Fin (m + n) ↦ if m ≤ (i : ℕ) then 1 else 0)
        (fun k ↦ k) x - n * (n + 1) / 2)
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      (Measure.pi fun _ ↦ P) := by
  have happ := measurePreserving_finAppend (m := m) (k := n) fun _ ↦ P
  refine .trans (.of_ae_eq measurable_mannWhitney.aemeasurable ?_)
    ((happ.hasLaw.identDistrib (MeasurePreserving.id _).hasLaw).comp
      ((measurable_linearRankStatistic _ _).sub_const _))
  -- Almost surely the pooled sample has no ties.
  filter_upwards [happ.quasiMeasurePreserving.ae (Probability.ae_injective_pi fun _ ↦ P)] with z hz
  obtain ⟨-, hy, hxy⟩ := Fin.append_injective_iff.1 hz
  exact mannWhitney_eq_linearRankStatistic hy hxy

/-- **The null mean and variance of the Mann–Whitney statistic**: for independent i.i.d. samples of
sizes `m` and `n` from one probability law with null singletons, `E U = mn/2` and
`Var U = mn(m + n + 1)/12`. -/
theorem integral_variance_mannWhitney (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] :
    ∫ z, mannWhitney z.1 z.2
        ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) = m * n / 2 ∧
      Var[fun z ↦ mannWhitney z.1 z.2;
          (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)] =
        m * n * (m + n + 1) / 12 := by
  have hid := P.identDistrib_mannWhitney (m := m) (n := n)
  set c : Fin (m + n) → ℝ := fun i ↦ if m ≤ (i : ℕ) then 1 else 0
  have hc : ∑ i, c i = n := by
    simp [c, Fin.sum_univ_add, -sum_boole, fun i : Fin m ↦ i.isLt.not_ge]
  have hc2 : ∑ i, c i ^ 2 = n := by simpa [c] using hc
  -- Gauss's sum and the sum of the squares of the ranks `1, …, m + n`.
  have h1 : ∑ k ∈ range (m + n), ((k + 1 : ℕ) : ℝ) = (m + n : ℕ) * ((m + n : ℕ) + 1) / 2 := by
    rw [eq_div_iff two_ne_zero, ← sum_range_natCast_add_one_mul_two]
    simp only [Nat.cast_add_one]
  have h2 : ∑ k ∈ range (m + n), ((k + 1 : ℕ) : ℝ) ^ 2 =
      (m + n : ℕ) * ((m + n : ℕ) + 1) * (2 * (m + n : ℕ) + 1) / 6 := by
    rw [eq_div_iff (by norm_num), ← sum_range_natCast_add_one_sq_mul_six]
    simp only [Nat.cast_add_one]
  constructor
  · rw [hid.integral_eq, integral_sub (integrable_linearRankStatistic _ _ _) (integrable_const _),
      integral_linearRankStatistic, hc, h1, integral_const, probReal_univ, one_smul]
    rcases eq_or_ne (m + n) 0 with h0 | h0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h0
      simp
    have hN : (m + n : ℝ) ≠ 0 := by exact_mod_cast h0
    push_cast
    field_simp
    ring
  · -- The sums of squared deviations of the coefficients and of the ranks from their means.
    have hd := sum_sq_sub_mean_eq_sum_sq_sub univ c
    have hr := sum_sq_sub_mean_eq_sum_sq_sub (range (m + n)) fun k ↦ ((k + 1 : ℕ) : ℝ)
    rw [card_univ, Fintype.card_fin, hc, hc2] at hd
    rw [card_range, h1, h2] at hr
    simp only [div_eq_inv_mul _ ((m + n : ℕ) : ℝ)] at hd hr
    rw [hid.variance_eq, variance_sub_const (by fun_prop), variance_linearRankStatistic, hc, h1,
      hd, hr]
    rcases eq_or_ne (m + n) 0 with h0 | h0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h0
      simp
    rcases eq_or_ne (m + n) 1 with h | h
    · -- For one observation in all, one of the samples is empty.
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Nat.add_eq_one_iff.1 h <;> simp
    have hN : (m + n : ℝ) ≠ 0 := by exact_mod_cast h0
    have hN1 : (m + n - 1 : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
    push_cast
    field_simp
    ring

end MeasureTheory.Measure
