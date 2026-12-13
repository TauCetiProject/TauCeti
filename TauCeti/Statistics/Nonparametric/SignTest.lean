/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.Defs
import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# The sign test

For independent observations `X i` whose laws `P i` give a set `s` probability `1/2`, the
number of observations in `s` has the binomial law `Bin(n, 1/2)`. With `s = (θ₀, ∞)` this is the
null law of the sign statistic `#{i | θ₀ < X i}` under the hypothesis `P i (θ₀, ∞) = 1/2` for
every `i`: the test that rejects when the count is at least `k` has size `P(Bin(n, 1/2) ≥ k)`
under every such family of laws, which need not be identical or symmetric. For a law with no
atom at `θ₀`, the hypothesis says that `θ₀` is a median; a median at an atom need not satisfy it.

## Main results

* `TauCeti.measure_card_filter_mem_ge`: the binomial tail of the count of observations in `s`.
* `TauCeti.measure_card_gt_ge`: the size of the sign test.

## References

* M. Hollander, D. A. Wolfe and E. Chicken, *Nonparametric Statistical Methods*, 3rd ed.,
  Wiley, 2014, Section 3.4, Assumptions B1–B2 and (3.39)–(3.40), pp. 63–64.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-- **The count of independent observations in a set of probability `1/2` is binomial**: if
the laws `P i` give the measurable set `s` probability `1/2`, then the product law gives
`k ≤ #{i | x i ∈ s}` probability `∑_{k ≤ j ≤ n} C(n, j) / 2ⁿ`, with `n` the number of
observations. -/
theorem measure_card_filter_mem_ge {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)] {s : Set α} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) (hP : ∀ i, P i s = 1 / 2) (k : ℕ) :
    (Measure.pi P) {x | k ≤ (Finset.univ.filter fun i ↦ x i ∈ s).card} =
      ∑ j ∈ Finset.Icc k (Fintype.card ι),
        ((Fintype.card ι).choose j : ℝ≥0∞) / 2 ^ Fintype.card ι := by
  set N := Fintype.card ι
  have hlaw := Probability.hasLaw_card_filter_mem_pi P (s := fun _ ↦ s) fun _ ↦ hs
  have hp : (fun i ↦ (⟨(P i).real s, by simp⟩ : unitInterval)) =
      fun _ ↦ unitInterval.half := by
    funext i
    ext
    simp [measureReal_def, hP i]
  rw [hp, Probability.poissonBinomialMeasure_const] at hlaw
  have hT : MeasurableSet {j : ℕ | k ≤ j} := measurableSet_le measurable_const measurable_id
  -- The event is the preimage of `{j | k ≤ j}` under the count, by definition.
  rw [show {x : ι → α | k ≤ (Finset.univ.filter fun i ↦ x i ∈ s).card} =
      (fun x ↦ (Finset.univ.filter fun i ↦ x i ∈ s).card) ⁻¹' {j | k ≤ j} from rfl,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hT, hlaw.map_eq,
    ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    Probability.binomial_tail_eq_sum, unitInterval.coe_half,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := (Finset.mem_Icc.1 hj).2
  -- the binomial weight with `p = 1/2` is `C(N, j) / 2 ^ N`
  have hw : (N.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2) ^ (N - j) = N.choose j / 2 ^ N := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_cancel' hjN]
    simp [div_eq_mul_inv]
  rw [hw, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_pow]

/-- **The sign test**: if independent real observations have laws `P i` with
`P i (θ₀, ∞) = 1/2`, then the count `#{i | θ₀ < x i}` is at least `k` with probability
`P(Bin(n, 1/2) ≥ k) = ∑_{k ≤ j ≤ n} C(n, j) / 2ⁿ`. -/
theorem measure_card_gt_ge {n : ℕ} (P : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (θ₀ : ℝ) (hP : ∀ i, P i (Ioi θ₀) = 1 / 2) (k : ℕ) :
    (Measure.pi P) {x | k ≤ (Finset.univ.filter fun i ↦ θ₀ < x i).card} =
      ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ≥0∞) / 2 ^ n := by
  simpa using measure_card_filter_mem_ge P measurableSet_Ioi hP k

end TauCeti
