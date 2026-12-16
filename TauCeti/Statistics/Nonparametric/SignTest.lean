/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.Defs
import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# The sign test

For independent observations `X i` whose laws `P i` give prescribed sets `s i` probability `1/2`,
the number of indices with `X i ∈ s i` has the binomial law `Bin(n, 1/2)`
(`TauCeti.Probability.measure_card_filter_mem_ge`). With `s i = (θ₀, ∞)` for every `i` this is the
null law of the sign statistic `#{i | θ₀ < X i}` under the hypothesis `P i (θ₀, ∞) = 1/2` for
every `i`: the test that rejects when the count is at least `k` has size `P(Bin(n, 1/2) ≥ k)`
under every such family of laws, which need not be identical or symmetric. For a law with no
atom at `θ₀`, the hypothesis says that `θ₀` is a median; a median at an atom need not satisfy it.

## Main results

* `TauCeti.measure_card_gt_ge`: the size of the sign test.

## References

* M. Hollander, D. A. Wolfe and E. Chicken, *Nonparametric Statistical Methods*, 3rd ed.,
  Wiley, 2014, Section 3.4, Assumptions B1–B2 and (3.39)–(3.40), pp. 63–64.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-- **The sign test**: if independent real observations have laws `P i` with
`P i (θ₀, ∞) = 1/2`, then the count `#{i | θ₀ < x i}` is at least `k` with probability
`P(Bin(n, 1/2) ≥ k) = ∑_{k ≤ j ≤ n} C(n, j) / 2ⁿ`. -/
theorem measure_card_gt_ge {n : ℕ} (P : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (θ₀ : ℝ) (hP : ∀ i, P i (Ioi θ₀) = 1 / 2) (k : ℕ) :
    (Measure.pi P) {x | k ≤ (Finset.univ.filter fun i ↦ θ₀ < x i).card} =
      ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ≥0∞) / 2 ^ n := by
  simpa using Probability.measure_card_filter_mem_ge P (fun _ ↦ measurableSet_Ioi) hP k

end TauCeti
