/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Products of series grouped by total degree

A finite product of series `∑ₖ f i k` over `k : ℕ` is the sum of the products `∏ i, f i (m i)` over
all multi-indices `m : ι → ℕ`. Grouping the multi-indices by their total degree `n = ∑ i, m i`, that
is, over the finite sets `Finset.piAntidiag Finset.univ n`, gives the Cauchy product of finitely
many series. In `ℝ≥0∞` no summability is needed.

## Main results

* `ENNReal.prod_tsum_eq_tsum_sum_piAntidiag`: the product of a finite family of series.
* `ENNReal.tsum_pow_eq_tsum_sum_piAntidiag`: the power of a single series.
-/

public section

open Finset
open scoped ENNReal

namespace ENNReal

/-- **The Cauchy product of finitely many series** in `ℝ≥0∞`:
`∏ i, ∑' k, f i k` is the sum over `n` of the finite sums of `∏ i, f i (m i)` over the
multi-indices `m` of total degree `n`. -/
theorem prod_tsum_eq_tsum_sum_piAntidiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ → ℝ≥0∞) :
    ∏ i, ∑' k, f i k = ∑' n, ∑ m ∈ (univ : Finset ι).piAntidiag n, ∏ i, f i (m i) := by
  calc ∏ i, ∑' k, f i k = ∑' m : ι → ℕ, ∏ i, f i (m i) := ENNReal.prod_tsum f
    _ = ∑' n, ∑' m : {m : ι → ℕ // ∑ i, m i = n}, ∏ i, f i (m.val i) := by
        rw [← (Equiv.sigmaFiberEquiv fun m : ι → ℕ ↦ ∑ i, m i).tsum_eq, tsum_sigma']
        rfl
    _ = _ := by
        refine tsum_congr fun n ↦ ?_
        rw [← Finset.tsum_subtype]
        exact (Equiv.subtypeEquivRight fun m ↦ by simp).tsum_eq
          fun m : {m // m ∈ (univ : Finset ι).piAntidiag n} ↦ ∏ i, f i (m.val i)

/-- The `d`-th power of a series in `ℝ≥0∞`, grouped by total degree. -/
theorem tsum_pow_eq_tsum_sum_piAntidiag (f : ℕ → ℝ≥0∞) (d : ℕ) :
    (∑' k, f k) ^ d = ∑' n, ∑ m ∈ (univ : Finset (Fin d)).piAntidiag n, ∏ i, f (m i) := by
  simpa using prod_tsum_eq_tsum_sum_piAntidiag fun _ : Fin d ↦ f

end ENNReal
