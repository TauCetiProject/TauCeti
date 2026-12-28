/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Geometric series over exponent vectors

Let `κ` be a finite type and let every index `a : I` have an exponent vector `t a : κ → ℕ`. If the
number of indices with a given exponent vector `x` grows at most like `u ^ ∑ i, x i`, then the
series `∑' a, r ^ ∑ i, t a i` in `ℝ≥0∞` is bounded by a multiple of the product over `κ` of the
geometric series of ratio `r * u`, so it is finite for `r * u < 1`.

## Main results

* `ENNReal.tsum_pow_sum_lt_top_of_encard_le`: for `t : I → κ → ℕ` with fibre bound
  `(t ⁻¹' {x}).encard ≤ C * u ^ ∑ i, x i`, `C ≠ ∞` and `r * u < 1`, `∑' a, r ^ ∑ i, t a i < ∞`.

## Provenance

`ENNReal.tsum_pow_sum_lt_top_of_encard_le` generalizes `New.SiegelWeil.tsum_div_two_pow_lt_top` in
`grh/src/Lib/SiegelWeil/Formula/WeilRange.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), which is the case of powers of `2`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- **Geometric series over exponent vectors.** If at most `C * u ^ ∑ i, x i` indices `a` have the
exponent vector `t a = x`, for every `x : κ → ℕ`, with `C ≠ ∞` and `r * u < 1`, then
`∑' a, r ^ ∑ i, t a i` is finite. -/
theorem tsum_pow_sum_lt_top_of_encard_le {I κ : Type*} [Fintype κ] (t : I → κ → ℕ)
    {C r u : ℝ≥0∞} (hC : C ≠ ∞) (hru : r * u < 1)
    (ht : ∀ x : κ → ℕ, ((t ⁻¹' {x}).encard : ℝ≥0∞) ≤ C * u ^ ∑ i, x i) :
    ∑' a : I, r ^ ∑ i, t a i < ∞ := calc
  _ ≤ ∑' x : κ → ℕ, r ^ (∑ i, x i) * (C * u ^ ∑ i, x i) :=
      tsum_le_tsum_mul_of_map_encard_le t (fun _ ↦ le_rfl) ht
  _ = C * ∏ _i : κ, ∑' k : ℕ, (r * u) ^ k := by
      rw [ENNReal.prod_tsum, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      rw [Finset.prod_pow_eq_pow_sum, mul_pow, mul_left_comm]
  _ < ∞ := by
      refine ENNReal.mul_lt_top hC.lt_top (ENNReal.prod_lt_top fun _ _ ↦ ?_)
      rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
      exact tsub_pos_of_lt hru

end ENNReal
