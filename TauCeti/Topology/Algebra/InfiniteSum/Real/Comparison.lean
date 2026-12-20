/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Comparison of nonnegative real series with a multiple of a summable series

A nonnegative real family `f` dominated by `M g`, for a summable family `g`, is summable, and a
bound `∑ g ≤ b` gives `∑ f ≤ M b`.

## Main results

* `TauCeti.summable_and_tsum_le_of_le_mul`: if `0 ≤ f ≤ M g` with `M ≥ 0`, `g` summable and
  `∑ g ≤ b`, then `f` is summable and `∑ f ≤ M b`.
-/

public section

namespace TauCeti

/-- A nonnegative family dominated by `M` times a summable family with sum at most `b` is summable,
with sum at most `M b`. -/
theorem summable_and_tsum_le_of_le_mul {α : Type*} {f g : α → ℝ} {M b : ℝ}
    (hf : ∀ a, 0 ≤ f a) (hle : ∀ a, f a ≤ M * g a) (hM : 0 ≤ M) (hg : Summable g)
    (hsum : ∑' a, g a ≤ b) : Summable f ∧ ∑' a, f a ≤ M * b := by
  have hMg := hg.mul_left M
  have hfs : Summable f := .of_nonneg_of_le hf hle hMg
  refine ⟨hfs, ?_⟩
  calc ∑' a, f a ≤ ∑' a, M * g a := hfs.tsum_le_tsum hle hMg
    _ = M * ∑' a, g a := tsum_mul_left
    _ ≤ M * b := mul_le_mul_of_nonneg_left hsum hM

end TauCeti
