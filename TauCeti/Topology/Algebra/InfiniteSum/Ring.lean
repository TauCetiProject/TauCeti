/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Weighted finite sums of series

Interchange a finite weighted sum and a series of products, factoring the common prefactor
outside the series and the common pointwise factor outside the finite sum.
-/

public section

namespace TauCeti

/-- Interchange a finite weighted sum and a series with a common prefactor `c` and a common
pointwise factor `f`, provided each series of products is summable. -/
theorem sum_mul_mul_tsum_eq_mul_tsum_mul_sum {α β R : Type*} [NonUnitalCommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [T2Space R]
    (s : Finset α) (c : R) (w : α → R) (f : β → R) (e : α → β → R)
    (h : ∀ a ∈ s, Summable fun m ↦ f m * e a m) :
    ∑ a ∈ s, w a * (c * ∑' m, f m * e a m) =
      c * ∑' m, f m * ∑ a ∈ s, w a * e a m := by
  calc
    _ = ∑ a ∈ s, c * ∑' m, w a * (f m * e a m) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [mul_left_comm (w a) c, (h a ha).tsum_mul_left]
    _ = _ := by
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun a ha ↦ (h a ha).mul_left (w a))]
      congr 1
      exact tsum_congr fun m ↦ by simp only [Finset.mul_sum, mul_left_comm (w _) (f m)]

end TauCeti
