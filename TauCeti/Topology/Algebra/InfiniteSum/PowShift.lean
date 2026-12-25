/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-!
# Shifting the coefficients of a convergent power series

In a commutative topological semiring, let `∑ₙ a n * t ^ n = α`. Moving the coefficients up by `c`
places multiplies the sum by `t ^ c` (`HasSum.mul_pow_shift`), so summing finitely many shifts, by
`δ j`, multiplies it by `∑ j, t ^ δ j` (`HasSum.sum_mul_pow_shift`).
-/

public section

variable {R : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]

/-- Shifting a convergent power series by `c` multiplies its value by `t ^ c`. -/
theorem HasSum.mul_pow_shift {a : ℕ → R} {t α : R} (h : HasSum (fun n ↦ a n * t ^ n) α)
    (c : ℕ) :
    HasSum (fun n ↦ (if c ≤ n then a (n - c) else 0) * t ^ n) (t ^ c * α) := by
  refine ((add_left_injective c).hasSum_iff fun n hn ↦ ?_).1 ?_
  · have : ¬c ≤ n := fun h ↦ hn ⟨n - c, Nat.sub_add_cancel h⟩
    simp [this]
  · refine (h.mul_left (t ^ c)).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring

/-- If the power series with coefficients `a` sums to `α` at `t`, the series obtained by summing
the shifts of `a` by `δ j` sums to `(∑ j, t ^ δ j) * α` at `t`. -/
theorem HasSum.sum_mul_pow_shift {J : Type*} [Fintype J] {a : ℕ → R} {t α : R}
    (h : HasSum (fun n ↦ a n * t ^ n) α) (δ : J → ℕ) :
    HasSum (fun n ↦ (∑ j, if δ j ≤ n then a (n - δ j) else 0) * t ^ n)
      ((∑ j, t ^ δ j) * α) := by
  simp only [Finset.sum_mul]
  exact hasSum_sum fun j _ ↦ h.mul_pow_shift (δ j)
