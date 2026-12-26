/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import TauCeti.RingTheory.Valuation.PowSubPow

/-!
# Precision of polynomial evaluation for a valuation

Let `v` be a valuation and let `c` be an approximation of `x` with `v (x - c) ≤ γ`, where `x` and
`c` both have valuation at most `ρ`. Then `c ^ n` approximates `x ^ n` up to `γ * ρ ^ (n - 1)`
(`Valuation.map_pow_sub_pow_le`), so the value at `c` of a polynomial `f` with exact coefficients
approximates the value at `x` up to the largest of the `v (f.coeff n) * (γ * ρ ^ (n - 1))` with
`n ≠ 0`. The constant coefficient contributes no error.

For a valuation with values in `ℤᵐ⁰`, let `ord x` be the order of `x`, so that
`v x = WithZero.exp (-ord x)` for `v x ≠ 0`. The bound is then a budget of integers: if `x` is known
to absolute precision `N`, and `x` and `c` have order at least `a`, then `f.eval x` is known to
precision `m` as soon as `m ≤ N + ord (f.coeff n) + (n - 1) * a` for every `n ≠ 0` with
`f.coeff n ≠ 0`. The order `a` may be negative, in which case the terms of high degree lose
precision.

## Main results

* `Valuation.map_eval_sub_eval_le`: the error of a polynomial value.
* `Valuation.map_eval_sub_eval_le_exp`: the integer precision budget of a polynomial value.
-/

public section

open Polynomial WithZero

namespace Valuation

section General

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

/-- The error of a polynomial value: if `c` approximates `x` up to `γ`, and `x` and `c` have
valuation at most `ρ`, then `f.eval c` approximates `f.eval x` up to every bound of the
`v (f.coeff n) * (γ * ρ ^ (n - 1))` with `n ≠ 0`. -/
theorem map_eval_sub_eval_le (f : R[X]) {x c : R} {γ ρ B : Γ₀} (h : v (x - c) ≤ γ) (hx : v x ≤ ρ)
    (hc : v c ≤ ρ) (hB : ∀ n ≠ 0, f.coeff n ≠ 0 → v (f.coeff n) * (γ * ρ ^ (n - 1)) ≤ B) :
    v (f.eval x - f.eval c) ≤ B := by
  rw [eval_eq_sum, eval_eq_sum, Polynomial.sum, Polynomial.sum, ← Finset.sum_sub_distrib]
  refine v.map_sum_le fun n hn ↦ ?_
  rw [← mul_sub, map_mul]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · calc v (f.coeff n) * v (x ^ n - c ^ n) ≤ v (f.coeff n) * (γ * ρ ^ (n - 1)) := by
          gcongr
          exact (v.map_pow_sub_pow_le hx hc n).trans (by gcongr)
      _ ≤ B := hB n hn0 (mem_support_iff.mp hn)

end General

section Exp

variable {R : Type*} [Ring R] (v : Valuation R ℤᵐ⁰)

/-- **Precision of a polynomial value.** Let `x` have precision `N`, and let `x` and its
approximation `c` have order at least `a`. Then `f.eval x` has precision `m` when
`m ≤ N + o n + (n - 1) * a` for every nonzero coefficient of positive degree `n`, where `f.coeff n`
has order at least `o n`. -/
theorem map_eval_sub_eval_le_exp (f : R[X]) {x c : R} {N a m : ℤ} {o : ℕ → ℤ}
    (h : v (x - c) ≤ exp (-N)) (hx : v x ≤ exp (-a)) (hc : v c ≤ exp (-a))
    (ho : ∀ n ≠ 0, f.coeff n ≠ 0 → v (f.coeff n) ≤ exp (-o n))
    (hm : ∀ n ≠ 0, f.coeff n ≠ 0 → m ≤ N + o n + (n - 1) * a) :
    v (f.eval x - f.eval c) ≤ exp (-m) := by
  refine v.map_eval_sub_eval_le f h hx hc fun n hn hfn ↦ ?_
  calc v (f.coeff n) * (exp (-N) * exp (-a) ^ (n - 1))
      ≤ exp (-o n) * (exp (-N) * exp (-a) ^ (n - 1)) := by
        gcongr
        exact ho n hn hfn
    _ ≤ exp (-m) := by
        rw [← exp_nsmul, ← exp_add, ← exp_add, nsmul_eq_mul,
          Nat.cast_pred (Nat.pos_of_ne_zero hn), exp_le_exp]
        linarith [hm n hn hfn]

end Exp

end Valuation

end
