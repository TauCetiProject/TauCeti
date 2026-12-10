/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
public import Mathlib.Data.Finset.Max

/-!
# Gaussian multinomial coefficients along a composition

Let `S` be a finite set of a linear order, and give each `a ∈ S` a multiplicity `c a`, with total
`N = ∑_{a ∈ S} c a`. List the elements of `S` in increasing order `a₁ < ⋯ < a_r`, with cumulative
counts `M_a = ∑_{b ∈ S, b ≤ a} c b`. This file proves two identities over every commutative
semiring, which describe the Gaussian multinomial coefficient
`[N; c a₁, …, c a_r]_t = [N]_t! / ∏_a [c a]_t!` without division.

* **The q-integer splits along the composition.** The blocks of `c a` consecutive exponents
  starting at `∑_{b < a} c b` tile `{0, …, N - 1}`, so
  `∑_{a ∈ S} t^(∑_{b < a} c b) [c a]_t = [N]_t`, where `[m]_t = 1 + t + ⋯ + t^(m-1)`
  (`TauCeti.sum_pow_sum_lt_mul_sum_range_pow`).
* **The Gaussian multinomial is a product of Gaussian binomials.** Choosing the positions of the
  largest letter, then of the next largest, and so on,
  `∏_{a ∈ S} [M_a c a]_t [c a]_t! = [N]_t!` (`TauCeti.prod_gaussianBinomial_mul_qFactorial`), so
  `∏_a [M_a c a]_t` is the Gaussian multinomial coefficient. For two values this is the factorial
  form `[N k]_t [k]_t! [N-k]_t! = [N]_t!`
  (`TauCeti.gaussianBinomial_mul_qFactorial_mul_qFactorial`).

These identities compute the inversion generating function of the rearrangements of a word with
given letter multiplicities (`TauCeti.sum_pow_card_inversions_comp`).

## References

* G. E. Andrews, *The Theory of Partitions*, Encyclopedia of Mathematics and its Applications 2,
  Addison-Wesley, 1976, Chapter 3 (Gaussian polynomials and Gaussian multinomial coefficients).
-/

public section

open Finset

namespace TauCeti

variable {R β : Type*} [CommSemiring R] [LinearOrder β]

/-- **The q-integer splits along a composition.** For multiplicities `c a` of the elements of a
finite set `S` of a linear order, the blocks of exponents `∑_{b < a} c b + j`, `j < c a`, tile the
range below the total `∑_{a ∈ S} c a`:
`∑_{a ∈ S} t^(∑_{b < a} c b) (1 + t + ⋯ + t^(c a - 1)) = 1 + t + ⋯ + t^(∑_a c a - 1)`. -/
theorem sum_pow_sum_lt_mul_sum_range_pow (t : R) (S : Finset β) (c : β → ℕ) :
    ∑ a ∈ S, t ^ (∑ b ∈ S with b < a, c b) * ∑ j ∈ range (c a), t ^ j =
      ∑ j ∈ range (∑ a ∈ S, c a), t ^ j := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    -- Below the new maximum `a` nothing changes, and `a` itself sees all of `S` below it.
    have hlt : ∀ x ∈ S, ∑ b ∈ insert a S with b < x, c b = ∑ b ∈ S with b < x, c b := fun x hx ↦ by
      simp [filter_insert, not_lt.2 (ha x hx).le]
    have htop : ∑ b ∈ insert a S with b < a, c b = ∑ b ∈ S, c b := by
      simp [filter_insert, filter_true_of_mem ha]
    rw [sum_insert haS, sum_insert haS, htop,
      sum_congr rfl fun x hx ↦ congrArg (fun e ↦ t ^ e * ∑ j ∈ range (c x), t ^ j) (hlt x hx), ih,
      add_comm (c a), sum_range_add, mul_sum, add_comm]
    simp only [pow_add]

/-- **The Gaussian multinomial coefficient as a product of Gaussian binomials.** For
multiplicities `c a` of the elements of a finite set `S` of a linear order, with cumulative counts
`M_a = ∑_{b ≤ a} c b` and total `N = ∑_{a ∈ S} c a`, the Gaussian binomials and q-factorials
satisfy `∏_{a ∈ S} [M_a c a]_t [c a]_t! = [N]_t!`. So `∏_a [M_a c a]_t` is the Gaussian multinomial
coefficient `[N]_t! / ∏_a [c a]_t!`. -/
theorem prod_gaussianBinomial_mul_qFactorial (t : R) (S : Finset β) (c : β → ℕ) :
    ∏ a ∈ S, gaussianBinomial t (∑ b ∈ S with b ≤ a, c b) (c a) * qFactorial t (c a) =
      qFactorial t (∑ a ∈ S, c a) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    -- Below the new maximum `a` the cumulative counts do not change, and at `a` they are the
    -- total.
    have hle : ∀ x ∈ S, ∑ b ∈ insert a S with b ≤ x, c b = ∑ b ∈ S with b ≤ x, c b := fun x hx ↦ by
      simp [filter_insert, not_le.2 (ha x hx)]
    have htop : ∑ b ∈ insert a S with b ≤ a, c b = c a + ∑ b ∈ S, c b := by
      rw [filter_true_of_mem fun x hx ↦ ?_, sum_insert haS]
      rcases mem_insert.1 hx with rfl | hx
      exacts [le_rfl, (ha x hx).le]
    rw [prod_insert haS, sum_insert haS, htop, prod_congr rfl fun x hx ↦ congrArg
      (fun e ↦ gaussianBinomial t e (c x) * qFactorial t (c x)) (hle x hx), ih,
      ← gaussianBinomial_mul_qFactorial_mul_qFactorial t (Nat.le_add_right (c a) (∑ b ∈ S, c b)),
      Nat.add_sub_cancel_left]

end TauCeti
