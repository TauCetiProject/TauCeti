/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Truncated Cauchy products modulo powers of an ideal

Let `I` be an ideal of a commutative ring and `a`, `b` sequences with `aₙ` and `bₙ` in `Iⁿ`. Then
the Cauchy product `cₙ = Σ_(i + j = n) aᵢ bⱼ` satisfies

`(Σ_(i < N) aᵢ) (Σ_(j < N) bⱼ) ≡ Σ_(n < N) cₙ  (mod I^N)`

(`Ideal.sum_range_mul_sum_range_sub_mem_pow`): the two sides differ by the products `aᵢ bⱼ` with
`i, j < N ≤ i + j`, each of which lies in `I^(i + j) ⊆ I^N`. So, in an `I`-adically complete ring,
the sum of a sequence with `aₙ ∈ Iⁿ` turns Cauchy products into products, one truncation at a
time; the plethystic exponential `Ω[g + h] = Ω[g] Ω[h]` of the symmetric functions is an instance.

The double sum is rearranged by `Finset.Nat.sum_range_sum_antidiagonal` and
`Finset.Nat.sum_range_sum_range_eq_add`, which rest on Mathlib's `Finset.sum_range_diag_flip`, as
does Mathlib's Cauchy product formula for series (`cauchy_product`).
-/

public section

open Finset

namespace Ideal

/-- **Truncated Cauchy products modulo powers of an ideal**: if `aₙ` and `bₙ` lie in `Iⁿ` for every
`n`, then `(Σ_(i < N) aᵢ) (Σ_(j < N) bⱼ)` and `Σ_(n < N) Σ_(i + j = n) aᵢ bⱼ` are congruent modulo
`I^N`. -/
theorem sum_range_mul_sum_range_sub_mem_pow {R : Type*} [CommRing R] {I : Ideal R} {a b : ℕ → R}
    (ha : ∀ n, a n ∈ I ^ n) (hb : ∀ n, b n ∈ I ^ n) (N : ℕ) :
    (∑ i ∈ range N, a i) * (∑ j ∈ range N, b j) -
      ∑ n ∈ range N, ∑ p ∈ antidiagonal n, a p.1 * b p.2 ∈ I ^ N := by
  rw [sum_mul_sum, Nat.sum_range_sum_range_eq_add (fun i j => a i * b j) le_rfl le_rfl,
    Nat.sum_range_sum_antidiagonal (fun i j => a i * b j), add_sub_cancel_left]
  exact sum_mem fun i _ => sum_mem fun l _ =>
    pow_le_pow_right (by omega : N ≤ i + (N - i + l)) (pow_add I _ _ ▸ mul_mem_mul (ha i) (hb _))

end Ideal
