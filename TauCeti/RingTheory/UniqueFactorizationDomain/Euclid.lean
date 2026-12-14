/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Euclid's lemma for a family of multipliers

In a unique factorization monoid, Euclid's lemma cancels a multiplier `b` from `a ∣ b * c` when
`a` is nonzero and `a` and `b` have no common prime factor. This file proves the version for a
family of multipliers: if `a` is nonzero, `a ∣ b i * c` for every `i`, and no prime factor of `a`
divides every `b i`, then `a ∣ c`. No single `b i` need be relatively prime to `a`. The condition
`a ≠ 0` cannot be dropped: a field has no prime element, and there `0 ∣ 0 * 1` although `0 ∤ 1`.

## Main results

* `UniqueFactorizationMonoid.dvd_of_forall_dvd_mul_right_of_no_prime_factors`: Euclid's lemma for
  a nonzero `a` and a family of multipliers without a common prime factor dividing `a`.
-/

public section

namespace UniqueFactorizationMonoid

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]

/-- **Euclid's lemma for a family of multipliers.** If `a` is nonzero, `a ∣ b i * c` for every
`i` and no prime factor of `a` divides every `b i`, then `a ∣ c`. Compare
`UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors`, the case of one
multiplier. -/
theorem dvd_of_forall_dvd_mul_right_of_no_prime_factors {ι : Type*} {a c : R} {b : ι → R}
    (ha : a ≠ 0)
    (no_factors : ∀ ⦃d⦄, d ∣ a → (∀ i, d ∣ b i) → ¬Prime d) (h : ∀ i, a ∣ b i * c) : a ∣ c := by
  induction a using induction_on_prime generalizing c with
  | h₁ => exact absurd rfl ha
  | h₂ a ha' => exact ha'.dvd
  | h₃ a p ha₀ hp ih =>
    -- Some multiplier is prime to `p`, so `p` divides `c`.
    obtain ⟨i₀, hi₀⟩ := not_forall.mp fun hall ↦ no_factors (dvd_mul_right p a) hall hp
    obtain ⟨c', rfl⟩ := (hp.dvd_or_dvd ((dvd_mul_right p a).trans (h i₀))).resolve_left hi₀
    -- Cancel `p` and apply the induction hypothesis to the cofactors.
    refine mul_dvd_mul_left p (ih ha₀ (fun d hd hall ↦ no_factors (hd.mul_left p) hall) fun i ↦ ?_)
    have hi := h i
    rw [mul_left_comm] at hi
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hi

end UniqueFactorizationMonoid
