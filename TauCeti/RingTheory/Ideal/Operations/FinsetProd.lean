/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Finite products of ideals and of their elements

In a nontrivial commutative semiring without zero divisors, for instance a domain, a product of
ideals indexed by a finite set is zero exactly when one of the factors is zero
(`Ideal.prod_eq_bot`). Mathlib states this for multisets of ideals of a domain, as
`Ideal.multiset_prod_eq_bot`.

If `n` elements `xᵢ` of an ideal `I` of a commutative ring are congruent to `yᵢ` modulo `I ^ 2`,
then the products `∏ xᵢ` and `∏ yᵢ` are congruent modulo `I ^ (n + 1)`
(`Finset.prod_sub_prod_mem_pow_card_succ`). If the `xᵢ` lie in `I`, then `∏ (1 + xᵢ)` is congruent
to `1 + ∑ xᵢ` modulo `I ^ 2` (`Finset.prod_one_add_sub_one_add_sum_mem_sq`).
-/

public section

namespace Ideal

/-- In a nontrivial commutative semiring without zero divisors, for instance a domain, a finite
product of ideals is zero exactly when one of the factors is zero. This is the `Finset` form of
`Ideal.multiset_prod_eq_bot`. -/
@[simp]
theorem prod_eq_bot {R ι : Type*} [CommSemiring R] [Nontrivial R] [NoZeroDivisors R]
    {s : Finset ι} {J : ι → Ideal R} :
    ∏ i ∈ s, J i = ⊥ ↔ ∃ i ∈ s, J i = ⊥ :=
  Finset.prod_eq_zero_iff

end Ideal

/-- If the `xᵢ` lie in `I` and are congruent to `yᵢ` modulo `I ^ 2`, then the products of `n` of
them are congruent modulo `I ^ (n + 1)`: the leading term of a product depends only on the leading
terms of the factors. -/
theorem Finset.prod_sub_prod_mem_pow_card_succ {R ι : Type*} [CommRing R] {I : Ideal R}
    (s : Finset ι) {x y : ι → R} (hx : ∀ i ∈ s, x i ∈ I) (h : ∀ i ∈ s, x i - y i ∈ I ^ 2) :
    ∏ i ∈ s, x i - ∏ i ∈ s, y i ∈ I ^ (s.card + 1) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.forall_mem_cons] at hx h
    have hxs : ∏ j ∈ s, x j ∈ I ^ s.card := by
      simpa using Ideal.prod_mem_prod (I := fun _ ↦ I) hx.2
    have hy : y i ∈ I := (Submodule.sub_mem_iff_right _ hx.1).1 (Ideal.pow_le_self two_ne_zero h.1)
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons,
      show x i * ∏ j ∈ s, x j - y i * ∏ j ∈ s, y j =
        (x i - y i) * ∏ j ∈ s, x j + y i * (∏ j ∈ s, x j - ∏ j ∈ s, y j) by ring]
    refine add_mem ?_ ?_
    · convert Ideal.mul_mem_mul h.1 hxs using 1
      ring
    · convert Ideal.mul_mem_mul hy (ih hx.2 h.2) using 1
      ring

/-- If all `xᵢ` lie in an ideal `I`, then `∏ (1 + xᵢ)` is congruent to `1 + ∑ xᵢ` modulo
`I ^ 2`. -/
theorem Finset.prod_one_add_sub_one_add_sum_mem_sq {R ι : Type*} [CommRing R] {I : Ideal R}
    (s : Finset ι) {x : ι → R} (hx : ∀ i ∈ s, x i ∈ I) :
    ∏ i ∈ s, (1 + x i) - (1 + ∑ i ∈ s, x i) ∈ I ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.forall_mem_cons] at hx
    rw [Finset.prod_cons, Finset.sum_cons, show (1 + x i) * ∏ j ∈ s, (1 + x j) -
        (1 + (x i + ∑ j ∈ s, x j)) = (1 + x i) * (∏ j ∈ s, (1 + x j) - (1 + ∑ j ∈ s, x j)) +
          x i * ∑ j ∈ s, x j by ring]
    exact add_mem (Ideal.mul_mem_left _ _ (ih hx.2))
      (pow_two I ▸ Ideal.mul_mem_mul hx.1 (sum_mem hx.2))
