/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Ideal.Order.Basic

/-!
# Order bound for derivative ideals

Over arbitrary commutative rings `k` and `R`, the Leibniz rule and the unconditional localization
inclusion `Ideal.map_derivativeIdeal_le` show that every `k`-derivation lowers ideal order at a
prime by at most one: `I.orderAt p ≤ (I.derivativeIdeal k).orderAt p + 1`, with no finiteness,
regularity, or characteristic hypothesis.

## Main results

* `Ideal.localOrder_le_localOrder_derivativeIdeal_add_one`: the derivative ideal lowers order
  by at most one in a local ring, even over a commutative semiring base.
* `Ideal.orderAt_le_orderAt_derivativeIdeal_add_one`: over commutative rings `k` and `R`,
  `I.orderAt p ≤ (I.derivativeIdeal k).orderAt p + 1` at every prime `p`.
* `Ideal.orderAt_sub_le_orderAt_iterate_derivativeIdeal`: the `n`-th iterate lowers order by at
  most `n`.
* `Ideal.orderAt_derivativeIdeal_eq_sub_one_of_natCast_add_two_le`: deduces
  `(I.derivativeIdeal k).orderAt p = I.orderAt p - 1` from the order-increase step
  `n + 1 ≤ (I.derivativeIdeal k).orderAt p → n + 2 ≤ I.orderAt p`.
* `Ideal.orderAt_derivativeIdeal_iterate_eq_sub_of_forall`: lifts the one-step order drop to
  iterates.
-/

public section

namespace Ideal

/-- In a commutative local ring over a commutative semiring `k`, the derivative ideal lowers
local order by at most one. -/
theorem localOrder_le_localOrder_derivativeIdeal_add_one (k : Type*) [CommSemiring k]
    {R : Type*} [CommRing R] [IsLocalRing R] [Algebra k R] (I : Ideal R) :
    I.localOrder ≤ (I.derivativeIdeal k).localOrder + 1 := by
  refine ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_
  cases m with
  | zero => simp
  | succ n =>
    rw [natCast_le_localOrder_iff] at hm
    have hn := (natCast_le_localOrder_iff (I.derivativeIdeal k) n).mpr
      (derivativeIdeal_le_pow_of_le_pow_succ k hm)
    rw [Nat.cast_succ]
    exact add_le_add_left hn 1

/-- At any prime of a commutative `k`-algebra `R` over a commutative ring `k`, the derivative
ideal lowers ideal order by at most one. -/
theorem orderAt_le_orderAt_derivativeIdeal_add_one (k : Type*) [CommRing k] {R : Type*}
    [CommRing R] [Algebra k R] (I : Ideal R) (p : PrimeSpectrum R) :
    I.orderAt p ≤ (I.derivativeIdeal k).orderAt p + 1 := by
  rw [orderAt_def, orderAt_def]
  exact (localOrder_le_localOrder_derivativeIdeal_add_one k _).trans
    (add_le_add_left (localOrder_anti (map_derivativeIdeal_le k p.asIdeal.primeCompl I)) 1)

/-- At any prime of a commutative `k`-algebra `R` over a commutative ring `k`, the `n`-th iterated
derivative ideal lowers ideal order by at most `n`. -/
theorem orderAt_sub_le_orderAt_iterate_derivativeIdeal (k : Type*) [CommRing k] {R : Type*}
    [CommRing R] [Algebra k R] (I : Ideal R) (p : PrimeSpectrum R) (n : ℕ) :
    I.orderAt p - n ≤ ((derivativeIdeal k)^[n] I).orderAt p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← tsub_tsub]
    exact (tsub_le_tsub_right ih 1).trans (tsub_le_iff_right.mpr
      (orderAt_le_orderAt_derivativeIdeal_add_one k _ p))

/-- If every positive lower bound `n + 1` on `(I.derivativeIdeal k).orderAt p` improves to `n + 2`
on `I.orderAt p`, then `(I.derivativeIdeal k).orderAt p = I.orderAt p - 1`. -/
theorem orderAt_derivativeIdeal_eq_sub_one_of_natCast_add_two_le (k : Type*) [CommRing k]
    {R : Type*} [CommRing R] [Algebra k R] (I : Ideal R) (p : PrimeSpectrum R)
    (h : ∀ n : ℕ, ((n + 1 : ℕ) : ℕ∞) ≤ (I.derivativeIdeal k).orderAt p →
      ((n + 2 : ℕ) : ℕ∞) ≤ I.orderAt p) :
    (I.derivativeIdeal k).orderAt p = I.orderAt p - 1 := by
  refine le_antisymm ?_
    (tsub_le_iff_right.mpr (orderAt_le_orderAt_derivativeIdeal_add_one k I p))
  refine ENat.forall_natCast_le_iff_le.mp fun m hm ↦ ?_
  cases m with
  | zero => simp
  | succ n => exact ENat.le_sub_of_add_le_right ENat.one_ne_top (h n (by exact_mod_cast hm))

/-- If `derivativeIdeal k` lowers the order at `p` of every ideal by `1`, then its `n`-th iterate
lowers the order of `I` at `p` by `n`. -/
theorem orderAt_derivativeIdeal_iterate_eq_sub_of_forall (k : Type*) [CommSemiring k] {R : Type*}
    [CommRing R] [Algebra k R] (I : Ideal R) (p : PrimeSpectrum R) (n : ℕ)
    (h : ∀ J : Ideal R, (J.derivativeIdeal k).orderAt p = J.orderAt p - 1) :
    ((derivativeIdeal k)^[n] I).orderAt p = I.orderAt p - n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', h, ih, tsub_tsub, Nat.cast_succ]

end Ideal
