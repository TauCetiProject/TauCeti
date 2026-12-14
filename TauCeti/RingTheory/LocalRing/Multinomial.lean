/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Clearing multinomial denominators in a local ring

In a local ring where the prime `p` is not a unit, every integer prime to `p` is a unit.
Consequently one common power of `p` clears the multinomial denominators in all degrees at most
`p ^ f`. This enables the use of integral diagonal weights in polynomial pairings.

The denominator bound is used in `New.Average.exists_isAdjointWeight` in
`grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace Nat.Prime

/-- In a local ring where the prime `p` is not a unit, `p ^ e` clears the multinomial
denominator if `e` is at least `s.card - 1` times the base-`p` logarithm of the sum of the
parts. In particular, `s.card * f` works uniformly when that sum is at most `p ^ f`. -/
theorem exists_multinomial_mul_eq_prime_pow {R ι : Type*} [Ring R] [IsLocalRing R]
    {p e : ℕ} (hp : p.Prime) (hpR : ¬ IsUnit (p : R)) (s : Finset ι) (a : ι → ℕ)
    (he : (s.card - 1) * Nat.log p (∑ i ∈ s, a i) ≤ e) :
    ∃ c : R, (Nat.multinomial s a : R) * c = (p : R) ^ e :=
  hp.exists_natCast_mul_eq_prime_pow hpR (Nat.multinomial_pos s a).ne'
    ((s.factorization_multinomial_le_mul_log a p).trans he)

/-- A single power `p ^ e` clears every multinomial on `s` whose parts sum to at most `p ^ f`,
provided `e` is at least `(s.card - 1) * f`. The prime `p` must be a nonunit in the local ring. -/
theorem exists_multinomial_mul_eq_prime_pow_of_sum_le {R ι : Type*} [Ring R] [IsLocalRing R]
    {p e f : ℕ} (hp : p.Prime) (hpR : ¬ IsUnit (p : R)) (s : Finset ι) (a : ι → ℕ)
    (ha : ∑ i ∈ s, a i ≤ p ^ f) (he : (s.card - 1) * f ≤ e) :
    ∃ c : R, (Nat.multinomial s a : R) * c = (p : R) ^ e := by
  have hlog := (Nat.log_mono_right ha).trans_eq (Nat.log_pow hp.one_lt f)
  exact hp.exists_multinomial_mul_eq_prime_pow hpR s a ((Nat.mul_le_mul_left _ hlog).trans he)

end Nat.Prime
