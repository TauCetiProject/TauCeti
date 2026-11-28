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
Consequently one common power of `p` clears the multinomial denominators in all degrees below
`p ^ f`. This enables the use of integral diagonal weights in polynomial pairings.

The denominator bound is used in `New.Average.exists_isAdjointWeight` in
`grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace IsLocalRing

/-- In a local ring where the prime `p` is not a unit, `p ^ e` clears the multinomial
denominator if `e` is at least `s.card - 1` times the base-`p` logarithm of the sum of the
parts. In particular, `s.card * f` works uniformly when that sum is at most `p ^ f`. -/
theorem exists_multinomial_mul_eq_prime_pow {R ι : Type*} [Ring R] [IsLocalRing R]
    {p e : ℕ} (hp : p.Prime) (hpR : ¬ IsUnit (p : R)) (s : Finset ι) (a : ι → ℕ)
    (he : (s.card - 1) * Nat.log p (∑ i ∈ s, a i) ≤ e) :
    ∃ c : R, (Nat.multinomial s a : R) * c = (p : R) ^ e :=
  exists_natCast_mul_eq_prime_pow hp hpR (Nat.multinomial_pos s a).ne'
    ((Nat.factorization_multinomial_le_mul_log s a p).trans he)

end IsLocalRing
