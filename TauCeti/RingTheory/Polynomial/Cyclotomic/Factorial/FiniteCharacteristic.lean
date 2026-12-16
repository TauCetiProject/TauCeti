/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial

/-!
# Factorial polynomials in prime characteristic

Let `m` be a common multiple of the positive integers up to `N`.
In characteristic `p`, a sufficiently large power of `p` gives an exponent
`m * p ^ k` for which `X` raised to that exponent is one modulo `P_N`.

## Main results

* `TauCeti.factorialPoly_dvd_X_pow_mul_prime_pow_sub_one`: A finite divisibility bound.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, §7.1.
-/

public section

namespace TauCeti

open Finset Polynomial

/-- If every positive integer up to `N` divides `m` and `N ≤ p ^ k`, then `P_N` divides
`X ^ (m * p ^ k) - 1` in characteristic `p`. -/
theorem factorialPoly_dvd_X_pow_mul_prime_pow_sub_one
    (R : Type*) [CommRing R] {p m N k : ℕ} [Fact p.Prime] [CharP R p]
    (hm : ∀ i ∈ Ioc 0 N, i ∣ m) (hk : N ≤ p ^ k) :
    factorialPoly R N ∣ (X ^ (m * p ^ k) - 1 : R[X]) := by
  have hd : factorialPoly R N ∣ ((X : R[X]) ^ m - 1) ^ (p ^ k) :=
    dvd_trans (factorialPoly_dvd_X_pow_sub_one_pow (R := R) hm) (pow_dvd_pow _ hk)
  rw [sub_pow_char_pow (p := p), one_pow, ← pow_mul] at hd
  exact hd

end TauCeti
