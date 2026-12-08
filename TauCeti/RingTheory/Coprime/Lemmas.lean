/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Coprimality of the products `a b (a + b)` and `a² + a b + b²`, and of prime powers

For coprime elements `a` and `b` of a commutative ring, the products `a b (a + b)` and
`a² + a b + b²` are coprime: the product `a b` and the sum `a + b` are coprime, and
`a² + a b + b²` is `(a + b)² - a b`.

Up to the factors `16`, these products are the square root of the discriminant and the `c₄` of
the Frey–Hellegouarch curve `y² = x (x - a) (x + b)`, whose discriminant is `16 (a b (a + b))²` and
whose `c₄` is `16 (a² + a b + b²)`. So the coprimality says that away from `2` the Frey curve of a
coprime pair has good or multiplicative reduction everywhere.

Multiplying a coprime pair by a common factor `y` preserves this: a common divisor of `y * a` and
`y * b`, for `a` and `b` coprime, divides `y`, as `y` is a combination of `y * a` and `y * b`.
This is how a gcd decomposition `(g * e, g * s)` with `e` and `s` coprime determines `g` up to
units.

Powers of distinct rational primes are pairwise coprime in any commutative ring, so divisibilities
`p ^ e p ∣ z` at finitely many distinct primes combine to `∏ p ∈ P, p ^ e p ∣ z`. Mathlib's
`Finset.prod_primes_dvd` gives only the squarefree product `∏ p ∈ P, p`. In particular a positive
integer `n` divides `z` in any commutative ring as soon as each prime power `p ^ v_p(n)` does.

## Main results

* `IsCoprime.dvd_of_dvd_mul_right_of_dvd_mul_right`: if `x` divides `y * a` and `y * b` with `a`
  and `b` coprime, then `x` divides `y`.
* `IsCoprime.mul_mul_add_sq_add_mul_add_sq`: if `a` and `b` are coprime, so are `a b (a + b)` and
  `a² + a b + b²`.
* `Finset.prod_primes_pow_dvd`: prime powers dividing `z` combine to their product.
* `TauCeti.natCast_pow_multiplicity_dvd`: `p ^ v_p(n)` divides `n` in any semiring.
* `TauCeti.natCast_dvd_iff_forall_pow_multiplicity_dvd`: `n ∣ z` iff `p ^ v_p(n) ∣ z` for each
  prime factor `p` of `n ≠ 0`.
-/

public section

/-- If `x` divides both `y * a` and `y * b` with `a` and `b` coprime, then `x` divides `y`. -/
theorem IsCoprime.dvd_of_dvd_mul_right_of_dvd_mul_right {R : Type*} [CommSemiring R]
    {x y a b : R} (h : IsCoprime a b) (ha : x ∣ y * a) (hb : x ∣ y * b) : x ∣ y := by
  obtain ⟨u, v, huv⟩ := h
  calc x ∣ u * (y * a) + v * (y * b) := dvd_add (ha.mul_left u) (hb.mul_left v)
    _ = y * (u * a + v * b) := by ring
    _ = y := by rw [huv, mul_one]

variable {R : Type*} [CommRing R] {a b : R}

/-- For coprime elements `a` and `b` of a commutative ring, the products `a b (a + b)` and
`a² + a b + b²` are coprime. -/
theorem IsCoprime.mul_mul_add_sq_add_mul_add_sq (h : IsCoprime a b) :
    IsCoprime (a * b * (a + b)) (a ^ 2 + a * b + b ^ 2) := by
  have hab : IsCoprime (a * b) (a + b) :=
    .mul_left (by simpa using h.mul_add_left_right 1) (by simpa using h.symm.add_mul_left_right 1)
  -- `a² + a b + b² = (a + b)² - a b`
  rw [show a ^ 2 + a * b + b ^ 2 = (a + b) ^ 2 + a * b * -1 by ring]
  exact .mul_left (hab.pow_right.add_mul_left_right _)
    (by simpa [sq, IsCoprime.neg_right_iff] using hab.symm)

/-- If `(p : R) ^ e p` divides `z` for each prime `p` in a finite set `P`, then so does the product
`∏ p ∈ P, (p : R) ^ e p`: distinct primes give pairwise coprime prime powers. -/
theorem Finset.prod_primes_pow_dvd {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℕ) {z : R} (h : ∀ p ∈ P, (p : R) ^ e p ∣ z) :
    ∏ p ∈ P, (p : R) ^ e p ∣ z :=
  Finset.prod_dvd_of_coprime (fun p hp q hq hpq =>
    (((Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq).cast).pow) h

namespace TauCeti

/-- The `p`-part `p ^ v_p(n)` of a natural number `n` divides `n` in any semiring. -/
theorem natCast_pow_multiplicity_dvd {R : Type*} [Semiring R] (p n : ℕ) :
    (p : R) ^ multiplicity p n ∣ (n : R) := by
  exact_mod_cast Nat.cast_dvd_cast (α := R) (pow_multiplicity_dvd p n)

/-- In a commutative ring, a positive integer `n` divides `z` if and only if `p ^ v_p(n)` divides
`z` for each prime factor `p` of `n`. -/
theorem natCast_dvd_iff_forall_pow_multiplicity_dvd {n : ℕ} (hn : n ≠ 0) {z : R} :
    (n : R) ∣ z ↔ ∀ p ∈ n.primeFactors, (p : R) ^ multiplicity p n ∣ z := by
  refine ⟨fun h p _ ↦ ?_, fun h ↦ ?_⟩
  · exact (natCast_pow_multiplicity_dvd p n).trans h
  · rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    exact Finset.prod_primes_pow_dvd (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) _ fun p hp ↦ by
      simpa [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)] using h p hp

end TauCeti
