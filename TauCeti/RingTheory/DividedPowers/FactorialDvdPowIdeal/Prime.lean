/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# A prime-power criterion for factorial divisibility

If an ideal is closed under division of the `p`-th power by `p`, then powers of
its elements have the full `p`-divisibility of the corresponding factorials.
For `p` in the Jacobson radical the prime-to-`p` factors are units. This gives
a criterion for containment in the largest divided power ideal of a crystalline prism.
-/

public section

namespace TauCeti

open scoped Nat

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] {I : Ideal A}

/-- The `p`-part of the factorial divides the power if one can repeatedly divide
the `p`-th power by `p` within the ideal. Regularity of `p` is not required. -/
theorem pow_multiplicity_factorial_dvd_of_pow_mem
    (hI : ∀ x ∈ I, ∃ y ∈ I, x ^ p = (p : A) * y) (n : ℕ) {x : A} (hx : x ∈ I) :
    (p : A) ^ multiplicity p (n !) ∣ x ^ n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨y, hy, hxy⟩ := hI x hx
    have h := ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.out.one_lt) hy
    have hv : multiplicity p (n !) = n / p + multiplicity p ((n / p)!) := by
      rw [← multiplicity_mul_div_factorial n, multiplicity_factorial_mul, add_comm]
    rw [hv, pow_add]
    apply dvd_trans _ (pow_dvd_pow x (Nat.mul_div_le n p))
    rw [pow_mul, hxy, mul_pow]
    exact mul_dvd_mul_left _ h

/-- If `p` belongs to the Jacobson radical, a divided `p`-power operation with
values in the ideal suffices for factorial divisibility in every degree. -/
theorem le_factorialDvdPowIdeal_of_pow_mem
    (h : (p : A) ∈ Ring.jacobson A)
    (hI : ∀ x ∈ I, ∃ y ∈ I, x ^ p = (p : A) * y) :
    I ≤ factorialDvdPowIdeal A := by
  intro x hx
  refine mem_factorialDvdPowIdeal.mpr fun n ↦ ?_
  have hu := Ring.isUnit_natCast_of_coprime_of_mem_jacobson h
    (Nat.coprime_ordCompl hp.out (Nat.factorial_ne_zero n))
  rw [← Nat.ordProj_mul_ordCompl_eq_self (n !) p, Nat.cast_mul, hu.mul_right_dvd,
    Nat.cast_pow, Nat.factorization_def _ hp.out]
  exact pow_multiplicity_factorial_dvd_of_pow_mem hI n hx

end TauCeti
