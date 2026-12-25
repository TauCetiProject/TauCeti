/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

/-!
# Linear congruences modulo the powers of a prime in a Bézout domain

If a prime `q` divides `S` at most as often as it divides `l`, then the congruence
`i * S + l ≡ 0` has a solution modulo every power of `q`. This solves the coset congruence in
`Int.eq_two_and_dvd_of_forall_not_dvd`.

## Main results

* `Prime.exists_pow_dvd_mul_add`: for a prime `q` with `q ^ (j + 1) ∤ S` and `q ^ j ∣ l`, every
  power of `q` divides `i * S + l` for some `i`.
-/

public section

/-- **A linear congruence modulo the powers of a prime.** If a prime `q` of a Bézout domain divides
`S` at most `j` times, and `q ^ j` divides `l`, then the congruence `i * S + l ≡ 0` has a solution
`i` modulo every power of `q`. -/
theorem Prime.exists_pow_dvd_mul_add {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    {q S l : R} {j : ℕ} (hq : Prime q) (hS : ¬ q ^ (j + 1) ∣ S) (hl : q ^ j ∣ l) (m : ℕ) :
    ∃ i, q ^ m ∣ i * S + l := by
  have hfin : FiniteMultiplicity q S := ⟨j, hS⟩
  obtain ⟨u, hu, hqu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨v, rfl⟩ :=
    (pow_dvd_pow q (Nat.lt_succ_iff.mp (hfin.multiplicity_lt_iff_not_dvd.mpr hS))).trans hl
  obtain ⟨a, b, hab⟩ : IsCoprime (q ^ m) u := (hq.coprime_iff_not_dvd.mpr hqu).pow_left
  exact ⟨-(b * v), a * q ^ multiplicity q S * v,
    by linear_combination (-(b * v)) * hu - q ^ multiplicity q S * v * hab⟩
