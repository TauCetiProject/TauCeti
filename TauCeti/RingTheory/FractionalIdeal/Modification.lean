/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.Module.Submodule.Modification.Glue
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Modifications of fractional ideals

Let `R` be a Dedekind domain with fraction field `K`. The nonzero fractional ideals of `R` are the
line bundles on `Spec R` with a trivialization of the generic fibre. Twisting by an integral power
of an ideal `I` is a modification along `I`. For a nonzero prime `v` these are all the
modifications: two fractional ideals are modifications of each other along `v` if and only if they
differ by an integral power of `v`.

For coprime ideals `I` and `J`, the twists `I ^ a * J ^ b * B`, `J ^ b * B` and `B` form a
modification in two steps, along `I` and then along `J`. The intermediate term is recovered from the
two ends by gluing. If `I` and `J` are different nonzero primes, then every modification in two
steps that ends at `B` has this form.

## Main statements

* `FractionalIdeal.isModificationAlong_zpow_mul`: twisting by a power of `I` is a modification along
  `I`.
* `FractionalIdeal.isModificationAlong_iff_exists_zpow`: the modifications along a nonzero prime
  `v` are the twists by powers of `v`.
* `FractionalIdeal.glue_zpow_mul_zpow_mul`: the intermediate term of a modification in two
  steps by twists along coprime ideals.
-/

public section

open scoped nonZeroDivisors
open IsDedekindDomain Submodule

namespace FractionalIdeal

variable {R : Type*} [CommRing R]

/-- Two fractional ideals are modifications of each other along `I` if and only if a power of `I`
multiplies each of them into the other. -/
theorem isModificationAlong_iff {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]
    {I : Ideal R} {A B : FractionalIdeal S P} :
    IsModificationAlong I (A : Submodule R P) (B : Submodule R P) ↔
      ∃ n : ℕ, (I : FractionalIdeal S P) ^ n * A ≤ B ∧ (I : FractionalIdeal S P) ^ n * B ≤ A := by
  simp only [isModificationAlong_def, ← coeIdeal_pow, ← coeToSubmodule_coeIdeal_mul,
    coeToSubmodule_le_coeToSubmodule]

variable [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a Dedekind domain, multiplying a fractional ideal by an integral power of an ideal `I` is a
modification along `I`. -/
theorem isModificationAlong_zpow_mul (I : Ideal R) (k : ℤ) (B : FractionalIdeal R⁰ K) :
    IsModificationAlong I ((I : FractionalIdeal R⁰ K) ^ k * B : FractionalIdeal R⁰ K)
      (B : Submodule R K) := by
  obtain rfl | hI := eq_or_ne I ⊥
  · exact isModificationAlong_bot
  have key (n : ℕ) (C : FractionalIdeal R⁰ K) : IsModificationAlong I
      ((I : FractionalIdeal R⁰ K) ^ n * C : FractionalIdeal R⁰ K) (C : Submodule R K) := by
    rw [← coeIdeal_pow, coeToSubmodule_coeIdeal_mul]
    exact .pow_smul_left I n _
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact zpow_natCast (I : FractionalIdeal R⁰ K) n ▸ key n B
  · have h := key n ((I : FractionalIdeal R⁰ K) ^ (-n : ℤ) * B)
    rw [zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero n (coeIdeal_ne_zero.2 hI))] at h
    rw [zpow_neg, zpow_natCast]
    exact h.symm

/-- Over a Dedekind domain, a fractional ideal is a modification of the fractional ideal `B` along
a nonzero prime `v` if and only if it is `v ^ k * B` for some integer `k`. -/
theorem isModificationAlong_iff_exists_zpow (v : HeightOneSpectrum R)
    {A B : FractionalIdeal R⁰ K} :
    IsModificationAlong v.asIdeal (A : Submodule R K) (B : Submodule R K) ↔
      ∃ k : ℤ, A = (v.asIdeal : FractionalIdeal R⁰ K) ^ k * B := by
  have hv : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  rw [isModificationAlong_iff]
  constructor
  · rintro ⟨n, hAB, hBA⟩
    obtain rfl | hB := eq_or_ne B 0
    · exact ⟨0, by simpa [hv] using hAB⟩
    obtain ⟨C, rfl⟩ : ∃ C, A = C * B := ⟨A * B⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hB, mul_one]⟩
    have hC : (v.asIdeal : FractionalIdeal R⁰ K) ^ n * C ≤ 1 := by
      simpa [mul_assoc, hB] using mul_le_mul_left hAB B⁻¹
    have hC' : (v.asIdeal : FractionalIdeal R⁰ K) ^ n ≤ C := by
      simpa [mul_assoc, hB] using mul_le_mul_left hBA B⁻¹
    obtain ⟨𝔞, h𝔞⟩ := le_one_iff_exists_coeIdeal.1 hC
    have hle : v.asIdeal ^ (n + n) ≤ 𝔞 := by
      rw [← coeIdeal_le_coeIdeal K, h𝔞, coeIdeal_pow, pow_add]
      exact mul_le_mul_right hC' _
    obtain ⟨k, -, hk⟩ := (dvd_prime_pow v.prime _).1 (Ideal.dvd_iff_le.2 hle)
    rw [associated_iff_eq.1 hk, coeIdeal_pow] at h𝔞
    refine ⟨k - n, congrArg (· * B) ?_⟩
    rw [zpow_natCast_sub_natCast₀ hv, h𝔞, mul_div_cancel_left₀ C (pow_ne_zero n hv)]
  · rintro ⟨k, rfl⟩
    exact isModificationAlong_iff.1 (isModificationAlong_zpow_mul v.asIdeal k B)

/-- For coprime ideals `I` and `J`, the intermediate term of a modification in two steps, along `I`
and then along `J`, between `I ^ a * J ^ b * B` and `B` is `J ^ b * B`. -/
theorem glue_zpow_mul_zpow_mul {I J : Ideal R} (hIJ : IsCoprime I J) (B : FractionalIdeal R⁰ K)
    (a b : ℤ) :
    glue I J ((I : FractionalIdeal R⁰ K) ^ a * ((J : FractionalIdeal R⁰ K) ^ b * B) :
        FractionalIdeal R⁰ K) (B : Submodule R K) =
      ((J : FractionalIdeal R⁰ K) ^ b * B : FractionalIdeal R⁰ K) :=
  glue_eq_of_isModificationAlong hIJ (isModificationAlong_zpow_mul I a _)
    (isModificationAlong_zpow_mul J b B)

end FractionalIdeal
