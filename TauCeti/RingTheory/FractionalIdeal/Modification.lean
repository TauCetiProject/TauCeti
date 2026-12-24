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
line bundles on `Spec R` with a trivialization of the generic fibre. For a nonzero prime `v`, two of
them are modifications of each other along `v` if and only if they differ by an integral power of
`v`.

Hence, for two different primes `v` and `w`, a modification in two steps along `v` and then `w` that
ends at `B` consists of `v ^ a * w ^ b * B`, `w ^ b * B` and `B` for some integers `a` and `b`. The
intermediate term is recovered from the two ends by gluing.

## Main statements

* `FractionalIdeal.isModificationAlong_iff_exists_zpow`: the modifications along `v` are the twists
  by powers of `v`.
* `FractionalIdeal.glue_zpow_mul_zpow_mul`: the intermediate term of a modification in two steps.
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
    have hle (l : ℤ) (hl : 0 ≤ l) : (v.asIdeal : FractionalIdeal R⁰ K) ^ l * B ≤ B := by
      lift l to ℕ using hl
      rw [zpow_natCast, ← coeIdeal_pow]
      exact mul_le_of_le_one_left' coeIdeal_le_one
    refine ⟨k.natAbs, ?_, ?_⟩
    · rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ hv]
      exact hle _ (by omega)
    · calc
        (v.asIdeal : FractionalIdeal R⁰ K) ^ k.natAbs * B =
            (v.asIdeal : FractionalIdeal R⁰ K) ^ k *
              ((v.asIdeal : FractionalIdeal R⁰ K) ^ (k.natAbs - k : ℤ) * B) := by
          rw [← mul_assoc, ← zpow_add₀ hv, add_sub_cancel, zpow_natCast]
        _ ≤ (v.asIdeal : FractionalIdeal R⁰ K) ^ k * B := mul_le_mul_right (hle _ (by omega)) _

/-- The intermediate term of a modification in two steps, along `v` and then along `w`, between
`v ^ a * w ^ b * B` and `B` is `w ^ b * B`. -/
theorem glue_zpow_mul_zpow_mul {v w : HeightOneSpectrum R} (hvw : v ≠ w)
    (B : FractionalIdeal R⁰ K) (a b : ℤ) :
    glue v.asIdeal w.asIdeal
      ((v.asIdeal : FractionalIdeal R⁰ K) ^ a * ((w.asIdeal : FractionalIdeal R⁰ K) ^ b * B) :
        FractionalIdeal R⁰ K) (B : Submodule R K) =
      ((w.asIdeal : FractionalIdeal R⁰ K) ^ b * B : FractionalIdeal R⁰ K) := by
  refine glue_eq_of_isModificationAlong ?_
    ((isModificationAlong_iff_exists_zpow v).2 ⟨a, rfl⟩)
    ((isModificationAlong_iff_exists_zpow w).2 ⟨b, rfl⟩)
  exact v.asIdeal.isCoprime_iff_sup_eq.2 <|
    v.isMaximal.coprime_of_ne w.isMaximal fun h ↦ hvw (HeightOneSpectrum.ext h)

end FractionalIdeal
