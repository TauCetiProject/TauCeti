/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Extended
public import TauCeti.RingTheory.DedekindDomain.Factorization
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Multiplicities in extended fractional ideals

Extension of a fractional ideal multiplies its multiplicity at a prime by the ramification
index. This is the ideal-theoretic counterpart of the valuation formula for extension of
completions, and permits comparison of ideal extension with extension of finite ideles.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §8.
-/

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace FractionalIdeal

variable {R B K L : Type*} [CommRing R]
  [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra B L] [IsFractionRing B L]
  {hf : R⁰ ≤ Submonoid.comap (algebraMap R B) B⁰}

open Classical in
/-- The multiplicity of a prime in the extension of a prime ideal is its ramification
index, and is zero when the prime downstairs is not the prime below it. The domain `R` downstairs
need not be Dedekind. -/
theorem count_extended_prime [IsDomain R] (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) :
    count L w (extended L hf (v.asIdeal : FractionalIdeal R⁰ K)) =
      if v = w.under R then (w.asIdeal.ramificationIdx R : ℤ) else 0 := by
  classical
  have hinj : Function.Injective (algebraMap R B) :=
    (injective_iff_map_eq_zero _).2 fun x hx ↦ by
      by_contra hx0
      exact nonZeroDivisors.ne_zero (hf (mem_nonZeroDivisors_of_ne_zero hx0)) hx
  -- `v` is maximal: it lies under a nonzero prime of `B`, and `B` has dimension one.
  have hvmax : v.asIdeal.IsMaximal := by
    obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B)
      v.asIdeal (by simp [(RingHom.injective_iff_ker_eq_bot _).1 hinj])
    have hQ0 : Q ≠ ⊥ := fun h ↦ v.ne_bot <| by
      rw [← hQv, h]
      exact Ideal.comap_bot_of_injective _ hinj
    have : Q.IsMaximal := hQ.isMaximal hQ0
    exact hQv ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) Q
  have hmap : v.asIdeal.map (algebraMap R B) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    exact fun h ↦ nonZeroDivisors.ne_zero (hf (mem_nonZeroDivisors_of_ne_zero hx0))
      ((Submodule.eq_bot_iff _).1 h _ (Ideal.mem_map_of_mem _ hx))
  rw [extended_coeIdeal_eq_map, count_coeIdeal L w hmap,
    Ideal.count_associates_factors_eq hmap w.isPrime w.ne_bot]
  split_ifs with h
  · have : w.asIdeal.LiesOver v.asIdeal :=
      ⟨by rw [h, HeightOneSpectrum.under_asIdeal, Ideal.under_def]⟩
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count v.asIdeal w.asIdeal
      hmap]
  · have hn : ¬ v.asIdeal.map (algebraMap R B) ≤ w.asIdeal := by
      intro hv
      have hle : v.asIdeal ≤ (w.under R).asIdeal := by
        simpa only [HeightOneSpectrum.under_asIdeal, Ideal.under_def] using
          (Ideal.map_le_iff_le_comap.mp hv)
      exact h (HeightOneSpectrum.asIdeal_injective
        (hvmax.eq_of_le (w.under R).isPrime.ne_top hle))
    have hnot : w.asIdeal ∉ UniqueFactorizationMonoid.normalizedFactors
        (v.asIdeal.map (algebraMap R B)) := fun hmem ↦
      hn (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem))
    simp [Multiset.count_eq_zero.mpr hnot]

/-- **Extension multiplies prime multiplicities by the ramification index.** No Galois
hypothesis is needed, and the formula also holds for the zero fractional ideal. -/
@[simp]
theorem count_extended [IsDedekindDomain R] (I : FractionalIdeal R⁰ K) (w : HeightOneSpectrum B) :
    count L w (extended L hf I) =
      (w.asIdeal.ramificationIdx R : ℤ) * count K (w.under R) I := by
  classical
  rw [← extendedHom'_apply L hf]
  by_cases hI0 : I = 0
  · simp [hI0, count_zero]
  obtain ⟨I, rfl⟩ := isUnit_iff_ne_zero.mpr hI0
  let E := Units.map
    (extendedHom' L hf : FractionalIdeal R⁰ K →+* FractionalIdeal B⁰ L).toMonoidHom
  have hprime (v : HeightOneSpectrum R) (n : ℤ) :
      count L w (E (v.unitOfPrime K ^ n) : FractionalIdeal B⁰ L) =
        (w.asIdeal.ramificationIdx R : ℤ) *
          count K (w.under R) (v.unitOfPrime K ^ n : (FractionalIdeal R⁰ K)ˣ) := by
    simp only [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, HeightOneSpectrum.coe_unitOfPrime, count_zpow, E]
    rw [extendedHom'_apply, count_extended_prime, count_maximal]
    split_ifs with h <;> simp_all [mul_comm]
  have hI := finprod_unitOfPrime_zpow_count I
  have h : count L w (E (∏ᶠ v : HeightOneSpectrum R,
        v.unitOfPrime K ^ count K v (I : FractionalIdeal R⁰ K)) : FractionalIdeal B⁰ L) =
      (w.asIdeal.ramificationIdx R : ℤ) *
        count K (w.under R) (∏ᶠ v : HeightOneSpectrum R,
          v.unitOfPrime K ^ count K v (I : FractionalIdeal R⁰ K) : (FractionalIdeal R⁰ K)ˣ) := by
    apply finprod_induction (fun J : (FractionalIdeal R⁰ K)ˣ ↦
      count L w (E J : FractionalIdeal B⁰ L) =
        (w.asIdeal.ramificationIdx R : ℤ) *
          count K (w.under R) (J : FractionalIdeal R⁰ K))
    · simp [count_one]
    · intro a b ha hb
      simp only [map_mul, Units.val_mul, count_mul _ _ (Units.ne_zero _) (Units.ne_zero _), ha, hb]
      ring
    · intro v
      exact hprime v _
  rw [← hI] at h
  exact h

end FractionalIdeal
