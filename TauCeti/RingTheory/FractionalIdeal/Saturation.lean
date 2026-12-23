/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import TauCeti.Algebra.Module.Submodule.Saturation

import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Fractional ideals at one prime

Let `R` be a Dedekind domain with fraction field `K`, let `I` be a nonzero fractional ideal, and let
`v` be a height-one prime of `R`. The saturation of `I` by the complement of `v` is the module
`I_v = {x : K | s x ∈ I for some s ∉ v}`, the fractional ideal of the local ring `R_v` that `I`
generates, seen as an `R`-submodule of `K`. It depends only on the multiplicity of `v` in `I`.

## Main results

* `FractionalIdeal.mem_saturation_primeCompl_iff`: `x ∈ I_v` exactly when the order of `x` at `v` is
  at least the multiplicity of `v` in `I`. This is the local form of
  `FractionalIdeal.mem_iff_forall_valuation_le_exp_neg_count`.
* `FractionalIdeal.count_le_iff_zpow_le_saturation`: the multiplicity of `v` in `I` is at most `a`
  exactly when `v ^ a` lies in `I_v`.
-/

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R) {I : FractionalIdeal R⁰ K}

/-- Division by `x` lowers the multiplicity of `v` in a fractional ideal by the order of `x`. -/
private theorem count_spanSingleton_inv_mul (hI : I ≠ 0) {x : K} (hx : x ≠ 0) :
    count K v (spanSingleton R⁰ x⁻¹ * I) = WithZero.log (v.valuation K x) + count K v I := by
  rw [count_mul K v (spanSingleton_ne_zero_iff.2 (inv_ne_zero hx)) hI,
    count_spanSingleton_eq_neg_log_valuation, map_inv₀, WithZero.log_inv, neg_neg]

/-- **Membership in a nonzero fractional ideal at one prime.** Some multiple `s • x` with `s ∉ v`
lies in `I` exactly when `x` has valuation at most `exp (-count K v I)` at `v`. -/
theorem mem_saturation_primeCompl_iff (hI : I ≠ 0) {x : K} :
    x ∈ Submodule.saturation v.asIdeal.primeCompl (I : Submodule R K) ↔
      v.valuation K x ≤ WithZero.exp (-count K v I) := by
  rw [Submodule.mem_saturation_iff]
  constructor
  · rintro ⟨s, hs, hsx⟩
    have hle := valuation_le_exp_neg_count_of_mem v hsx
    rwa [Algebra.smul_def, map_mul, v.valuation_of_algebraMap,
      (v.intValuation_eq_one_iff_mem_primeCompl s).2 hs, one_mul] at hle
  · intro hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨1, one_mem _, by simp⟩
    -- `s • x ∈ I` means `s ∈ x⁻¹ I`. Write `x⁻¹ I = d⁻¹ v ^ m B` with ideals and `v ∤ B`.
    have hx0' : spanSingleton R⁰ x⁻¹ ≠ 0 := spanSingleton_ne_zero_iff.2 (inv_ne_zero hx0)
    obtain ⟨d, A, hd, hA⟩ := exists_eq_spanSingleton_mul (spanSingleton R⁰ x⁻¹ * I)
    have hdK : algebraMap R K d ≠ 0 := by simpa using hd
    have hA0 : A ≠ 0 := by
      rintro rfl
      exact mul_ne_zero hx0' hI (by simpa using hA)
    obtain ⟨B, hB, hvB⟩ :=
      (FiniteMultiplicity.of_prime_left v.prime hA0).exists_eq_pow_mul_and_not_dvd
    obtain ⟨s, hsB, hsv⟩ := not_le_iff_exists_mem_notMem.1 (mt Ideal.dvd_iff_le.2 hvB)
    -- The count of `x⁻¹ I` is at most `0`, so `d ∈ v ^ m` and `s d ∈ v ^ m B`.
    have hdm : d ∈ v.asIdeal ^ multiplicity v.asIdeal A := by
      have hcount : WithZero.log (v.valuation K x) + count K v I =
          WithZero.log (v.intValuation d) + multiplicity v.asIdeal A := by
        rw [← count_spanSingleton_inv_mul v hI hx0, hA,
          count_spanSingleton_inv_mul v (coeIdeal_ne_zero.2 hA0) hdK, v.valuation_of_algebraMap,
          count_coeIdeal K v hA0, Ideal.count_associates_factors_eq_multiplicity]
      rw [← v.intValuation_le_pow_iff_mem]
      refine WithZero.le_exp_of_log_le ?_
      have hlog := (WithZero.log_le_iff_le_exp ((v.valuation K).ne_zero_iff.2 hx0)).2 hx
      linarith
    have hsd : algebraMap R K (s * d) ∈ (A : FractionalIdeal R⁰ K) := by
      refine mem_coeIdeal_of_mem _ ?_
      rw [hB, mul_comm]
      exact Ideal.mul_mem_mul hsB hdm
    have hmem : algebraMap R K s ∈ spanSingleton R⁰ x⁻¹ * I := by
      rw [hA, mem_singleton_mul]
      exact ⟨_, hsd, by rw [map_mul, mul_comm (algebraMap R K s), inv_mul_cancel_left₀ hdK]⟩
    obtain ⟨y, hy, hsy⟩ := mem_singleton_mul.1 hmem
    exact ⟨s, hsv, by rwa [Algebra.smul_def, hsy, mul_right_comm, inv_mul_cancel₀ hx0, one_mul]⟩

/-- The multiplicity of `v` in a nonzero fractional ideal `I` is at most `a` exactly when every
element of `v ^ a` has a multiple `s • x ∈ I` with `s ∉ v`. -/
theorem count_le_iff_zpow_le_saturation (hI : I ≠ 0) {a : ℤ} :
    count K v I ≤ a ↔ (((v.asIdeal : FractionalIdeal R⁰ K) ^ a : FractionalIdeal R⁰ K) :
      Submodule R K) ≤ Submodule.saturation v.asIdeal.primeCompl (I : Submodule R K) := by
  constructor
  · intro ha x hx
    refine (mem_saturation_primeCompl_iff v hI).2
      ((valuation_le_exp_neg_count_of_mem v hx).trans ?_)
    rwa [count_zpow_self, WithZero.exp_le_exp, neg_le_neg_iff]
  · intro h
    -- An element of order exactly `a` at `v` has a multiple in `v ^ a` of the same order.
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
    have hx : v.valuation K (π ^ a) = WithZero.exp (-a) := by
      rw [map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_neg, zsmul_one, Int.cast_id]
    have hva : (v.asIdeal : FractionalIdeal R⁰ K) ^ a ≠ 0 :=
      zpow_ne_zero _ (coeIdeal_ne_zero.2 v.ne_bot)
    have hmem := (mem_saturation_primeCompl_iff v hva (x := π ^ a)).2
      (by rw [hx, count_zpow_self])
    have hmem' := (Submodule.saturation _).closure_min h
      (Submodule.isClosed_saturation_iff.2 fun s hs y hy ↦
        Submodule.mem_saturation_of_smul_mem dvd_rfl hs hy) hmem
    have hle := (mem_saturation_primeCompl_iff v hI).1 hmem'
    rwa [hx, WithZero.exp_le_exp, neg_le_neg_iff] at hle

end FractionalIdeal
