/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.OrderOfVanishing.Basic

/-!
# Factorization of principal ideals by orders of vanishing

In a unique factorization domain, the orders of a nonzero element at height-one primes
determine the factorization of its principal ideal. The orders are finite and only finitely
many are nonzero, even when the ring is not noetherian.
-/

public section

namespace TauCeti

variable {A : Type*} [CommRing A]

/-- A nonzero principal ideal in a unique factorization domain is a product of prime powers.
The exponent at each height-one prime is the order of vanishing of the generator in the
local ring, and all other exponents are zero. -/
theorem exists_finsupp_ord_prod_eq_span_singleton [UniqueFactorizationMonoid A]
    {f : A} (hf : f ≠ 0) :
    ∃ d : PrimeSpectrum A →₀ ℕ, (∀ 𝔭, (if 𝔭.asIdeal.height = 1 then
      Ring.ord (Localization.AtPrime 𝔭.asIdeal) (algebraMap A _ f) else 0) = (d 𝔭 : ℕ∞)) ∧
      d.prod (fun 𝔭 n ↦ 𝔭.asIdeal ^ n) = Ideal.span {f} := by
  -- Keep the orders in ℕ∞ so addition does not truncate an infinite length.
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ u hu =>
    refine ⟨0, fun 𝔭 ↦ ?_, by simp [Ideal.span_singleton_eq_top.mpr hu]⟩
    simp [Ring.ord_of_isUnit (hu.map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)))]
  | h₃ a p ha hp ih =>
    obtain ⟨d, hd, hprod⟩ := ih ha
    have : IsDomain A := (isDomain_iff_cancelMulZero_and_nontrivial A).mpr
      ⟨inferInstance, nontrivial_of_ne a 0 ha⟩
    have hp₀ := mem_nonZeroDivisors_of_ne_zero hp.ne_zero
    have := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    let P : PrimeSpectrum A := ⟨Ideal.span {p}, inferInstance⟩
    have hP : P.asIdeal = Ideal.span {p} := rfl
    have ht : P.asIdeal.height = 1 := by
      simpa only [hP] using Ideal.height_span_singleton_eq_one_of_prime hp
    refine ⟨Finsupp.single P 1 + d, fun 𝔭 ↦ ?_, ?_⟩
    · rw [add_apply, Nat.cast_add, ← hd]
      by_cases he : 𝔭 = P
      · subst 𝔭
        simp only [ite_eq_left ht, Finsupp.single_eq_same, Nat.cast_one, map_mul]
        rw [Ring.ord_mul' _ (Submonoid.mem_comap.mp
          (IsLocalization.nonZeroDivisors_le_comap P.asIdeal.primeCompl
            (Localization.AtPrime P.asIdeal) hp₀))]
        -- The prime factor generates the maximal ideal at P.
        refine congrArg (· + _) ?_
        rw [Ring.ord_algebraMap_eq_length_localizedModule_quotient P.asIdeal.primeCompl,
          ← hP, Ideal.length_localizedModule_quotient_eq_one]
      rw [Finsupp.single_eq_of_ne he, Nat.cast_zero, zero_add]
      split_ifs with h𝔭
      · have hnot : p ∉ 𝔭.asIdeal := fun h ↦
          he (PrimeSpectrum.ext ((Ideal.eq_span_singleton_of_height_eq_one h𝔭 h hp).trans hP.symm))
        rw [map_mul, Ring.ord_mul_of_isUnit_left
          ((IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔭.asIdeal p).mpr
            (Ideal.mem_primeCompl_iff.mpr hnot))]
      · rfl
    · rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ ↦ pow_add _,
        Finsupp.prod_single_index (by simp), pow_one, hprod, hP]
      exact Ideal.span_singleton_mul_span_singleton p a

end TauCeti
