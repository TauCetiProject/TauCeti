/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Localization.Defs
-- Proof-only: `IsLocalization.isDedekindDomain` and
-- `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`.
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Localization.Defs

/-!
# Nontrivial localizations of Dedekind domains

A localization `B` of a domain `A` at a submonoid `M` is either the zero ring (when `0 ∈ M`) or
inverts only non-zero-divisors (`TauCeti.IsLocalization.le_nonZeroDivisors_of_nontrivial`). In
the second case, if `A` is a Dedekind domain then so is `B` (Mathlib's
`IsLocalization.isDedekindDomain`, which takes the condition `M ≤ A⁰` and the domain `B`). The
statement here takes `Nontrivial B` instead.

At a prime `𝔭` of a Dedekind domain `A` with fraction field `K`, the localization `A_𝔭` is a
valuation ring: a field if `𝔭 = 0`, and a discrete valuation ring otherwise. Read inside `K`, every
`x ∈ K` is a quotient `a / s` of elements of `A` with `s ∉ 𝔭`, unless `x⁻¹` is such a quotient
with `a ∈ 𝔭`.

## Main results

* `TauCeti.IsLocalization.isDedekindDomain_of_nontrivial`: a nontrivial localization of a
  Dedekind domain is a Dedekind domain.
* `Ideal.exists_mul_eq_or_exists_mul_eq`: every element of the fraction field of a Dedekind
  domain lies in the localization at a prime `𝔭`, or has its inverse in `𝔭` times it.
-/

public section

namespace TauCeti.IsLocalization

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (M : Submonoid A) (B : Type*) [CommRing B]
  [Nontrivial B] [Algebra A B] [IsLocalization M B]

include M in
/-- A nontrivial localization of a Dedekind domain is a Dedekind domain. The zero ring, the
localization at a submonoid containing `0`, is not. -/
theorem isDedekindDomain_of_nontrivial : IsDedekindDomain B :=
  have hM := le_nonZeroDivisors_of_nontrivial M B
  have := _root_.IsLocalization.isDomain_of_le_nonZeroDivisors B hM
  _root_.IsLocalization.isDedekindDomain A hM B

end TauCeti.IsLocalization

namespace Ideal

/-- **Elements of the fraction field at a prime of a Dedekind domain.** Let `𝔭` be a prime of a
Dedekind domain `A` with fraction field `K`. Every `x ∈ K` either satisfies `x s = a` for some
`a, s ∈ A` with `s ∉ 𝔭`, that is `x ∈ A_𝔭`, or satisfies `x a = s` for some `a ∈ 𝔭` and
`s ∉ 𝔭`, that is `x⁻¹` lies in the maximal ideal of `A_𝔭`. This is the valuation ring property of
the localization `A_𝔭`. -/
theorem exists_mul_eq_or_exists_mul_eq {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (𝔭 : Ideal A) [𝔭.IsPrime] (x : K) :
    (∃ a s : A, s ∉ 𝔭 ∧ x * algebraMap A K s = algebraMap A K a) ∨
      ∃ a s : A, a ∈ 𝔭 ∧ s ∉ 𝔭 ∧ x * algebraMap A K a = algebraMap A K s := by
  by_cases hx : x = 0
  · exact .inl ⟨0, 1, 𝔭.primeCompl.one_mem, by simp [hx]⟩
  by_cases h𝔭 : 𝔭 = ⊥
  · obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    refine .inl ⟨a, s, fun h ↦ nonZeroDivisors.ne_zero hs (by simpa [h𝔭] using h), ?_⟩
    rw [div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs)]
  -- The localization at `𝔭`, as a subring of `K`, is a discrete valuation ring.
  let R := Localization.subalgebra.ofField K 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A h𝔭 R
  have hR (y : K) (hy : IsLocalization.IsInteger R y) :
      ∃ a s : A, s ∉ 𝔭 ∧ y = algebraMap A K a * (algebraMap A K s)⁻¹ := by
    obtain ⟨r, rfl⟩ := hy
    obtain ⟨a, s, hs, hr⟩ := r.property
    exact ⟨a, s, hs, hr⟩
  rcases ValuationRing.isInteger_or_isInteger R x with h | h
  · obtain ⟨a, s, hs, rfl⟩ := hR _ h
    exact .inl ⟨a, s, hs, by rw [inv_mul_cancel_right₀
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (𝔭.primeCompl_le_nonZeroDivisors hs))]⟩
  obtain ⟨a, s, hs, hxa⟩ := hR _ h
  have ha0 : algebraMap A K a ≠ 0 := by
    rintro h0
    rw [h0, zero_mul, inv_eq_zero] at hxa
    exact hx hxa
  have hxa' : x * algebraMap A K a = algebraMap A K s := by
    rw [← inv_inv x, hxa, mul_inv, inv_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  by_cases ha : a ∈ 𝔭
  · exact .inr ⟨a, s, ha, hs, hxa'⟩
  · exact .inl ⟨s, a, ha, hxa'⟩

end Ideal
