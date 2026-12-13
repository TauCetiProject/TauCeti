/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Coprime splittings of non-primary elements in principal ideal domains

In a principal ideal domain `R`, every nonzero non-unit `a : R` is either associated to a positive
power of an irreducible element, or factors as a product `a = b * c` of two coprime non-units
(`PrincipalIdealRing.exists_associated_pow_or_exists_isCoprime_mul`). Conversely, an element
associated to a positive prime power admits no nontrivial coprime factorization, giving the
equivalence `PrincipalIdealRing.not_exists_isCoprime_mul_iff_exists_associated_pow`. In particular,
a nonzero non-unit that is neither irreducible nor associated to a proper power of an irreducible
splits into two coprime non-units
(`PrincipalIdealRing.exists_isCoprime_mul_of_not_irreducible_of_not_associated_pow`).

This is the algebraic reduction used to split reducible non-power characteristic polynomials over
a field (and more generally non-primary elements of any PID) into coprime factors.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean`:
`New.exists_isCoprime_mul_of_not_irreducible`, generalized from `F[X]` to arbitrary principal
ideal domains and extended to the full prime-power characterization.
-/

public section

namespace PrincipalIdealRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Every nonzero non-unit in a PID is either associated to a positive power of an irreducible
element, or factors as a product of two coprime non-units. -/
theorem exists_associated_pow_or_exists_isCoprime_mul {a : R} (ha0 : a ≠ 0) (ha : ¬IsUnit a) :
    (∃ (p : R) (j : ℕ), Irreducible p ∧ 0 < j ∧ Associated a (p ^ j)) ∨
      ∃ b c : R, IsCoprime b c ∧ ¬IsUnit b ∧ ¬IsUnit c ∧ a = b * c := by
  obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
  obtain ⟨i, c, hndvd, rfl⟩ := WfDvdMonoid.max_power_factor ha0 hp
  have hi : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hndvd (by simpa [h0] using hpa)
  by_cases hc : IsUnit c
  · left
    exact ⟨p, i, hp, hi, associated_mul_unit_left (p ^ i) c hc⟩
  · right
    exact ⟨p ^ i, c, (hp.coprime_iff_not_dvd.2 hndvd).pow_left,
      mt (isUnit_pow_iff hi.ne').1 hp.not_isUnit, hc, rfl⟩

/-- A nonzero non-unit in a PID fails to split as a product of two coprime non-units if and only if
it is associated to a positive power of an irreducible element. -/
theorem not_exists_isCoprime_mul_iff_exists_associated_pow {a : R} (ha0 : a ≠ 0) (ha : ¬IsUnit a) :
    (¬∃ b c : R, IsCoprime b c ∧ ¬IsUnit b ∧ ¬IsUnit c ∧ a = b * c) ↔
      ∃ (p : R) (j : ℕ), Irreducible p ∧ 0 < j ∧ Associated a (p ^ j) := by
  refine ⟨fun h ↦ (exists_associated_pow_or_exists_isCoprime_mul ha0 ha).resolve_right h, ?_⟩
  rintro ⟨p, j, hp, hj, u, hu⟩ ⟨b, c, hcop, hb, hc, rfl⟩
  have hpb_or_c : p ∣ b ∨ p ∣ c := by
    have hpa : p ∣ b * c := (dvd_pow_self p hj.ne').trans
      ⟨(u⁻¹ : Rˣ), by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_or_dvd hpa
  have hnot_both : ¬(p ∣ b ∧ p ∣ c) := fun ⟨hpb, hpc⟩ ↦
    hp.not_isUnit (hcop.isUnit_of_dvd' hpb hpc)
  rcases hpb_or_c with hpb | hpc
  · have hndvd : ¬p ∣ c := fun hpc ↦ hnot_both ⟨hpb, hpc⟩
    have hc_dvd : c ∣ p ^ j := ⟨(u : Rˣ) * b, by rw [← hu]; ring⟩
    exact hc ((hp.coprime_iff_not_dvd.2 hndvd).symm.pow_right.isUnit_of_dvd' dvd_rfl hc_dvd)
  · have hndvd : ¬p ∣ b := fun hpb ↦ hnot_both ⟨hpb, hpc⟩
    have hb_dvd : b ∣ p ^ j := ⟨(u : Rˣ) * c, by rw [← hu]; ring⟩
    exact hb ((hp.coprime_iff_not_dvd.2 hndvd).symm.pow_right.isUnit_of_dvd' dvd_rfl hb_dvd)

/-- A nonzero non-unit in a PID that is neither irreducible nor associated to a proper power of an
irreducible element factors as a product of two coprime non-units. -/
theorem exists_isCoprime_mul_of_not_irreducible_of_not_associated_pow {a : R} (ha0 : a ≠ 0)
    (ha : ¬IsUnit a) (hred : ¬Irreducible a)
    (hpow : ∀ (p : R) (j : ℕ), Irreducible p → 1 < j → ¬Associated a (p ^ j)) :
    ∃ b c : R, IsCoprime b c ∧ ¬IsUnit b ∧ ¬IsUnit c ∧ a = b * c := by
  refine (exists_associated_pow_or_exists_isCoprime_mul ha0 ha).resolve_left ?_
  rintro ⟨p, j, hp, hj, hassoc⟩
  obtain rfl | hj_gt : j = 1 ∨ 1 < j := by omega
  · rw [pow_one] at hassoc
    exact hred (hassoc.symm.irreducible hp)
  · exact hpow p j hp hj_gt hassoc

end PrincipalIdealRing
