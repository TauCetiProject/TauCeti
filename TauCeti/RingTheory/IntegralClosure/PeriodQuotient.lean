/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Constant units in a cyclic quotient of an algebra

For an integrally closed inclusion of rings, a unit with a positive power in the image of the
unit map already belongs to that image. This gives an exact criterion for injectivity of the
unit map after taking the quotient by the powers of a period.
-/

public section

namespace IsIntegrallyClosedIn

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsIntegrallyClosedIn R S]

/-- A unit whose positive power comes from a unit of an integrally closed subring already
comes from a unit of that subring. -/
theorem unit_mem_range_of_pow_mem_range {q : Sˣ} {n : ℕ} (hn : n ≠ 0)
    (hq : q ^ n ∈ (Units.map (algebraMap R S : R →* S)).range) :
    q ∈ (Units.map (algebraMap R S : R →* S)).range := by
  obtain ⟨u, hu⟩ := hq
  have he : algebraMap R S (u : R) = (q : S) ^ n := congrArg Units.val hu
  obtain ⟨r, hr⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (Nat.pos_of_ne_zero hn) (he ▸ isIntegral_algebraMap)
  have hrn : r ^ n = (u : R) := (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn R S›).1
    (by rw [map_pow, hr, he])
  have hru : IsUnit r := (isUnit_pow_iff hn).mp (hrn ▸ u.isUnit)
  exact ⟨hru.unit, Units.ext (by simpa using hr)⟩

/-- Quotienting by the powers of a period preserves distinct constant units exactly when the
period is trivial or is not a constant unit. -/
theorem injective_mk_comp_units_map_iff (q : Sˣ) :
    Function.Injective ((QuotientGroup.mk' (Subgroup.zpowers q)).comp
      (Units.map (algebraMap R S : R →* S))) ↔
      q = 1 ∨ q ∉ (Units.map (algebraMap R S : R →* S)).range := by
  let f := Units.map (algebraMap R S : R →* S)
  -- The local name abbreviates the unit map in both the quotient and its range.
  change Function.Injective ((QuotientGroup.mk' (Subgroup.zpowers q)).comp f) ↔ q = 1 ∨ q ∉ f.range
  have fi : Function.Injective f := Units.map_injective
    (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn R S›).1
  constructor
  · intro hi
    by_contra! h
    obtain ⟨u, rfl⟩ := h.2
    have h1 : (QuotientGroup.mk' (Subgroup.zpowers (f u))).comp f u = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    exact h.1 (by rw [(injective_iff_map_eq_one _).mp hi u h1, map_one])
  · rintro (rfl | hq)
    · apply (injective_iff_map_eq_one _).mpr
      intro u hu
      have hu1 := (QuotientGroup.eq_one_iff _).mp hu
      obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hu1
      exact fi (by simpa only [one_zpow, map_one] using ha.symm)
    · apply (injective_iff_map_eq_one _).mpr
      intro u hu
      obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff _).mp hu)
      by_cases h : a = 0
      · subst a
        exact fi (by simpa only [zpow_zero, map_one] using ha.symm)
      · exfalso
        apply hq
        apply unit_mem_range_of_pow_mem_range (n := a.natAbs) (by simpa using h)
        have hr : q ^ a ∈ f.range := ⟨u, ha.symm⟩
        cases a with
        | ofNat n => exact hr
        | negSucc n => simpa [f] using f.range.inv_mem hr

end IsIntegrallyClosedIn
