/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Refining localizations away from an element using residue fields

Given a prime ideal `p` of a commutative ring `A`, an `A`-algebra homomorphism
`φ : Localization.Away a →ₐ[A] p.ResidueField`, and finitely many elements of
`Localization.Away a` whose images in `p.ResidueField` are nonzero, we can refine the
localization to `Localization.Away a'` for some `a' ∉ p` so that all of those elements
simultaneously become units.

## Main results

* `Localization.Away.exists_algHom_isUnit_of_residueField_ne_zero`: refines `Localization.Away a`
  to `Localization.Away a'` (`a' ∉ p`) so that finitely many elements nonzero in `p.ResidueField`
  become units.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`
(the localization-refinement step of `exists_cover_point_near_prime`).
-/

public section

namespace Localization.Away

/-- Given a prime ideal `p` of `A`, an `A`-algebra map
`φ : Localization.Away a →ₐ[A] p.ResidueField`, and finitely many elements
`y σ : Localization.Away a` whose images under `φ` are nonzero, there exist `a' ∉ p` and an
`A`-algebra map `ψ : Localization.Away a →ₐ[A] Localization.Away a'` under which every `y σ`
becomes a unit. -/
theorem exists_algHom_isUnit_of_residueField_ne_zero {A G : Type*} [CommRing A] [Finite G]
    (p : Ideal A) [p.IsPrime] {a : A} (φ : Localization.Away a →ₐ[A] p.ResidueField)
    (y : G → Localization.Away a) (hy : ∀ σ : G, φ (y σ) ≠ 0) :
    ∃ a' ∉ p, ∃ ψ : Localization.Away a →ₐ[A] Localization.Away a',
      ∀ σ : G, IsUnit (ψ (y σ)) := by
  have := Fintype.ofFinite G
  have ha : a ∉ p := fun h ↦
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map φ).ne_zero
      (by rw [φ.commutes]; exact Ideal.algebraMap_residueField_eq_zero.mpr h)
  have h_num (σ : G) : ∃ r ∉ p, ∃ s : Submonoid.powers a,
      y σ * algebraMap A (Localization.Away a) s = algebraMap A _ r := by
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (.powers a) (y σ)
    refine ⟨r, fun hr ↦ ?_, s, hrs⟩
    have h_zero : φ (y σ) * φ (algebraMap A _ s) = 0 := by
      rw [← map_mul, hrs, φ.commutes]
      exact Ideal.algebraMap_residueField_eq_zero.mpr hr
    exact hy σ ((mul_eq_zero.mp h_zero).resolve_right
      ((IsLocalization.map_units (Localization.Away a) s).map φ).ne_zero)
  choose r hr s hs using h_num
  let a' : A := a * ∏ σ : G, r σ
  have h_unit_a' := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a') a'
  rw [map_mul, map_prod, IsUnit.mul_iff, IsUnit.prod_univ_iff] at h_unit_a'
  let ψ : Localization.Away a →ₐ[A] Localization.Away a' :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId A (Localization.Away a')) a h_unit_a'.1
  refine ⟨a', p.primeCompl.mul_mem ha (p.primeCompl.prod_mem fun σ _ ↦ hr σ), ψ, fun σ ↦ ?_⟩
  have h_eq : ψ (y σ) * algebraMap A (Localization.Away a') (s σ) = algebraMap A _ (r σ) := by
    simpa [map_mul, ψ.commutes] using congrArg ψ (hs σ)
  exact isUnit_of_mul_isUnit_left (h_eq.symm ▸ h_unit_a'.2 σ)

end Localization.Away
