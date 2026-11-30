/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Algebra.Hom

/-!
# Algebra homomorphisms of local algebras

Over any commutative ring `k`, whenever a `k`-algebra `S` admits a `k`-algebra augmentation
`S →ₐ[k] k`, every `k`-algebra homomorphism `R →ₐ[k] S` out of a commutative local `k`-algebra `R`
automatically reflects units (`AlgHom.isLocalHom_of_augmentation`). When `k` is a field, any local
`k`-algebra `R` (not assumed commutative) admits at most one `k`-algebra homomorphism `R →ₐ[k] k`
(`AlgHom.subsingleton_of_isLocalRing`).

In the commutative case over a commutative ring `k`, whenever `R` admits a `k`-algebra
augmentation `R →ₐ[k] k`, `algebraMap k (ResidueField R)` is surjective
(`AlgHom.surjective_algebraMap_residueField`).

For adic congruences and uniqueness of `k`-algebra homomorphisms into adically separated targets,
see `TauCeti.RingTheory.AdicCompletion.Uniqueness`.

## Main results

* `AlgHom.isLocalHom_of_augmentation`: any `φ : R →ₐ[k] S` from a commutative local `k`-algebra
  into a `k`-algebra admitting `S →ₐ[k] k` reflects units.
* `AlgHom.subsingleton_of_isLocalRing`: `R →ₐ[k] k` is a subsingleton for a local `k`-algebra `R`
  over a field `k`.
* `AlgHom.surjective_algebraMap_residueField`: if a commutative local `k`-algebra `R` over a
  commutative ring `k` admits `R →ₐ[k] k`, then `algebraMap k (ResidueField R)` is surjective.

## References

* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Grundlehren der mathematischen
  Wissenschaften 265, Springer, 1984, Chapter 1, §1.
-/

public section

namespace AlgHom

section Augmentation

/-- Over a field `k`, a local `k`-algebra `R` (not assumed commutative) admits at most one
`k`-algebra homomorphism `R →ₐ[k] k`. -/
instance subsingleton_of_isLocalRing {k R : Type*} [Field k] [Ring R] [IsLocalRing R]
    [Algebra k R] : Subsingleton (R →ₐ[k] k) where
  allEq φ ψ := ext fun r ↦ by
    by_contra hne
    have hsum : IsUnit ((algebraMap k R (φ r) - r) + (r - algebraMap k R (ψ r))) := by
      rw [sub_add_sub_cancel, ← map_sub]
      exact (IsUnit.mk0 _ (sub_ne_zero.mpr hne)).map (algebraMap k R)
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with hu | hu
    · exact not_isUnit_zero (by simpa [φ.commutes] using hu.map φ : IsUnit (0 : k))
    · exact not_isUnit_zero (by simpa [ψ.commutes] using hu.map ψ : IsUnit (0 : k))

/-- Over a commutative ring `k`, any `k`-algebra homomorphism `R →ₐ[k] S` out of a commutative
local `k`-algebra `R` into a `k`-algebra `S` admitting a `k`-algebra augmentation `S →ₐ[k] k`
reflects units. -/
theorem isLocalHom_of_augmentation {k R S : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [Semiring S] [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S) (εS : S →ₐ[k] k) :
    IsLocalHom φ := by
  have : Nontrivial k := (algebraMap k R).domain_nontrivial
  have : IsLocalHom (εS.toRingHom.comp φ.toRingHom) :=
    IsLocalHom.of_surjective _ (εS.comp φ).surjective_to_ring
  exact ⟨(isLocalHom_of_comp φ.toRingHom εS.toRingHom).map_nonunit⟩

/-- If a commutative local `k`-algebra `R` over a commutative ring `k` admits a `k`-algebra
augmentation `R →ₐ[k] k`, then `k` surjects onto `ResidueField R`. -/
theorem surjective_algebraMap_residueField {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [Algebra k R] (ε : R →ₐ[k] k) :
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField R)) := by
  have : Nontrivial k := (algebraMap k R).domain_nontrivial
  intro a; obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a; refine ⟨ε r, ?_⟩
  rw [IsScalarTower.algebraMap_apply k R (IsLocalRing.ResidueField R),
    IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub]
  by_contra hne
  have hu := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hne).map ε
  simp [ε.commutes] at hu

end Augmentation

end AlgHom
