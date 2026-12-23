/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.Ideal.SemilinearMap

/-!
# Reduction of semilinear maps modulo the maximal ideal

For a module `M` over a local ring `R` with maximal ideal `𝔪`, the quotient `M / 𝔪 M` is a vector
space over the residue field of `R`, finite-dimensional if `M` is finite. Mathlib has this module
structure over `R ⧸ 𝔪`; here it is recorded for `IsLocalRing.ResidueField R`.

Let `φ : R → S` be a homomorphism of local rings which induces `τ` on the residue fields, and let
`f : M → N` be a `φ`-semilinear map. Then `f` induces a `τ`-semilinear map `M / 𝔪 M → N / 𝔪 N`
(`LinearMap.mapResidueField`). The map `τ` is a parameter, so that it can be given in a convenient
form. If `φ` lifts a power of the Frobenius endomorphism of the residue field, for instance, then
the reduction of `f` is a Frobenius-semilinear map, to which Lang's lemma applies.

## Main declarations

* `IsLocalRing.ResidueField.residue_smul_quotient`: the residue class of `c` acts on `M / 𝔪 M` as
  `c` does.
* `IsLocalRing.map_maximalIdeal_le_of_residue_eq`: a homomorphism which induces a map of residue
  fields maps the maximal ideal into the maximal ideal.
* `LinearMap.mapResidueField`: the reduction of a semilinear map.
* `LinearMap.semiconj_mkQ_mapResidueField`: the quotient map `M → M / 𝔪 M` intertwines a semilinear
  endomorphism with its reduction.
-/

public section

open IsLocalRing

namespace IsLocalRing

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

namespace ResidueField

/-- The residue field of `R` acts on `M / 𝔪 M`. -/
noncomputable instance moduleQuotient :
    Module (ResidueField R) (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)) :=
  inferInstanceAs (Module (R ⧸ maximalIdeal R) (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)))

/-- The action of the residue field on `M / 𝔪 M` is compatible with the action of `R`. -/
instance isScalarTower_quotient :
    IsScalarTower R (ResidueField R) (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)) :=
  (Module.isTorsionBySet_quotient_ideal_smul M (maximalIdeal R)).isScalarTower

/-- If `M` is a finite `R`-module, then `M / 𝔪 M` is finite over the residue field. -/
instance finite_quotient [Module.Finite R M] :
    Module.Finite (ResidueField R) (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)) :=
  .of_restrictScalars_finite R _ _

/-- The residue class of `c` acts on `M / 𝔪 M` as `c` does. -/
@[simp]
theorem residue_smul_quotient (c : R) (y : M ⧸ (maximalIdeal R • ⊤ : Submodule R M)) :
    residue R c • y = c • y :=
  algebraMap_smul (ResidueField R) c y

end ResidueField

/-- A homomorphism of local rings which induces a map of the residue fields maps the maximal ideal
into the maximal ideal. -/
theorem map_maximalIdeal_le_of_residue_eq {S : Type*} [CommRing S] [IsLocalRing S] {φ : R →+* S}
    {τ : ResidueField R →+* ResidueField S} (hφ : ∀ x, residue S (φ x) = τ (residue R x)) :
    (maximalIdeal R).map φ ≤ maximalIdeal S :=
  Ideal.map_le_iff_le_comap.2 fun x hx => by
    rw [Ideal.mem_comap, ← residue_eq_zero_iff, hφ, (residue_eq_zero_iff x).2 hx, map_zero]

end IsLocalRing

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {φ : R →+* S}
  {τ : ResidueField R →+* ResidueField S}

/-- The reduction `M / 𝔪 M → N / 𝔪 N` of a semilinear map `f : M → N` along a homomorphism `φ` of
local rings. It is semilinear along the homomorphism `τ` of residue fields induced by `φ`. -/
def mapResidueField (f : M →ₛₗ[φ] N) (hφ : ∀ x, residue S (φ x) = τ (residue R x)) :
    (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)) →ₛₗ[τ]
      (N ⧸ (maximalIdeal S • ⊤ : Submodule S N)) where
  __ := Submodule.mapQ _ _ f
    (Submodule.smul_top_le_comap_smul_topₛₗ (map_maximalIdeal_le_of_residue_eq hφ) f)
  map_smul' c y := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    simp [← hφ]

/-- The reduction of `f` sends the class of `x` to the class of `f x`. -/
@[simp]
theorem mapResidueField_mk (f : M →ₛₗ[φ] N) (hφ : ∀ x, residue S (φ x) = τ (residue R x)) (x : M) :
    f.mapResidueField hφ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  (rfl)

/-- The quotient map `M → M / 𝔪 M` intertwines a semilinear endomorphism with its reduction. -/
theorem semiconj_mkQ_mapResidueField {φ : R →+* R} {τ : ResidueField R →+* ResidueField R}
    (f : M →ₛₗ[φ] M) (hφ : ∀ x, residue R (φ x) = τ (residue R x)) :
    Function.Semiconj (maximalIdeal R • ⊤ : Submodule R M).mkQ f (f.mapResidueField hφ) :=
  fun x => (f.mapResidueField_mk hφ x).symm

end LinearMap
