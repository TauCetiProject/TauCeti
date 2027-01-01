/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# The product of the residue fields at all prime ideals

A commutative ring `A` maps to the product of its residue fields at all prime ideals. The kernel is
the nilradical, so a reduced ring embeds into this product. The product is functorial in `A`.

## Main definitions

* `PrimeSpectrum.mapPiResidueField`: the ring homomorphism that `f : A →+* B` induces between the
  products of the residue fields.

## Main results

* `PrimeSpectrum.ker_algebraMap_pi_residueField`: the kernel of the map from a commutative ring to
  the product of its residue fields is the nilradical.
* `PrimeSpectrum.algebraMap_pi_residueField_injective`: this map is injective for a reduced ring.
* `PrimeSpectrum.mapPiResidueField_algebraMap`: the induced map is compatible with the maps from the
  rings to the products.

## References

* [Stacks, Tag 00E0](https://stacks.math.columbia.edu/tag/00E0).

`PrimeSpectrum.mapPiResidueField` follows `MaximalSpectrum.mapPiLocalization` of Mathlib.
-/

public section

namespace PrimeSpectrum

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

variable (A) in
/-- The kernel of the map from a commutative ring to the product of its residue fields is the
nilradical. -/
@[simp]
theorem ker_algebraMap_pi_residueField :
    RingHom.ker (algebraMap A (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)) = nilradical A := by
  ext x
  simp [RingHom.mem_ker, funext_iff, nilradical_eq_iInf]

variable (A) in
/-- A reduced commutative ring embeds into the product of its residue fields. -/
theorem algebraMap_pi_residueField_injective [IsReduced A] :
    Function.Injective (algebraMap A (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)) :=
  (RingHom.injective_iff_ker_eq_bot _).2 <|
    (ker_algebraMap_pi_residueField A).trans (nilradical_eq_zero A)

/-- The ring homomorphism that `f : A →+* B` induces between the products of the residue fields. -/
noncomputable def mapPiResidueField (f : A →+* B) :
    (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField) →+*
      ∀ q : PrimeSpectrum B, q.asIdeal.ResidueField :=
  RingHom.pi fun q ↦ (Ideal.ResidueField.map (comap f q).asIdeal q.asIdeal f rfl).comp
    (Pi.evalRingHom _ (comap f q))

/-- The coordinate of `mapPiResidueField f x` at `q` is the image of the coordinate of `x` at
`comap f q`. -/
@[simp]
theorem mapPiResidueField_apply (f : A →+* B) (x : ∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)
    (q : PrimeSpectrum B) :
    mapPiResidueField f x q =
      Ideal.ResidueField.map (comap f q).asIdeal q.asIdeal f rfl (x (comap f q)) :=
  (rfl)

@[simp]
theorem mapPiResidueField_algebraMap (f : A →+* B) (a : A) :
    mapPiResidueField f (algebraMap A _ a) = algebraMap B _ (f a) :=
  funext fun q ↦ Ideal.ResidueField.map_algebraMap (comap f q).asIdeal q.asIdeal f rfl a

@[simp]
theorem mapPiResidueField_id : mapPiResidueField (.id A) = .id _ := by
  ext x p
  have h : Ideal.ResidueField.map p.asIdeal p.asIdeal (.id A) rfl = .id _ :=
    Ideal.ResidueField.ringHom_ext <| RingHom.ext <|
      Ideal.ResidueField.map_algebraMap p.asIdeal p.asIdeal (.id A) rfl
  exact RingHom.congr_fun h (x p)

theorem mapPiResidueField_comp (g : B →+* C) (f : A →+* B) :
    mapPiResidueField (g.comp f) = (mapPiResidueField g).comp (mapPiResidueField f) := by
  ext x r
  have h : Ideal.ResidueField.map (comap f (comap g r)).asIdeal r.asIdeal (g.comp f) rfl =
      (Ideal.ResidueField.map (comap g r).asIdeal r.asIdeal g rfl).comp
        (Ideal.ResidueField.map (comap f (comap g r)).asIdeal (comap g r).asIdeal f rfl) := by
    ext a
    simp only [RingHom.comp_apply,
      Ideal.ResidueField.map_algebraMap (comap f (comap g r)).asIdeal r.asIdeal (g.comp f) rfl,
      Ideal.ResidueField.map_algebraMap (comap f (comap g r)).asIdeal (comap g r).asIdeal f rfl,
      Ideal.ResidueField.map_algebraMap (comap g r).asIdeal r.asIdeal g rfl]
  exact RingHom.congr_fun h (x (comap f (comap g r)))

end PrimeSpectrum
