/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.FieldTheory.IntermediateField.Adjoin.BaseChange
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Primes of a tensor product and the right factor

The residue field `κ(P)` of a prime `P` of `A ⊗[R] B` is an algebra over the left factor `A` through
Mathlib's instances. This file supplies the map from the right factor,
`PrimeSpectrum.includeRightResidueField : B →ₐ[R] κ(P)`.

Let `A` be Artinian, for instance a field, and `B` a finite `R`-algebra. Then `A ⊗[R] B` is a finite
`A`-algebra, hence Artinian, so it has finitely many primes, each of them is maximal, and its
residue fields are finite over `A`.

For two extensions `K` and `E` of a field `F`, the residue fields `κ(P)` of `K ⊗[F] E` are the
composites of `K` and `E` over `F`: any set generating `E` over `F` generates `κ(P)` over `K`
(`PrimeSpectrum.adjoin_image_includeRightResidueField_eq_top`).

## Main definitions

* `PrimeSpectrum.includeRightResidueField`: the map `B → κ(P)`, `x ↦ 1 ⊗ x`, for a prime `P` of
  `A ⊗[R] B`.

## Main results

* `PrimeSpectrum.algebraMap_residueField_tmul`: the class of `a ⊗ b` in `κ(P)`.
* `PrimeSpectrum.isMaximal_asIdeal_tensorProduct`, `PrimeSpectrum.finite_tensorProduct`,
  `PrimeSpectrum.finite_residueField_tensorProduct`: the primes of `A ⊗[R] B` and their residue
  fields, for `A` Artinian and `B` finite over `R`.
* `PrimeSpectrum.adjoin_image_includeRightResidueField_eq_top`: generators of `κ(P)`.
* `PrimeSpectrum.finInsepDegree_residueField_dvd`: `[κ(P) : K]_i` divides `[E : F]_i`.
-/

public section

open scoped TensorProduct

namespace PrimeSpectrum

section CommRing

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The map from the right factor `B` to the residue field of a prime of `A ⊗[R] B`, sending `x` to
the class of `1 ⊗ x`. -/
noncomputable def includeRightResidueField (P : PrimeSpectrum (A ⊗[R] B)) :
    B →ₐ[R] P.asIdeal.ResidueField :=
  (IsScalarTower.toAlgHom R (A ⊗[R] B) P.asIdeal.ResidueField).comp
    Algebra.TensorProduct.includeRight

theorem includeRightResidueField_apply (P : PrimeSpectrum (A ⊗[R] B)) (x : B) :
    P.includeRightResidueField x = algebraMap (A ⊗[R] B) P.asIdeal.ResidueField (1 ⊗ₜ x) := by
  simp [includeRightResidueField]

/-- The class of `a ⊗ b` in the residue field of a prime of `A ⊗[R] B`. -/
@[simp]
theorem algebraMap_residueField_tmul (P : PrimeSpectrum (A ⊗[R] B)) (a : A) (b : B) :
    algebraMap (A ⊗[R] B) P.asIdeal.ResidueField (a ⊗ₜ b) =
      algebraMap A P.asIdeal.ResidueField a * P.includeRightResidueField b := by
  rw [includeRightResidueField_apply, IsScalarTower.algebraMap_apply A (A ⊗[R] B),
    Algebra.TensorProduct.algebraMap_apply, ← map_mul]
  simp

end CommRing

section Artinian

variable {R A B : Type*} [CommRing R] [CommRing A] [IsArtinianRing A] [CommRing B] [Algebra R A]
  [Algebra R B] [Module.Finite R B]

/-- If `A` is Artinian and `B` is finite over `R`, every prime of `A ⊗[R] B` is maximal. -/
instance isMaximal_asIdeal_tensorProduct (P : PrimeSpectrum (A ⊗[R] B)) : P.asIdeal.IsMaximal :=
  have : IsArtinianRing (A ⊗[R] B) := .of_finite A _
  inferInstance

variable (R A B) in
/-- If `A` is Artinian and `B` is finite over `R`, then `A ⊗[R] B` has finitely many primes. -/
theorem finite_tensorProduct : Finite (PrimeSpectrum (A ⊗[R] B)) :=
  have : IsArtinianRing (A ⊗[R] B) := .of_finite A _
  inferInstance

/-- If `A` is Artinian and `B` is finite over `R`, the residue fields of `A ⊗[R] B` are finite over
`A`. -/
instance finite_residueField_tensorProduct (P : PrimeSpectrum (A ⊗[R] B)) :
    Module.Finite A P.asIdeal.ResidueField :=
  .trans (A ⊗[R] B) _

end Artinian

/-- **Generators of a composite.** Let `K` and `E` be extensions of a field `F`, and `P` a prime of
`K ⊗[F] E`. If `s` generates `E` over `F`, then its image generates the residue field of `P` over
`K`. -/
theorem adjoin_image_includeRightResidueField_eq_top {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] {s : Set E} (h : IntermediateField.adjoin F s = ⊤)
    (P : PrimeSpectrum (K ⊗[F] E)) :
    IntermediateField.adjoin K (P.includeRightResidueField '' s) = ⊤ := by
  rw [← P.includeRightResidueField.adjoin_range_eq_adjoin_image h, eq_top_iff]
  -- The residue field is the fraction field of the image of `K ⊗[F] E`.
  have hmem (t : K ⊗[F] E) : algebraMap (K ⊗[F] E) P.asIdeal.ResidueField t ∈
      IntermediateField.adjoin K (Set.range P.includeRightResidueField) := by
    induction t with
    | tmul c x =>
      rw [algebraMap_residueField_tmul]
      exact mul_mem (IntermediateField.algebraMap_mem _ c)
        (IntermediateField.subset_adjoin K _ ⟨x, rfl⟩)
    | add t u ht hu => rw [map_add]; exact add_mem ht hu
  intro y _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := (K ⊗[F] E) ⧸ P.asIdeal) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact div_mem (hmem a) (hmem b)

/-- Let `K` and `E` be extensions of a field `F`. The inseparable degree over `K` of the residue
field of a prime of `K ⊗[F] E` divides that of `E / F`. -/
theorem finInsepDegree_residueField_dvd {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] (P : PrimeSpectrum (K ⊗[F] E)) :
    Field.finInsepDegree K P.asIdeal.ResidueField ∣ Field.finInsepDegree F E := by
  let := P.includeRightResidueField.toRingHom.toAlgebra
  have : IsScalarTower F E P.asIdeal.ResidueField :=
    .of_algebraMap_eq' P.includeRightResidueField.comp_algebraMap.symm
  exact TauCeti.IntermediateField.finInsepDegree_dvd_of_adjoin_image_eq_top
    (P.adjoin_image_includeRightResidueField_eq_top (IntermediateField.adjoin_univ F E))

end PrimeSpectrum
