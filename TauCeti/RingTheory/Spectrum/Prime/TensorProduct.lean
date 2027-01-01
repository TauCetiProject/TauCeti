/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Nontrivial
import TauCeti.RingTheory.TensorProduct.Augmentation
import TauCeti.RingTheory.TensorProduct.Basic
import TauCeti.Topology.Constructions.Basic

/-!
# Images and fibres of spectra under tensor-product base change

The image of `Spec (C ⊗[A] B) → Spec C` is the inverse image of the image of
`Spec B → Spec A`. Thus spectral images commute with arbitrary base change, including when
neither algebra is flat. The proof uses the residue-field criterion for a nonempty fibre and
the nontrivial tensor product of the two residue fields over their common base residue field.

For an `R`-algebra `A` with an augmentation `ε : A →ₐ[R] R` and a field `L` over `R`, the fibre of
`Spec (A ⊗[R] L) → Spec A` over the kernel of `ε` has at most one point, the kernel of the induced
augmentation `A ⊗[R] L → L` (`PrimeSpectrum.asIdeal_eq_ker_tensorProduct_of_comap_eq_ker`).

For an `R`-algebra `S`, the spectrum of a base change `A ⊗[S] (S ⊗[R] B)` is connected exactly when
that of `A ⊗[R] B` is (`PrimeSpectrum.connectedSpace_tensorProduct_tensorProduct_iff`).

If `Spec (P ⊗[R] A) → Spec P` is a topological quotient map, then so is its base change to a closed
subscheme `Spec B` of `Spec P`
(`AlgHom.isQuotientMap_comap_algebraMap_tensorProduct_of_surjective`).
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

namespace PrimeSpectrum

/-- Spectral images commute with tensor-product base change. -/
theorem range_comap_algebraMap_tensorProduct
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] :
    Set.range (comap (algebraMap C (C ⊗[A] B))) =
      (comap (algebraMap A C)) ⁻¹' Set.range (comap (algebraMap A B)) := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨PrimeSpectrum.comap includeRight.toRingHom r, ?_⟩
    simp only [← PrimeSpectrum.comap_comp_apply]
    congr 1
    ext a
    simp
  · rintro ⟨p, hp⟩
    let P := q.asIdeal.comap (algebraMap A C)
    let α := Ideal.ResidueField.mapₐ P q.asIdeal (Algebra.ofId A C) rfl
    let β := Ideal.ResidueField.mapₐ P p.asIdeal (Algebra.ofId A B)
      (congrArg PrimeSpectrum.asIdeal hp).symm
    let := α.toRingHom.toAlgebra
    let := β.toRingHom.toAlgebra
    have : IsScalarTower A P.ResidueField q.asIdeal.ResidueField :=
      IsScalarTower.of_algebraMap_eq' α.comp_algebraMap.symm
    have : IsScalarTower A P.ResidueField p.asIdeal.ResidueField :=
      IsScalarTower.of_algebraMap_eq' β.comp_algebraMap.symm
    have : Nontrivial (q.asIdeal.ResidueField ⊗[P.ResidueField] p.asIdeal.ResidueField) :=
      nontrivial_of_algebraMap_injective_of_isDomain _ _ _
        (algebraMap P.ResidueField q.asIdeal.ResidueField).injective
        (algebraMap P.ResidueField p.asIdeal.ResidueField).injective
    let φ : q.asIdeal.ResidueField ⊗[A] B →ₐ[A]
        q.asIdeal.ResidueField ⊗[P.ResidueField] p.asIdeal.ResidueField :=
      lift ((includeLeft : q.asIdeal.ResidueField →ₐ[P.ResidueField] _).restrictScalars A)
        (((includeRight : p.asIdeal.ResidueField →ₐ[P.ResidueField] _).restrictScalars A).comp
          (IsScalarTower.toAlgHom A B p.asIdeal.ResidueField)) (fun _ _ ↦ Commute.all ..)
    have : Nontrivial (q.asIdeal.ResidueField ⊗[A] B) := φ.toRingHom.domain_nontrivial
    have : Nontrivial (q.asIdeal.ResidueField ⊗[C] (C ⊗[A] B)) :=
      (Algebra.TensorProduct.cancelBaseChange A C q.asIdeal.ResidueField
        q.asIdeal.ResidueField B).toRingEquiv.nontrivial
    exact (PrimeSpectrum.nontrivial_iff_mem_rangeComap q).mp inferInstance

/-- Let `ε : A →ₐ[R] R` be an augmentation of an `R`-algebra `A` and `L` a field over `R`. A prime
of `A ⊗[R] L` lying over the kernel of `ε` is the kernel of the induced augmentation
`A ⊗[R] L → L`. So the fibre of `Spec (A ⊗[R] L) → Spec A` over a rational point of `A` has at most
one point. -/
theorem asIdeal_eq_ker_tensorProduct_of_comap_eq_ker
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (ε : A →ₐ[R] R)
    (L : Type*) [Field L] [Algebra R L] {y : PrimeSpectrum (A ⊗[R] L)}
    (hy : (comap (algebraMap A (A ⊗[R] L)) y).asIdeal = RingHom.ker (ε : A →+* R)) :
    y.asIdeal = RingHom.ker ((Algebra.TensorProduct.lid R L).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id R L)) : A ⊗[R] L →+* L) := by
  let φ : A ⊗[R] L →ₐ[R] L := (Algebra.TensorProduct.lid R L).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id R L))
  have hsurj : Function.Surjective φ := fun l ↦ ⟨1 ⊗ₜ l, by simp [φ]⟩
  have hmax : (RingHom.ker (φ : A ⊗[R] L →+* L)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (φ : A ⊗[R] L →+* L) hsurj
  -- The kernel of `φ` is that of `ε ⊗ id`, which the kernel of `ε` generates.
  have hker : RingHom.ker (φ : A ⊗[R] L →+* L) = (RingHom.ker (ε : A →+* R)).map
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] L) :=
    ε.ker_lid_comp_map_id_eq_map
  refine (hmax.eq_of_le y.isPrime.ne_top ?_).symm
  rw [hker, Ideal.map_le_iff_le_comap, ← hy]
  intro a ha
  -- Both `algebraMap A (A ⊗[R] L)` and `includeLeftRingHom` send `a` to `a ⊗ₜ 1`.
  simpa [Ideal.mem_comap] using ha

/-- **Connectedness does not depend on the base ring of a fibre**: for an `R`-algebra `S` and an
`S`-algebra `A`, the spectrum of `A ⊗[S] (S ⊗[R] B)` is connected exactly when that of `A ⊗[R] B`
is. -/
theorem connectedSpace_tensorProduct_tensorProduct_iff {R S A B : Type*} [CommSemiring R]
    [CommSemiring S] [CommSemiring A] [CommSemiring B] [Algebra R S] [Algebra R A] [Algebra R B]
    [Algebra S A] [IsScalarTower R S A] :
    ConnectedSpace (PrimeSpectrum (A ⊗[S] (S ⊗[R] B))) ↔
      ConnectedSpace (PrimeSpectrum (A ⊗[R] B)) :=
  (homeomorphOfRingEquiv (cancelBaseChange R S A A B).toRingEquiv).connectedSpace_iff

end PrimeSpectrum

open PrimeSpectrum in
/-- **Base change of a quotient map to a closed subscheme.** Let `A` be an `R`-algebra and `P → B` a
surjective map of `R`-algebras. If `Spec (P ⊗[R] A) → Spec P` is a topological quotient map, then so
is `Spec (B ⊗[R] A) → Spec B`. -/
theorem AlgHom.isQuotientMap_comap_algebraMap_tensorProduct_of_surjective {R A P B : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing P] [Algebra R P] [CommRing B] [Algebra R B]
    (f : P →ₐ[R] B)
    (hf : Function.Surjective f)
    (hP : Topology.IsQuotientMap (comap (algebraMap P (P ⊗[R] A)))) :
    Topology.IsQuotientMap (comap (algebraMap B (B ⊗[R] A))) := by
  let π : P ⊗[R] A →ₐ[R] B ⊗[R] A := Algebra.TensorProduct.map f (AlgHom.id R A)
  have hπ : Function.Surjective π :=
    Algebra.TensorProduct.map_surjective f (AlgHom.id R A) hf Function.surjective_id
  -- The square of `f` and `π` commutes, and it is cartesian on spectra.
  have hcomm (y : PrimeSpectrum (B ⊗[R] A)) : comap (algebraMap P (P ⊗[R] A)) (comap π y) =
      comap f (comap (algebraMap B (B ⊗[R] A)) y) := by
    have h : (π : P ⊗[R] A →+* B ⊗[R] A).comp (algebraMap P (P ⊗[R] A)) =
        (algebraMap B (B ⊗[R] A)).comp f := RingHom.ext fun x ↦ by simp [π]
    rw [← comap_comp_apply, ← comap_comp_apply, h]
  have hcart {x : PrimeSpectrum (P ⊗[R] A)} {b : PrimeSpectrum B}
      (hx : comap (algebraMap P (P ⊗[R] A)) x = comap f b) :
      ∃ y, comap (algebraMap B (B ⊗[R] A)) y = b ∧ comap π y = x := by
    have hker : RingHom.ker (π : P ⊗[R] A →+* B ⊗[R] A) ≤ x.asIdeal := by
      rw [Algebra.TensorProduct.rTensor_ker f hf, Ideal.map_le_iff_le_comap,
        ← TauCeti.Algebra.TensorProduct.algebraMap_eq_includeLeftRingHom, ← comap_asIdeal, hx,
        comap_asIdeal]
      exact Ideal.ker_le_comap (f : P →+* B)
    have hrange : x ∈ Set.range (comap (π : P ⊗[R] A →+* B ⊗[R] A)) :=
      (range_comap_of_surjective _ (π : P ⊗[R] A →+* B ⊗[R] A) hπ).ge hker
    obtain ⟨y, rfl⟩ := hrange
    exact ⟨y, comap_injective_of_surjective _ hf ((hcomm y).symm.trans hx), rfl⟩
  have hsurj : Function.Surjective (comap (algebraMap B (B ⊗[R] A))) := fun b ↦ by
    obtain ⟨x, hx⟩ := hP.surjective (comap f b)
    exact (hcart hx).imp fun _ ↦ And.left
  exact hP.of_comp_eq_comp (continuous_comap _) hsurj
    (isClosedEmbedding_comap_of_surjective _ _ hπ).isClosedMap (continuous_comap (f : P →+* B))
    (comap_injective_of_surjective _ hf) (funext hcomm)
    fun _ ⟨_, hb⟩ ↦ (hcart hb.symm).imp fun _ ↦ And.right
