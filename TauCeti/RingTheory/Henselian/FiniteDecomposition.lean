/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.Strict
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Smooth.Basic

import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.SmoothSection
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Ideal.Quotient.Radical
import TauCeti.RingTheory.Smooth.SeparablePoint

/-!
# Finite algebras over henselian local rings

The idempotents selecting individual components of the reduced closed fibre lift to a
complete family of orthogonal idempotents of the algebra. The resulting factors are
henselian local, and strictly henselian if the base is strictly henselian. For the zero
algebra the family of factors is empty.

Over a strictly henselian base this gives sections: a faithfully flat smooth algebra acquires a
section over every algebra that is finite over the base.

## Main declarations

* TauCeti.HenselianLocalRing.exists_algEquiv_pi_henselianLocalRing gives the product decomposition.
* TauCeti.HenselianLocalRing.exists_algEquiv_pi_strictlyHenselianLocalRing gives the same
  decomposition with strictly henselian factors over a strictly henselian base.
* TauCeti.IsStrictlyHenselianLocalRing.nonempty_algHom_of_smooth_of_faithfullyFlat gives points of
  a faithfully flat smooth algebra in finite algebras over a strictly henselian local ring.

## References

* [Stacks Project, Lemma 59.32.5](https://stacks.math.columbia.edu/tag/03QJ)
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.HenselianLocalRing

universe u v

variable {R : Type u} [CommRing R]
variable (S : Type v) [CommRing S]

section Henselian

variable [HenselianLocalRing R] [Algebra R S]

/-- A finite algebra over a henselian local ring is a finite product of henselian local
quotients. The decomposition is an isomorphism of algebras over the original base. -/
@[stacks 03QJ]
theorem exists_algEquiv_pi_henselianLocalRing [Module.Finite R S] :
    ∃ (ι : Type v) (_ : Finite ι) (J : ι → Ideal S),
      (∀ i, HenselianLocalRing (S ⧸ J i)) ∧ Nonempty (S ≃ₐ[R] ∀ i, S ⧸ J i) := by
  classical
  let I := ((maximalIdeal R).map (algebraMap R S)).radical
  have : HenselianRing S I := (Ideal.henselianRing_radical_iff).mpr inferInstance
  have : IsArtinianRing (S ⧸ I) := Ideal.isArtinianRing_quotient_radical_map_maximalIdeal
  have : IsReduced (S ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 (Ideal.radical_isRadical _)
  let ι := MaximalSpectrum (S ⧸ I)
  let : Fintype ι := Fintype.ofFinite ι
  let K (i : ι) := (S ⧸ I) ⧸ i.asIdeal
  let (i : ι) : Field (K i) := Ideal.Quotient.field i.asIdeal
  let E : (S ⧸ I) ≃+* ∀ i, K i := (IsArtinianRing.equivPi (S ⧸ I)).toRingEquiv
  let e (i : ι) := E.symm (Pi.single i 1)
  have he : CompleteOrthogonalIdempotents e :=
    (CompleteOrthogonalIdempotents.single (R := K)).map E.symm.toRingHom
  obtain ⟨f, ⟨hf, hfe⟩, -⟩ := he.existsUnique_lift_of_henselianRing
  let J (i : ι) : Ideal S := Ideal.span {1 - f i}
  let F : S ≃ₐ[R] ∀ i, S ⧸ J i :=
    AlgEquiv.ofBijective (AlgHom.pi fun i ↦ Ideal.Quotient.mkₐ R (J i)) hf.bijective_pi
  refine ⟨ι, inferInstance, J, ?_, ⟨F⟩⟩
  intro i
  have hE (j : ι) : E (Ideal.Quotient.mk I (f j)) = Pi.single j 1 := by
    rw [hfe, E.apply_symm_apply]
  obtain ⟨hNontriv, hIdem⟩ :=
    hf.nontrivial_and_trivial_idempotents_quotient HenselianRing.jac E hE i
  have : IsLocalRing (S ⧸ J i) :=
    TauCeti.isLocalRing_of_isIntegral_of_forall_isIdempotentElem R (S ⧸ J i) hIdem
  exact TauCeti.HenselianLocalRing.of_isIntegral R (S ⧸ J i)

end Henselian

/-- The factors of a finite algebra over a strictly henselian local ring can be chosen
strictly henselian. -/
theorem exists_algEquiv_pi_strictlyHenselianLocalRing [IsStrictlyHenselianLocalRing R]
    [Algebra R S] [Module.Finite R S] :
    ∃ (ι : Type v) (_ : Finite ι) (J : ι → Ideal S),
      (∀ i, IsStrictlyHenselianLocalRing (S ⧸ J i)) ∧
        Nonempty (S ≃ₐ[R] ∀ i, S ⧸ J i) := by
  obtain ⟨ι, hι, J, hJ, e⟩ := exists_algEquiv_pi_henselianLocalRing (R := R) S
  refine ⟨ι, hι, J, fun i ↦ ?_, e⟩
  have := hJ i
  exact IsStrictlyHenselianLocalRing.of_isIntegral R (S ⧸ J i)

end TauCeti.HenselianLocalRing

/-- Let `S` be a finite algebra over a strictly henselian local ring `R`. Every faithfully flat
smooth algebra `C` over a ring `B` has a `B`-algebra homomorphism to `S`, for every `B`-algebra
structure on `S`. -/
theorem TauCeti.IsStrictlyHenselianLocalRing.nonempty_algHom_of_smooth_of_faithfullyFlat
    (R S B C : Type*) [CommRing R] [IsStrictlyHenselianLocalRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [CommRing B] [Algebra B S] [CommRing C] [Algebra B C] [Algebra.Smooth B C]
    [Module.FaithfullyFlat B C] : Nonempty (C →ₐ[B] S) := by
  obtain ⟨ι, _, J, hJ, ⟨e⟩⟩ :=
    HenselianLocalRing.exists_algEquiv_pi_strictlyHenselianLocalRing (R := R) S
  -- The case of a strictly henselian local ring `T`: a point of the closed fibre of `T ⊗[B] C`
  -- lifts to a section. The `B`-algebra structure is a homomorphism `φ` here, because `B` acts on
  -- the factors of `S` through `e`, which need not be the action through the quotient maps.
  have key (T : Type _) [CommRing T] [IsStrictlyHenselianLocalRing T] (φ : B →+* T) :
      ∃ f : C →+* T, f.comp (algebraMap B C) = φ := by
    let := φ.toAlgebra
    have := IsStrictlyHenselianLocalRing.isSepClosed_residueField (S := T)
    have : Nontrivial (ResidueField T ⊗[B] C) := Module.FaithfullyFlat.rTensor_nontrivial B C _
    obtain ⟨y, -⟩ := Algebra.Smooth.exists_algHom_apply_ne_zero (k := ResidueField T)
      (ResidueField T) (one_ne_zero (α := ResidueField T ⊗[B] C))
    obtain ⟨f, -⟩ := HenselianLocalRing.comp_surjective_of_smooth_of_algebra (S := T)
      ((y.restrictScalars B).comp Algebra.TensorProduct.includeRight)
    exact ⟨f, f.comp_algebraMap.trans φ.algebraMap_toAlgebra⟩
  choose f hf using fun i ↦ key (S ⧸ J i)
    ((Pi.evalRingHom _ i).comp (e.toRingHom.comp (algebraMap B S)))
  refine ⟨{ e.symm.toRingHom.comp (RingHom.pi f) with commutes' := fun b ↦ ?_ }⟩
  exact e.injective <| (e.apply_symm_apply _).trans <| funext fun i ↦ congr($(hf i) b)
