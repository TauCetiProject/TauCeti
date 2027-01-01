/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import TauCeti.RingTheory.AdicCompletion.Finite
public import TauCeti.RingTheory.Deformation.CompleteLocalAlg

/-!
# Quotients of complete local coefficient algebras

A proper ideal of a complete Noetherian local coefficient algebra gives a quotient with the
same residue field and a complete maximal-ideal-adic topology. The quotient morphism represents
maps of coefficient algebras that kill the ideal.

The coefficient quotient and its lift follow `ArtinLocalAlg.quotient` and
`ArtinLocalAlg.quotientLift` in `TauCeti.RingTheory.Deformation.ArtinLocalAlg`.

The passage to a corepresenting quotient follows the construction for ordinary algebras in
`CategoryTheory.Functor.CorepresentableBy.quotientOfLE`.
-/

public section

open CategoryTheory IsLocalRing

universe u v

namespace TauCeti.Deformation.CompleteLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {A B : CompleteLocalAlg Λ k} {I : Ideal A.obj.left}

variable (A I) in
/-- The quotient of a complete coefficient algebra by a proper ideal, with the induced
augmentation to the same residue field. -/
-- The carrier is the usual ideal quotient, so callers can use its ring operations directly.
@[expose] def quotient (hI : I ≠ ⊤) : CompleteLocalAlg Λ k :=
  have : Nontrivial (A.obj.left ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A.obj.left ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal (A.obj.left ⧸ I)) (A.obj.left ⧸ I) :=
    IsAdicComplete.of_finite_of_isLocalRing A.obj.left _
  mk' (A.obj.left ⧸ I)
    (Ideal.Quotient.liftₐ I A.augmentation fun _ ha ↦
      augmentation_eq_zero_iff.mpr (le_maximalIdeal hI ha))
    (Function.Surjective.of_comp (g := Ideal.Quotient.mkₐ Λ I) <| by
      rw [← AlgHom.coe_comp, Ideal.Quotient.liftₐ_comp]
      exact A.augmentation_surjective)

@[simp]
theorem augmentation_quotient (hI : I ≠ ⊤) :
    (A.quotient I hI).augmentation =
      Ideal.Quotient.liftₐ I A.augmentation fun _ ha ↦
        augmentation_eq_zero_iff.mpr (le_maximalIdeal hI ha) := by
  simp only [quotient, augmentation_mk']
  rfl

/-- The quotient morphism in the complete coefficient category. -/
def toQuotient (hI : I ≠ ⊤) : A ⟶ A.quotient I hI :=
  homMk' (Ideal.Quotient.mkₐ Λ I) (by
    rw [augmentation_quotient]
    exact Ideal.Quotient.liftₐ_comp _ _ _)

@[simp]
theorem toQuotient_hom_left_hom (hI : I ≠ ⊤) :
    (toQuotient hI).hom.left.hom = Ideal.Quotient.mkₐ Λ I := by
  unfold toQuotient
  exact homMk'_hom_left_hom _ _

/-- The quotient morphism is surjective on the underlying algebras. -/
theorem toQuotient_surjective (hI : I ≠ ⊤) :
    Function.Surjective (toQuotient hI).hom.left.hom := by
  rw [toQuotient_hom_left_hom]
  exact Ideal.Quotient.mkₐ_surjective Λ I

/-- The kernel of the quotient morphism is the ideal defining the quotient. -/
theorem ker_toQuotient (hI : I ≠ ⊤) :
    RingHom.ker ((toQuotient hI).hom.left.hom : A.obj.left →+* (A.quotient I hI).obj.left) = I := by
  rw [toQuotient_hom_left_hom]
  exact Ideal.Quotient.mkₐ_ker Λ I

instance (hI : I ≠ ⊤) : Epi (toQuotient hI) where
  left_cancellation g g' h := by
    apply hom_ext
    apply (AlgHom.cancel_right (toQuotient_surjective hI)).mp
    simpa only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, CommAlgCat.hom_comp]
      using congrArg (fun φ ↦ φ.hom.left.hom) h

/-- A morphism whose kernel contains the ideal factors through the quotient. -/
def quotientLift (hI : I ≠ ⊤) (f : A ⟶ B)
    (hf : I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)) :
    A.quotient I hI ⟶ B :=
  homMk' (Ideal.Quotient.liftₐ I f.hom.left.hom fun a ha ↦ by
    simpa only [RingHom.mem_ker, RingHom.coe_coe] using hf ha) <| by
    apply Ideal.Quotient.algHom_ext Λ
    rw [augmentation_quotient]
    -- The carrier of the bundled quotient is the ideal quotient.
    erw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp,
      augmentation_comp, Ideal.Quotient.liftₐ_comp]

@[simp]
theorem quotientLift_hom_left_hom_apply (hI : I ≠ ⊤) (f : A ⟶ B)
    (hf : I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)) (a : A.obj.left) :
    (quotientLift hI f hf).hom.left.hom (Ideal.Quotient.mk I a) = f.hom.left.hom a := by
  unfold quotientLift
  -- The carrier of the bundled quotient is the ideal quotient.
  erw [homMk'_hom_left_hom]
  erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]

@[reassoc (attr := simp)]
theorem toQuotient_comp_quotientLift (hI : I ≠ ⊤) (f : A ⟶ B)
    (hf : I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)) :
    toQuotient hI ≫ quotientLift hI f hf = f := by
  ext a
  rw [comp_hom_left_hom_apply, toQuotient_hom_left_hom]
  exact quotientLift_hom_left_hom_apply hI f hf a

/-- Maps out of the quotient correspond to maps from the original algebra killing the ideal. -/
def quotientHomEquiv (hI : I ≠ ⊤) :
    (A.quotient I hI ⟶ B) ≃ {f : A ⟶ B //
      I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)} where
  toFun g := ⟨toQuotient hI ≫ g, by
    rw [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, CommAlgCat.hom_comp,
      AlgHom.comp_toRingHom, ← RingHom.comap_ker]
    exact (ker_toQuotient hI).ge.trans (Ideal.ker_le_comap _)⟩
  invFun f := quotientLift hI f.val f.property
  left_inv g := (cancel_epi (toQuotient hI)).mp (toQuotient_comp_quotientLift _ _ _)
  right_inv f := Subtype.ext (toQuotient_comp_quotientLift _ _ _)

@[simp]
theorem quotientHomEquiv_apply_val (hI : I ≠ ⊤) (g : A.quotient I hI ⟶ B) :
    (quotientHomEquiv hI g).val = toQuotient hI ≫ g := (rfl)

/-- The inverse hom equivalence sends a map killing the ideal to its quotient lift. -/
@[simp]
theorem quotientHomEquiv_symm_apply (hI : I ≠ ⊤)
    (f : {f : A ⟶ B // I ≤ RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left)}) :
    (quotientHomEquiv hI).symm f = quotientLift hI f.val f.property := (rfl)

end TauCeti.Deformation.CompleteLocalAlg

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti.Deformation TauCeti.Deformation.CompleteLocalAlg

universe w

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {G : CompleteLocalAlg Λ k ⥤ Type w} {S T : Subfunctor G} {R : CompleteLocalAlg Λ k}
  (e : T.toFunctor.CorepresentableBy R) (hST : S ≤ T)
  {I : Ideal R.obj.left} (hI : I ≠ ⊤)
  (hS : ∀ ⦃A : CompleteLocalAlg Λ k⦄ (f : R ⟶ A),
    (e.homEquiv f).val ∈ S.obj A ↔ I ≤ RingHom.ker (f.hom.left.hom : R.obj.left →+* A.obj.left))

/-- A subfunctor cut out by a proper ideal in a complete local representing algebra
is corepresented by its quotient. -/
noncomputable def completeLocalQuotientOfLE : S.toFunctor.CorepresentableBy (R.quotient I hI) where
  homEquiv {A} := (quotientHomEquiv hI).trans <|
    (e.homEquiv.subtypeEquiv (q := fun y : T.toFunctor.obj A ↦ y.val ∈ S.obj A)
      fun f ↦ (hS f).symm).trans (Equiv.subtypeSubtypeEquivSubtype fun {_} hx ↦ hST A hx)
  homEquiv_comp f g := by
    apply Subtype.ext
    -- Both subtype equivalences preserve the underlying ambient point.
    change (e.homEquiv (quotientHomEquiv hI (g ≫ f)).val).val = _
    rw [quotientHomEquiv_apply_val, ← Category.assoc]
    exact congrArg (fun y : T.toFunctor.obj _ ↦ y.val) (e.homEquiv_comp f (toQuotient hI ≫ g))

/-- A map out of the quotient classifies the element classified by its composite
with the quotient morphism. -/
@[simp↓]
theorem completeLocalQuotientOfLE_homEquiv_val {A : CompleteLocalAlg Λ k}
    (g : R.quotient I hI ⟶ A) :
    ((e.completeLocalQuotientOfLE hST hI hS).homEquiv g).val =
      (e.homEquiv (toQuotient hI ≫ g)).val := (rfl)

/-- The classifying map for a point of the subfunctor restricts to the ambient
classifying map along the quotient morphism. -/
@[reassoc]
theorem toQuotient_comp_completeLocalQuotientOfLE_homEquiv_symm {A : CompleteLocalAlg Λ k}
    (x : S.toFunctor.obj A) :
    toQuotient hI ≫ (e.completeLocalQuotientOfLE hST hI hS).homEquiv.symm x =
      e.homEquiv.symm ⟨x.val, hST A x.property⟩ := by
  rw [Equiv.eq_symm_apply]
  exact Subtype.ext <| by
    rw [← completeLocalQuotientOfLE_homEquiv_val e hST hI hS, Equiv.apply_symm_apply]

end CategoryTheory.Functor.CorepresentableBy
