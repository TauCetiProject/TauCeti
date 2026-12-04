/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.PredeformationFunctor
public import TauCeti.RingTheory.Deformation.SmallExtension

/-!
# Smooth morphisms of predeformation functors

A natural transformation of predeformation functors is smooth when every lifting problem over a
surjection of Artinian local coefficient algebras admits a solution. It suffices to test small
extensions, since surjections with nonzero kernel factor into small extensions, and the lifting
property over an isomorphism follows from naturality.

## Main declarations

* `TauCeti.Deformation.relativeLiftingMap`: the map to the fibre product in the lifting condition.
* `TauCeti.Deformation.IsSmoothMorphism`: smoothness of a natural transformation.
* `TauCeti.Deformation.isSmoothMorphism_iff_smallExtensions`: the small-extension criterion.

## References

* [Stacks Project, Tag 06HG](https://stacks.math.columbia.edu/tag/06HG)
* [Stacks Project, Tag 06HH](https://stacks.math.columbia.edu/tag/06HH)
* [Stacks Project, Tag 06HJ](https://stacks.math.columbia.edu/tag/06HJ)
* [AxiomMath Stacks, SmoothMorphisms.lean](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/Deformation/SchlessingerConditions/SmoothMorphisms.lean)
-/

public section

open CategoryTheory Limits

universe w u v

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {F G : PredeformationFunctor.{w} Λ k}

section LiftingMap

variable (η : F ⟶ G) {B A : ArtinLocalAlg Λ k} (f : B ⟶ A)

/-- The comparison `F(B) → F(A) ×_{G(A)} G(B)` associated to `η` and `f`. -/
def relativeLiftingMap : F.obj.obj B → Types.PullbackObj (η.hom.app A) (G.obj.map f) :=
  (PullbackCone.mk (F.obj.map f) (η.hom.app B) (η.hom.naturality f)).toPullbackObj

/-- The first coordinate of the lifting map is reduction along `f`. -/
@[simp]
theorem relativeLiftingMap_fst (x : F.obj.obj B) :
    (relativeLiftingMap η f x).val.1 = F.obj.map f x :=
  (rfl)

/-- The second coordinate of the lifting map is application of `η`. -/
@[simp]
theorem relativeLiftingMap_snd (x : F.obj.obj B) :
    (relativeLiftingMap η f x).val.2 = η.hom.app B x :=
  (rfl)

/-- Surjectivity of the comparison map is the elementwise lifting property. -/
theorem relativeLiftingMap_surjective_iff :
    Function.Surjective (relativeLiftingMap η f) ↔
      ∀ (x : F.obj.obj A) (y : G.obj.obj B), η.hom.app A x = G.obj.map f y →
        ∃ z : F.obj.obj B, F.obj.map f z = x ∧ η.hom.app B z = y := by
  constructor
  · intro h x y hxy
    obtain ⟨z, hz⟩ := h ⟨(x, y), hxy⟩
    exact ⟨z, congrArg (fun t ↦ t.val.1) hz, congrArg (fun t ↦ t.val.2) hz⟩
  · rintro h ⟨⟨x, y⟩, hxy⟩
    obtain ⟨z, hz₁, hz₂⟩ := h x y hxy
    exact ⟨z, Subtype.ext (Prod.ext hz₁ hz₂)⟩

end LiftingMap

/-- A natural transformation is smooth if it has the lifting property over every surjection of
Artinian coefficient algebras. Stacks Project, Tags 06HG and 06HJ. -/
def IsSmoothMorphism (η : F ⟶ G) : Prop :=
  ∀ ⦃B A : ArtinLocalAlg Λ k⦄ (f : B ⟶ A), Function.Surjective f.hom.left.hom →
    Function.Surjective (relativeLiftingMap η f)

/-- Smoothness is equivalent to the elementwise lifting property over all surjections. -/
theorem isSmoothMorphism_iff_lifts (η : F ⟶ G) :
    IsSmoothMorphism η ↔ ∀ ⦃B A : ArtinLocalAlg Λ k⦄ (f : B ⟶ A),
      Function.Surjective f.hom.left.hom →
      ∀ (x : F.obj.obj A) (y : G.obj.obj B), η.hom.app A x = G.obj.map f y →
        ∃ z : F.obj.obj B, F.obj.map f z = x ∧ η.hom.app B z = y :=
  ⟨fun h _ _ f hf ↦ (relativeLiftingMap_surjective_iff η f).mp (h f hf),
    fun h _ _ f hf ↦ (relativeLiftingMap_surjective_iff η f).mpr (h f hf)⟩

/-- The composite of smooth morphisms of predeformation functors is smooth. -/
theorem IsSmoothMorphism.comp {H : PredeformationFunctor.{w} Λ k} {η : F ⟶ G} {θ : G ⟶ H}
    (hη : IsSmoothMorphism η) (hθ : IsSmoothMorphism θ) : IsSmoothMorphism (η ≫ θ) := by
  apply (isSmoothMorphism_iff_lifts (η ≫ θ)).mpr
  intro B A f hf x y hxy
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, types_comp_apply] at hxy ⊢
  obtain ⟨z, hz, hz'⟩ := (isSmoothMorphism_iff_lifts θ).mp hθ f hf (η.hom.app A x) y hxy
  obtain ⟨a, ha, ha'⟩ := (isSmoothMorphism_iff_lifts η).mp hη f hf x z hz.symm
  exact ⟨a, ha, by rw [ha', hz']⟩

/-- Smoothness implies surjectivity on the elements at each Artinian coefficient algebra. -/
theorem IsSmoothMorphism.app_surjective {η : F ⟶ G} (h : IsSmoothMorphism η)
    (B : ArtinLocalAlg Λ k) : Function.Surjective (η.hom.app B) := by
  intro y
  obtain ⟨x⟩ : Nonempty (F.obj.obj (residue Λ k)) := inferInstance
  obtain ⟨z, _, hz⟩ := (isSmoothMorphism_iff_lifts η).mp h (toResidue B)
    (toResidue_surjective B) x y (Subsingleton.elim _ _)
  exact ⟨z, hz⟩

/-- The lifting map over an isomorphism of coefficient algebras is surjective. -/
theorem relativeLiftingMap_surjective_of_isIso (η : F ⟶ G) {B A : ArtinLocalAlg Λ k}
    (f : B ⟶ A) [IsIso f] : Function.Surjective (relativeLiftingMap η f) := by
  apply (relativeLiftingMap_surjective_iff η f).mpr
  intro x y hxy
  refine ⟨F.obj.map (inv f) x, ?_, ?_⟩
  · rw [← types_comp_apply, ← F.obj.map_comp, IsIso.inv_hom_id, F.obj.map_id, types_id_apply]
  · rw [η.hom.naturality_apply, hxy, ← types_comp_apply, ← G.obj.map_comp, IsIso.hom_inv_id,
      G.obj.map_id, types_id_apply]

/-- The lifting property for two successive morphisms gives the lifting property for their
composite. -/
theorem relativeLiftingMap_surjective_comp (η : F ⟶ G) {C B A : ArtinLocalAlg Λ k}
    (f : C ⟶ B) (g : B ⟶ A) (hf : Function.Surjective (relativeLiftingMap η f))
    (hg : Function.Surjective (relativeLiftingMap η g)) :
    Function.Surjective (relativeLiftingMap η (f ≫ g)) := by
  apply (relativeLiftingMap_surjective_iff η (f ≫ g)).mpr
  intro x y hxy
  rw [G.obj.map_comp, types_comp_apply] at hxy
  obtain ⟨xB, h₁, h₂⟩ :=
    (relativeLiftingMap_surjective_iff η g).mp hg x (G.obj.map f y) hxy
  obtain ⟨z, hz₁, hz₂⟩ := (relativeLiftingMap_surjective_iff η f).mp hf xB y h₂
  exact ⟨z, by rw [F.obj.map_comp, types_comp_apply, hz₁, h₁], hz₂⟩

/-- Smoothness can be tested on small extensions. Stacks Project, Tag 06HH. -/
theorem isSmoothMorphism_iff_smallExtensions (η : F ⟶ G) :
    IsSmoothMorphism η ↔ ∀ ⦃B A : ArtinLocalAlg Λ k⦄ (f : B ⟶ A), IsSmallExtension f →
      Function.Surjective (relativeLiftingMap η f) := by
  refine ⟨fun h _ _ f hf ↦ h f hf.surjective, ?_⟩
  intro h B A f hf
  by_cases hker : RingHom.ker f.hom.left.hom = ⊥
  · have := ArtinLocalAlg.isIso_of_bijective f ⟨(RingHom.injective_iff_ker_eq_bot _).mpr hker, hf⟩
    exact relativeLiftingMap_surjective_of_isIso η f
  · have hfactor := multiplicativeClosure_smallExtension f hf hker
    clear hf hker
    induction hfactor with
    | of _ hg => exact h _ ((smallExtension_iff _).mp hg)
    | id _ => exact relativeLiftingMap_surjective_of_isIso η _
    | comp_of _ _ _ hg ih =>
      exact relativeLiftingMap_surjective_comp η _ _ ih (h _ ((smallExtension_iff _).mp hg))

/-- An isomorphism of predeformation functors is smooth. -/
theorem IsSmoothMorphism.of_isIso (η : F ⟶ G) [IsIso η] : IsSmoothMorphism η := by
  apply (isSmoothMorphism_iff_lifts η).mpr
  intro B A f _ x y hxy
  have hA := PredeformationFunctor.app_bijective_of_isIso η A
  have hB := PredeformationFunctor.app_bijective_of_isIso η B
  obtain ⟨z, hz⟩ := hB.surjective y
  exact ⟨z, hA.injective (by rw [η.hom.naturality_apply, hz, hxy]), hz⟩

end TauCeti.Deformation
