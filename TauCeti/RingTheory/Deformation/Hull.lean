/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.CompleteLocalAlg
public import TauCeti.RingTheory.Deformation.Smooth
public import TauCeti.RingTheory.Deformation.TangentMap

/-!
# Versal formal elements and hulls of predeformation functors

A complete local coefficient algebra `R` defines the functor `h_R` of maps into Artinian
coefficient algebras. A formal element of `F` over `R` is a map `h_R ⟶ F`. A hull is a smooth
such map that induces a bijection on tangent elements. An isomorphism `h_R ≅ F` gives a hull.

A formal element is equivalently a compatible family of elements on the truncations of `R`.
Every map from `R` to an Artinian algebra factors through a truncation. Two factorizations
become equal after passage to a common higher truncation, by surjectivity of the quotient map.

## Main declarations

* `TauCeti.Deformation.CompleteLocalAlg.truncationPoint`: the quotient map as a point of `h_R`.
* `TauCeti.Deformation.FormalElement`: formal elements over a complete local algebra.
* `TauCeti.Deformation.FormalElement.TruncationElements`: compatible truncation points.
* `TauCeti.Deformation.FormalElement.truncationEquiv`: formal elements as compatible families.
* `TauCeti.Deformation.IsVersal`: versality of a formal element.
* `TauCeti.Deformation.IsHull`: versality with bijective tangent map.
* `TauCeti.Deformation.IsHull.tangentEquiv`: the differential of a hull, a linear isomorphism of
  tangent spaces.
* `TauCeti.Deformation.IsProrepresentable`: prorepresentability by a complete local algebra.
* `TauCeti.Deformation.IsProrepresentable.exists_isHull`: a prorepresentable functor has a hull.

## References

* [Stacks Project, Tag 06GX](https://stacks.math.columbia.edu/tag/06GX)
* [Stacks Project, Tag 06HC](https://stacks.math.columbia.edu/tag/06HC)
* [Stacks Project, Tag 06HR](https://stacks.math.columbia.edu/tag/06HR)
* [Stacks Project, Tag 06IY](https://stacks.math.columbia.edu/tag/06IY)
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {F : PredeformationFunctor.{v} Λ k} {R : CompleteLocalAlg Λ k}

/-- A formal element of `F` over `R` is a morphism `h_R ⟶ F` of predeformation functors. -/
abbrev FormalElement (F : PredeformationFunctor.{v} Λ k) (R : CompleteLocalAlg Λ k) :=
  prorep R.obj ⟶ F

/-- The quotient to the `n`th truncation of `R`, viewed as a point of `h_R` on that truncation. -/
noncomputable def CompleteLocalAlg.truncationPoint (R : CompleteLocalAlg Λ k) (n : ℕ) :
    (prorep R.obj).obj.obj (R.truncation n) :=
  (R.toTruncation n).hom

/-- The truncation point is the underlying morphism of the quotient map. -/
theorem CompleteLocalAlg.truncationPoint_def (R : CompleteLocalAlg Λ k) (n : ℕ) :
    R.truncationPoint n = (R.toTruncation n).hom :=
  (rfl)

/-- The algebra map of the truncation point sends an element to its quotient class. -/
theorem CompleteLocalAlg.truncationPoint_left_hom_apply (R : CompleteLocalAlg Λ k)
    (n : ℕ) (a : R.obj.left) :
    (R.truncationPoint n).left.hom a = Ideal.Quotient.mk (IsLocalRing.maximalIdeal R.obj.left ^
      (n + 1)) a := by
  rw [R.truncationPoint_def]
  -- The Artinian truncation and its image in the complete local category have the same carrier.
  exact R.toTruncation_hom_left_hom_apply n a

private theorem prorep_obj_map_truncationPoint {A : ArtinLocalAlg Λ k} {n : ℕ}
    (g : R.truncation n ⟶ A) :
    (prorep R.obj).obj.map g (R.truncationPoint n) =
      (R.toTruncation n ≫ (toCompleteLocalAlg Λ k).map g).hom := by
  rw [prorep_obj_map_apply, R.truncationPoint_def, ObjectProperty.FullSubcategory.comp_hom]
  exact congrArg ((R.toTruncation n).hom ≫ ·) (toCompleteLocalAlg_map_hom g).symm

/-- Postcomposing the finer quotient point with the transition map gives the coarser point. -/
@[simp]
theorem CompleteLocalAlg.truncationPoint_comp_truncationMap (R : CompleteLocalAlg Λ k)
    {m n : ℕ} (h : m ≤ n) :
    (R.truncationPoint n : R.obj ⟶ (R.truncation n).obj) ≫ (R.truncationMap h).hom =
      R.truncationPoint m := by
  rw [← prorep_obj_map_apply, prorep_obj_map_truncationPoint, R.toTruncation_comp_truncationMap,
    R.truncationPoint_def]

/-- Every point of `h_R` on an Artinian algebra is the image of a truncation quotient point. -/
theorem CompleteLocalAlg.exists_prorep_map_truncationPoint_eq (R : CompleteLocalAlg Λ k)
    {A : ArtinLocalAlg Λ k} (x : (prorep R.obj).obj.obj A) :
    ∃ (n : ℕ) (g : R.truncation n ⟶ A), (prorep R.obj).obj.map g (R.truncationPoint n) = x := by
  obtain ⟨n, g, hg⟩ := R.exists_toTruncation_comp_eq
    (ObjectProperty.homMk x : R ⟶ (ArtinLocalAlg.toCompleteLocalAlg Λ k).obj A)
  refine ⟨n, g, ?_⟩
  rw [prorep_obj_map_truncationPoint, hg]
  -- The codomain of the underlying morphism is the same in both coefficient categories.
  exact ObjectProperty.homMk_hom (X := R) (Y := (toCompleteLocalAlg Λ k).obj A) x

namespace FormalElement

/-- The families of elements of `F` on the truncations of `R` compatible with the transition
morphisms. -/
abbrev TruncationElements (F : PredeformationFunctor.{v} Λ k) (R : CompleteLocalAlg Λ k) :=
  {x : (n : ℕ) → F.obj.obj (R.truncation n) //
    ∀ ⦃m n : ℕ⦄ (h : m ≤ n), F.obj.map (R.truncationMap h) (x n) = x m}

/-- A formal element evaluates on each quotient map to give compatible elements on the
truncations. -/
private noncomputable def toTruncationElements (ξ : FormalElement F R) : TruncationElements F R :=
  ⟨fun n ↦ ξ.hom.app (R.truncation n) (R.truncationPoint n), fun m n h ↦ by
    dsimp only
    rw [← ξ.hom.naturality_apply, prorep_obj_map_apply, R.truncationPoint_comp_truncationMap h]⟩

/-- The component of a formal element at a truncation is its value on the quotient morphism. -/
private theorem toTruncationElements_apply (ξ : FormalElement F R) (n : ℕ) :
    (toTruncationElements ξ).val n = ξ.hom.app (R.truncation n) (R.truncationPoint n) :=
  (rfl)

private theorem map_factorization_eq {A : ArtinLocalAlg Λ k} {m n : ℕ}
    (t : TruncationElements F R) (g : R.truncation n ⟶ A) (f : R.truncation m ⟶ A)
    (h : (prorep R.obj).obj.map g (R.truncationPoint n) =
      (prorep R.obj).obj.map f (R.truncationPoint m)) :
    F.obj.map g (t.val n) = F.obj.map f (t.val m) := by
  have hn : n ≤ max n m := le_max_left _ _
  have hm : m ≤ max n m := le_max_right _ _
  have heq : R.truncationMap hn ≫ g = R.truncationMap hm ≫ f := by
    apply R.toTruncation_cancel
    simp only [Functor.map_comp, CompleteLocalAlg.toTruncation_comp_truncationMap_assoc]
    apply ObjectProperty.hom_ext
    rw [prorep_obj_map_truncationPoint, prorep_obj_map_truncationPoint] at h
    -- Both sides are now underlying morphisms in the over category, as in the goal.
    exact h
  simpa only [Functor.map_comp_apply, t.property] using
    congrArg (fun q ↦ F.obj.map q (t.val (max n m))) heq

private noncomputable def evalAtFactorization (t : TruncationElements F R)
    {A : ArtinLocalAlg Λ k} (x : (prorep R.obj).obj.obj A) : F.obj.obj A :=
  let hx := R.exists_prorep_map_truncationPoint_eq x
  F.obj.map hx.choose_spec.choose (t.val hx.choose)

private theorem evalAtFactorization_eq (t : TruncationElements F R) {A : ArtinLocalAlg Λ k}
    {x : (prorep R.obj).obj.obj A} {n : ℕ} (f : R.truncation n ⟶ A)
    (hf : (prorep R.obj).obj.map f (R.truncationPoint n) = x) :
    evalAtFactorization t x = F.obj.map f (t.val n) :=
  map_factorization_eq t _ f
    ((R.exists_prorep_map_truncationPoint_eq x).choose_spec.choose_spec.trans hf.symm)

private noncomputable def ofTruncationElements (t : TruncationElements F R) : FormalElement F R :=
  ObjectProperty.homMk
    { app A := ↾fun x ↦ evalAtFactorization t x
      naturality A B f := by
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨n, g, hg⟩ := R.exists_prorep_map_truncationPoint_eq x
        have hg' : (prorep R.obj).obj.map (g ≫ f) (R.truncationPoint n) =
            (prorep R.obj).obj.map f x := by
          rw [Functor.map_comp_apply, hg]
        simp only [types_comp_apply, TypeCat.ofHom_apply]
        rw [evalAtFactorization_eq t (g ≫ f) hg', evalAtFactorization_eq t g hg,
          Functor.map_comp_apply] }

private theorem ofTruncationElements_app (t : TruncationElements F R) {A : ArtinLocalAlg Λ k}
    (x : (prorep R.obj).obj.obj A) :
    (ofTruncationElements t).hom.app A x = evalAtFactorization t x :=
  (rfl)

/-- Giving a formal element over `R` is equivalent to giving a compatible family of elements
on its Artinian truncations. This is the set-valued case of Stacks Project, Tag 06HC. -/
noncomputable def truncationEquiv : FormalElement F R ≃ TruncationElements F R where
  toFun := toTruncationElements
  invFun := ofTruncationElements
  left_inv ξ := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext A
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨n, g, hg⟩ := R.exists_prorep_map_truncationPoint_eq x
    rw [ofTruncationElements_app, evalAtFactorization_eq (toTruncationElements ξ) g hg,
      toTruncationElements_apply, ← ξ.hom.naturality_apply, hg]
  right_inv t := by
    apply Subtype.ext
    funext n
    rw [toTruncationElements_apply, ofTruncationElements_app]
    have hf : (prorep R.obj).obj.map (𝟙 (R.truncation n)) (R.truncationPoint n) =
        R.truncationPoint n := Functor.map_id_apply _ _ _
    rw [evalAtFactorization_eq t _ hf, Functor.map_id_apply]

/-- `truncationEquiv` evaluates a formal element on the truncation quotient maps. -/
@[simp]
theorem truncationEquiv_apply (ξ : FormalElement F R) (n : ℕ) :
    (truncationEquiv ξ).val n = ξ.hom.app (R.truncation n) (R.truncationPoint n) :=
  toTruncationElements_apply ξ n

/-- The formal element of a compatible family evaluates on a map factoring through a truncation
by applying the factoring map to that component of the family. -/
theorem truncationEquiv_symm_app (t : TruncationElements F R) {A : ArtinLocalAlg Λ k}
    {x : (prorep R.obj).obj.obj A} {n : ℕ} (f : R.truncation n ⟶ A)
    (hf : (prorep R.obj).obj.map f (R.truncationPoint n) = x) :
    (truncationEquiv.symm t).hom.app A x = F.obj.map f (t.val n) :=
  (ofTruncationElements_app t x).trans (evalAtFactorization_eq t f hf)

end FormalElement

/-- A formal element is versal when its map `h_R ⟶ F` is smooth. -/
abbrev IsVersal (ξ : FormalElement F R) : Prop := IsSmoothMorphism ξ

/-- A formal element is a hull if it is versal and induces a bijection at the dual numbers. -/
structure IsHull (ξ : FormalElement F R) : Prop where
  /-- The formal element is versal. -/
  isVersal : IsVersal ξ
  /-- The map on tangent elements is bijective. -/
  bijective_tangent : Function.Bijective (ξ.hom.app (dualNumbers Λ k))

/-- An isomorphism from `h_R` to `F` gives a hull over `R`. -/
theorem IsHull.of_isIso (ξ : FormalElement F R) [IsIso ξ] : IsHull ξ :=
  ⟨IsSmoothMorphism.of_isIso ξ, PredeformationFunctor.app_bijective_of_isIso ξ (dualNumbers Λ k)⟩

/-- When `F` satisfies (H2), the differential `T_{h_R} → T_F` of a hull `ξ` is a linear
isomorphism. -/
noncomputable def IsHull.tangentEquiv [F.SatisfiesH2] {ξ : FormalElement F R} (h : IsHull ξ) :
    (prorep R.obj).TangentSpace ≃ₗ[k] F.TangentSpace :=
  LinearEquiv.ofBijective (PredeformationFunctor.tangentMap ξ)
    ((PredeformationFunctor.coe_tangentMap ξ).symm ▸ h.bijective_tangent)

/-- The linear isomorphism of tangent spaces given by a hull is its differential. -/
@[simp]
theorem IsHull.tangentEquiv_apply [F.SatisfiesH2] {ξ : FormalElement F R} (h : IsHull ξ)
    (v : (prorep R.obj).TangentSpace) : h.tangentEquiv v = ξ.hom.app (dualNumbers Λ k) v :=
  (LinearEquiv.ofBijective_apply _ v).trans (PredeformationFunctor.tangentMap_apply ξ v)

/-- `F` is prorepresentable if it is isomorphic to `h_R` for some complete local algebra `R`. -/
def IsProrepresentable (F : PredeformationFunctor.{v} Λ k) : Prop :=
  ∃ R : CompleteLocalAlg Λ k, Nonempty (prorep R.obj ≅ F)

/-- Prorepresentability is equivalent to admitting an invertible formal element. -/
theorem isProrepresentable_iff_exists_isIso (F : PredeformationFunctor.{v} Λ k) :
    IsProrepresentable F ↔ ∃ (R : CompleteLocalAlg Λ k) (ξ : FormalElement F R), IsIso ξ := by
  constructor
  · rintro ⟨R, ⟨e⟩⟩
    exact ⟨R, e.hom, inferInstance⟩
  · rintro ⟨R, ξ, hξ⟩
    exact ⟨R, ⟨asIso ξ⟩⟩

/-- The functor defined by a complete local coefficient algebra is prorepresentable. -/
theorem isProrepresentable_prorep (R : CompleteLocalAlg Λ k) : IsProrepresentable (prorep R.obj) :=
  ⟨R, ⟨Iso.refl _⟩⟩

/-- A prorepresentable predeformation functor has a hull. -/
theorem IsProrepresentable.exists_isHull (h : IsProrepresentable F) :
    ∃ (R : CompleteLocalAlg Λ k) (ξ : FormalElement F R), IsHull ξ := by
  obtain ⟨R, ξ, hξ⟩ := (isProrepresentable_iff_exists_isIso F).mp h
  exact ⟨R, ξ, IsHull.of_isIso ξ⟩

end TauCeti.Deformation
