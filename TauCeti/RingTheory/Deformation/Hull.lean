/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.CompleteLocalAlg
public import TauCeti.RingTheory.Deformation.Smooth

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
* `TauCeti.Deformation.IsProrepresentable`: prorepresentability by a complete local algebra.
* `TauCeti.Deformation.IsProrepresentable.isHull`: a prorepresenting map gives a hull.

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

namespace FormalElement

-- Composition in `Over` needs the source and target exposed as objects of `Over`.
private noncomputable def truncationOver (R : CompleteLocalAlg Λ k) (n : ℕ) :
    R.obj ⟶ (R.truncation n).obj :=
  R.truncationPoint n

/-- The families of elements of `F` on the truncations of `R` compatible with the transition
morphisms. -/
abbrev TruncationElements (F : PredeformationFunctor.{v} Λ k) (R : CompleteLocalAlg Λ k) :=
  {x : (n : ℕ) → F.obj.obj (R.truncation n) //
    ∀ ⦃m n : ℕ⦄ (h : m ≤ n), F.obj.map (R.truncationMap h) (x n) = x m}

private theorem truncation_comp_hom {m n : ℕ} (h : m ≤ n) :
    truncationOver R n ≫ (R.truncationMap h).hom = truncationOver R m :=
  congrArg InducedCategory.Hom.hom (R.toTruncation_comp_truncationMap h)

/-- A formal element evaluates on each quotient map to give compatible elements on the
truncations. -/
private noncomputable def toTruncationElements (ξ : FormalElement F R) : TruncationElements F R :=
  ⟨fun n ↦ ξ.hom.app (R.truncation n) (R.truncationPoint n), fun m n h ↦ by
    change F.obj.map (R.truncationMap h) (ξ.hom.app (R.truncation n) (R.truncationPoint n)) =
      ξ.hom.app (R.truncation m) (R.truncationPoint m)
    rw [← types_comp_apply, ← ξ.hom.naturality, types_comp_apply,
      prorep_obj_map_apply]
    exact congrArg (fun x : (prorep R.obj).obj.obj (R.truncation m) ↦
      ξ.hom.app (R.truncation m) x) (truncation_comp_hom h)⟩

/-- The component of a formal element at a truncation is its value on the quotient morphism. -/
private theorem toTruncationElements_apply (ξ : FormalElement F R) (n : ℕ) :
    (toTruncationElements ξ).val n = ξ.hom.app (R.truncation n) (R.truncationPoint n) :=
  (rfl)

private theorem factorization {A : ArtinLocalAlg Λ k} (x : (prorep R.obj).obj.obj A) :
    ∃ (n : ℕ) (g : R.truncation n ⟶ A), truncationOver R n ≫ g.hom = x := by
  obtain ⟨n, g, hg⟩ := R.exists_toTruncation_comp_eq
    (ObjectProperty.homMk x : R ⟶ (ArtinLocalAlg.toCompleteLocalAlg Λ k).obj A)
  exact ⟨n, g, congrArg InducedCategory.Hom.hom hg⟩

private theorem truncation_cancel {A : ArtinLocalAlg Λ k} {n : ℕ}
    {f g : R.truncation n ⟶ A}
    (h : truncationOver R n ≫ f.hom = truncationOver R n ≫ g.hom) : f = g := by
  apply ArtinLocalAlg.hom_ext
  ext a
  have hsurj : Function.Surjective (truncationOver R n).left.hom :=
    R.toTruncation_surjective n
  obtain ⟨r, rfl⟩ := hsurj a
  have hr := congrArg (fun φ : R.obj ⟶ A.obj ↦ φ.left.hom r) h
  simpa only [Over.comp_left, CommAlgCat.hom_comp, AlgHom.comp_apply] using hr

private theorem map_factorization_eq {A : ArtinLocalAlg Λ k} {m n : ℕ}
    (t : TruncationElements F R) (g : R.truncation n ⟶ A) (f : R.truncation m ⟶ A)
    (h : truncationOver R n ≫ g.hom = truncationOver R m ≫ f.hom) :
    F.obj.map g (t.val n) = F.obj.map f (t.val m) := by
  have hn : n ≤ max n m := le_max_left _ _
  have hm : m ≤ max n m := le_max_right _ _
  have heq : R.truncationMap hn ≫ g = R.truncationMap hm ≫ f := by
    apply truncation_cancel
    simpa only [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc,
      truncation_comp_hom] using h
  rw [← t.property hn, ← types_comp_apply, ← F.obj.map_comp, heq, F.obj.map_comp,
    types_comp_apply, t.property hm]

private noncomputable def evalAtFactorization (t : TruncationElements F R)
    {A : ArtinLocalAlg Λ k} (x : (prorep R.obj).obj.obj A) : F.obj.obj A :=
  F.obj.map (factorization x).choose_spec.choose (t.val (factorization x).choose)

private theorem evalAtFactorization_eq (t : TruncationElements F R) {A : ArtinLocalAlg Λ k}
    {x : (prorep R.obj).obj.obj A} {n : ℕ} (f : R.truncation n ⟶ A)
    (hf : truncationOver R n ≫ f.hom = x) :
    evalAtFactorization t x = F.obj.map f (t.val n) :=
  map_factorization_eq t _ f ((factorization x).choose_spec.choose_spec.trans hf.symm)

private noncomputable def ofTruncationElements (t : TruncationElements F R) : FormalElement F R :=
  ObjectProperty.homMk
    { app A := ↾fun x ↦ evalAtFactorization t x
      naturality A B f := by
        ext x
        obtain ⟨n, g, hg⟩ := factorization x
        have hg' : truncationOver R n ≫ (g ≫ f).hom = (prorep R.obj).obj.map f x := by
          rw [prorep_obj_map_apply, ObjectProperty.FullSubcategory.comp_hom,
            ← Category.assoc, hg]
        change evalAtFactorization t ((prorep R.obj).obj.map f x) =
          F.obj.map f (evalAtFactorization t x)
        rw [evalAtFactorization_eq t (g ≫ f) hg', evalAtFactorization_eq t g hg,
          F.obj.map_comp, types_comp_apply] }

/-- Giving a formal element over `R` is equivalent to giving a compatible family of elements
on its Artinian truncations. This is the set-valued case of Stacks Project, Tag 06HC. -/
noncomputable def truncationEquiv : FormalElement F R ≃ TruncationElements F R where
  toFun := toTruncationElements
  invFun := ofTruncationElements
  left_inv ξ := by
    apply ObjectProperty.hom_ext
    ext A x
    obtain ⟨n, g, hg⟩ := factorization x
    have hx : (prorep R.obj).obj.map g (R.truncationPoint n) = x :=
      (prorep_obj_map_apply _ _ _).trans hg
    change evalAtFactorization (toTruncationElements ξ) x = ξ.hom.app A x
    rw [evalAtFactorization_eq (toTruncationElements ξ) g hg, toTruncationElements_apply]
    simpa only [hx] using (ξ.hom.naturality_apply g (R.truncationPoint n)).symm
  right_inv t := by
    apply Subtype.ext
    funext n
    change evalAtFactorization t (A := R.truncation n) (R.truncationPoint n) = t.val n
    let f : R.truncation n ⟶ R.truncation n := 𝟙 _
    have hf : truncationOver R n ≫ f.hom = truncationOver R n := by
      simp [f]
    exact (evalAtFactorization_eq t f hf).trans (by simp [f])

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
  evalAtFactorization_eq t f ((prorep_obj_map_apply _ _ _).symm.trans hf)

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
theorem IsHull.of_isIso (ξ : FormalElement F R) [IsIso ξ] : IsHull ξ := by
  let ι := ObjectProperty.ι (IsPredeformationFunctor.{v} Λ k)
  have : IsIso (ξ.hom.app (dualNumbers Λ k)) :=
    NatIso.isIso_app_of_isIso (ι.map ξ) _
  exact ⟨IsSmoothMorphism.of_isIso ξ, (isIso_iff_bijective _).mp this⟩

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
theorem IsProrepresentable.isHull (h : IsProrepresentable F) :
    ∃ (R : CompleteLocalAlg Λ k) (ξ : FormalElement F R), IsHull ξ := by
  obtain ⟨R, ξ, hξ⟩ := (isProrepresentable_iff_exists_isIso F).mp h
  exact ⟨R, ξ, IsHull.of_isIso ξ⟩

end TauCeti.Deformation
