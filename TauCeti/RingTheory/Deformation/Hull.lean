/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.CompleteLocalAlg
public import TauCeti.RingTheory.Deformation.Smooth
public import TauCeti.RingTheory.Deformation.TangentMap
public import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.RingTheory.Kaehler.Finite

/-!
# Versal formal elements and hulls of predeformation functors

A complete local coefficient algebra `R` defines the functor `h_R` of maps into Artinian
coefficient algebras. A formal element of `F` over `R` is a map `h_R ⟶ F`. A hull is a smooth
such map that induces a bijection on tangent elements. An isomorphism `h_R ≅ F` gives a hull.

A formal element is equivalently a compatible family of elements on the truncations of `R`.
Every map from `R` to an Artinian algebra factors through a truncation. Two factorizations
become equal after passage to a common higher truncation, by surjectivity of the quotient map.

In the classical setting where `Λ → k` is surjective, Schlessinger's theorem characterises the
functors with a hull by the conditions (H1), (H2) and (H3), and the prorepresentable ones by
adding (H4), or equivalently as the deformation functors with finite-dimensional tangent space.
For arbitrary `Λ → k`, (H1) and (H2) remain necessary: (H1) descends along any versal formal
element, and a hull also gives (H2), since `h_R` satisfies it and the hull is injective on
tangent spaces. (H3) remains necessary when `Ω[k⁄Λ]` is finite over `k`, for instance when `k` is
essentially of finite type over `Λ`: then the tangent space `Der_Λ(R, k)` of `h_R` is
finite-dimensional, as `R` is Noetherian. Without that hypothesis (H3) can fail: for `Λ = ℚ` and
`k = ℚ(x₁, x₂, …)`, the functor `h_k` is its own hull, but `Der_ℚ(k, k)` is infinite-dimensional.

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
* `TauCeti.Deformation.CompleteLocalAlg.finiteDimensional_tangentSpace_prorep`: the tangent space
  `Der_Λ(R, k)` of `h_R` is finite-dimensional when `Ω[k⁄Λ]` is finite over `k`.
* `TauCeti.Deformation.IsHull.satisfiesH2`,
  `TauCeti.Deformation.IsHull.finiteDimensional_tangentSpace`: a functor with a hull satisfies
  Schlessinger's condition (H2), and (H3) when `Ω[k⁄Λ]` is finite over `k`; (H1) holds already
  for a versal formal element.
* `TauCeti.Deformation.IsProrepresentable.isDeformationFunctor`,
  `TauCeti.Deformation.IsProrepresentable.finiteDimensional_tangentSpace`: a prorepresentable
  functor satisfies (RS), and has a finite-dimensional tangent space when `Ω[k⁄Λ]` is finite
  over `k`.

## References

* [Stacks Project, Tag 06GX](https://stacks.math.columbia.edu/tag/06GX)
* [Stacks Project, Tag 06HC](https://stacks.math.columbia.edu/tag/06HC)
* [Stacks Project, Tag 06HR](https://stacks.math.columbia.edu/tag/06HR)
* [Stacks Project, Tag 06IY](https://stacks.math.columbia.edu/tag/06IY)
* [Stacks Project, Tag 06IV](https://stacks.math.columbia.edu/tag/06IV)
* [Stacks Project, Tag 06JB](https://stacks.math.columbia.edu/tag/06JB)
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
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

/-! ### Necessary conditions for a hull and for prorepresentability -/

section Conditions

open PredeformationFunctor

/-- The tangent space `T_{h_R} = Der_Λ(R, k)` of the functor `h_R` of a complete local coefficient
algebra `R` is finite-dimensional when `Ω[k⁄Λ]` is finite over `k`, for instance when `k` is
essentially of finite type over `Λ`, such as when `Λ → k` is surjective or finite. -/
instance CompleteLocalAlg.finiteDimensional_tangentSpace_prorep [Module.Finite k Ω[k⁄Λ]]
    (R : CompleteLocalAlg Λ k) : FiniteDimensional k (prorep R.obj).TangentSpace := by
  let : Algebra R.obj.left k := R.augmentation.toRingHom.toAlgebra
  have : IsScalarTower Λ R.obj.left k :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (R.augmentation.commutes c).symm
  -- `prorepTangentSpaceEquiv` describes the tangent space of `h_R` for `R` presented through its
  -- algebra structure over `k`; this presentation is isomorphic to `R.obj` by the identity.
  let e : Over.mk (CommAlgCat.ofHom (IsScalarTower.toAlgHom Λ R.obj.left k)) ≅ R.obj :=
    Over.isoMk (Iso.refl _) (by ext x; simp [RingHom.algebraMap_toAlgebra, augmentation_def])
  have : FiniteDimensional k (Derivation Λ R.obj.left k) :=
    KaehlerDifferential.finiteDimensional_derivation_of_surjective R.augmentation_surjective
      (IsNoetherian.noetherian _)
  have : FiniteDimensional k (prorep (Over.mk (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom Λ R.obj.left k)))).TangentSpace :=
    (prorepTangentSpaceEquiv R.obj.left).symm.finiteDimensional
  have hinv : Function.LeftInverse (tangentMap (prorepMap e.inv))
      (tangentMap (prorepMap e.hom)) := fun v ↦ by
    rw [← LinearMap.comp_apply, ← tangentMap_comp, ← prorepMap_comp, e.inv_hom_id, prorepMap_id,
      tangentMap_id, LinearMap.id_apply]
  exact Module.Finite.of_injective _ hinv.injective

/-- **A predeformation functor with a hull satisfies (H2)**: if `F` has a hull, the comparison map
`F(A' ×_k k[ε]) → F(A') × T_F` is bijective for every `A'`. Condition (H1) holds already for a
versal formal element (`TauCeti.Deformation.IsSmoothMorphism.satisfiesH1`). This is part of
Stacks Project, Lemma 90.15.2 (06IV). -/
theorem IsHull.satisfiesH2 {ξ : FormalElement F R} (h : IsHull ξ) : F.SatisfiesH2 := by
  -- Surjectivity is (H1), inherited from `h_R` along the smooth map `ξ`. For injectivity, two
  -- points with the same image lift to points of `h_R` agreeing on `A'` (by smoothness) and on
  -- `k[ε]` (by injectivity of `ξ` on tangent spaces), so they are equal by (H2) for `h_R`.
  have : F.SatisfiesH1 := h.isVersal.satisfiesH1
  refine ⟨fun A' ↦ ⟨fun x y hxy ↦ ?_, SatisfiesH1.surjective_fiberProductMap _ _
    isSmallExtension_toResidue_dualNumbers⟩⟩
  have h₁ : F.obj.map (pullbackFst _ _ _) x = F.obj.map (pullbackFst _ _ _) y := by
    rw [← fiberProductMap_fst, ← fiberProductMap_fst, hxy]
  have h₂ : F.obj.map (pullbackSnd _ _ _) x = F.obj.map (pullbackSnd _ _ _) y := by
    rw [← fiberProductMap_snd, ← fiberProductMap_snd, hxy]
  obtain ⟨u, rfl⟩ := h.isVersal.app_surjective _ x
  -- Lift `y` along the first projection, over the image of `u` in `h_R(A')`.
  have hfst : Function.Surjective (pullbackFst (toResidue A') (toResidue (dualNumbers Λ k))
      (toResidue_surjective _)).hom.left.hom := fun a ↦ by
    obtain ⟨b, hb⟩ := AlgHom.surjective_pullbackFst_of_surjective (toResidue A').hom.left.hom
      (toResidue (dualNumbers Λ k)).hom.left.hom (toResidue_surjective _) a
    exact ⟨b, (pullbackFst_hom_left_hom_apply _ _ _ b).trans hb⟩
  obtain ⟨v, hv, rfl⟩ := (isSmoothMorphism_iff_lifts ξ).mp h.isVersal _ hfst
    ((prorep R.obj).obj.map (pullbackFst _ _ _) u) y (by rw [ξ.hom.naturality_apply, h₁])
  -- The two lifts agree on `k[ε]`, as `ξ` is injective on tangent spaces.
  have hsnd : (prorep R.obj).obj.map (pullbackSnd _ _ _) u =
      (prorep R.obj).obj.map (pullbackSnd _ _ _) v :=
    h.bijective_tangent.injective (by rw [ξ.hom.naturality_apply, ξ.hom.naturality_apply, h₂])
  have huv : (prorep R.obj).fiberProductMap _ _ (toResidue_surjective _) u =
      (prorep R.obj).fiberProductMap _ _ _ v := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [fiberProductMap_fst, fiberProductMap_fst, hv]
    · rw [fiberProductMap_snd, fiberProductMap_snd, hsnd]
  rw [(SatisfiesH2.bijective_fiberProductMap A').injective huv]

/-- **A predeformation functor with a hull satisfies (H3)**: its tangent space is
finite-dimensional when `Ω[k⁄Λ]` is finite over `k`, as it is isomorphic to the tangent space
`Der_Λ(R, k)` of `h_R`. The instance argument `[F.SatisfiesH2]`, which provides the vector space
structure, always holds by `IsHull.satisfiesH2`. This is part of Stacks Project, Lemma 90.15.2
(06IV). -/
theorem IsHull.finiteDimensional_tangentSpace [Module.Finite k Ω[k⁄Λ]] [F.SatisfiesH2]
    {ξ : FormalElement F R} (h : IsHull ξ) : FiniteDimensional k F.TangentSpace :=
  h.tangentEquiv.finiteDimensional

/-- A prorepresentable predeformation functor satisfies the Rim–Schlessinger condition (RS), as
`h_R` does. Stacks Project, Example 90.16.10 (06JB). -/
theorem IsProrepresentable.isDeformationFunctor (h : IsProrepresentable F) :
    F.IsDeformationFunctor := by
  obtain ⟨R, ⟨e⟩⟩ := h
  exact .of_iso e

/-- A prorepresentable predeformation functor has a finite-dimensional tangent space when `Ω[k⁄Λ]`
is finite over `k`. The instance argument `[F.SatisfiesH2]`, which provides the vector space
structure, always holds by `IsProrepresentable.isDeformationFunctor`. -/
theorem IsProrepresentable.finiteDimensional_tangentSpace [Module.Finite k Ω[k⁄Λ]]
    [F.SatisfiesH2] (h : IsProrepresentable F) : FiniteDimensional k F.TangentSpace := by
  obtain ⟨R, ξ, hξ⟩ := h.exists_isHull
  exact hξ.finiteDimensional_tangentSpace

end Conditions

end TauCeti.Deformation
