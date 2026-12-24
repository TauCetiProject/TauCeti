/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Pullback maps of fixed-family Čech complexes

This file specializes `CategoryTheory.Functor.cechComplexPullbackAlong` to `Opens.map f` for a
continuous map `f`: refinement compatibility (also on homology), identity and composition
(`TopCat.Hom.cechComplexPullbackAlong_opens_map_id` and `_comp`) and `cechComplexRestrict`.
Inverses commute with refinements when the coefficient map induces Čech isomorphisms.

The refinement maps are those of the Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.CategoryTheory

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A]
  {X Y : TopCat.{u}} (f : X ⟶ Y) {ι : Type u} (U : ι → Opens Y)
  {P : Y.Presheaf A} {Q : X.Presheaf A}

namespace TopCat.Hom

/-- Taking inverse images of opens commutes with finite intersections indexed by a Čech tuple. -/
theorem isIso_piComparison_opens_map (n : ℕ) (a : Fin (n + 1) → ι) :
    IsIso (piComparison (Opens.map f) fun j ↦ U (a j)) := by
  -- Keep the bundled map abstract so typeclass search uses the preservation instance.
  infer_instance

/-- On each tuple, pullback followed by a refinement `φ` of the inverse-image family applies the
coefficient map on the tuple `φ.f ∘ a`, identifies the inverse image of the intersection with the
intersection of the inverse images, and restricts along the product of the `φ.φ (a j)`. -/
@[reassoc]
theorem cechComplexPullbackAlong_comp_cechComplexMap_f_π
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) {κ : Type u} {W : κ → Opens X}
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i))
    (n : ℕ) (a : Fin (n + 1) → κ) :
    (Functor.cechComplexPullbackAlong (Opens.map f) U Q
      (fun _ _ ↦ inferInstance) α ≫ cechComplexMap Q φ).f n ≫ Pi.π _ a =
      Pi.π _ (φ.f ∘ a) ≫ α.app (op (∏ᶜ fun j ↦ U (φ.f (a j)))) ≫
        Q.map (inv (piComparison (Opens.map f) fun j ↦ U (φ.f (a j)))).op ≫
          Q.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op := by
  -- compose the factor equations as terms, as the projections of the two complexes are only
  -- definitionally equal
  have h₁ := (Functor.cechComplexPullbackAlong (Opens.map f) U Q
    (fun _ _ ↦ inferInstance) α).f n ≫= cechComplexMap_f_π Q φ n a
  have h₂ := Functor.cechComplexPullbackAlong_f_π_assoc (Opens.map f) U Q
    (fun _ _ ↦ inferInstance) α n (φ.f ∘ a)
    (Q.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op)
  exact (Category.assoc _ _ _).trans (h₁.trans ((Category.assoc _ _ _).symm.trans
    (h₂.trans ((Category.assoc _ _ _).trans (_ ≫= Category.assoc _ _ _)))))

/-- The refinement of inverse-image families induced by a refinement `φ` of families of opens of
`Y`: it has the same index map, with each inclusion pulled back along `f`. -/
def comapRefinement {ι₁ ι₂ : Type u} {U₁ : ι₁ → Opens Y} {U₂ : ι₂ → Opens Y}
    (φ : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂) :
    FormalCoproduct.mk _ (fun i ↦ (Opens.map f).obj (U₁ i)) ⟶
      FormalCoproduct.mk _ (fun i ↦ (Opens.map f).obj (U₂ i)) :=
  ⟨φ.f, fun i ↦ (Opens.map f).map (φ.φ i)⟩

/-- Express the inverse-image refinement in the form used by the functorial Čech laws. -/
theorem comapRefinement_def {ι₁ ι₂ : Type u} {U₁ : ι₁ → Opens Y} {U₂ : ι₂ → Opens Y}
    (φ : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂) :
    comapRefinement f φ = ⟨φ.f, fun i ↦ (Opens.map f).map (φ.φ i)⟩ := (rfl)

/-- The inverse-image refinement has the index map of the original refinement. -/
@[simp]
theorem comapRefinement_f {ι₁ ι₂ : Type u} {U₁ : ι₁ → Opens Y} {U₂ : ι₂ → Opens Y}
    (φ : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂) :
    (comapRefinement f φ).f = φ.f := (rfl)

/-- The inverse-image refinement of the identity is the identity. -/
@[simp]
theorem comapRefinement_id {ι₁ : Type u} {U₁ : ι₁ → Opens Y} :
    comapRefinement f (𝟙 (FormalCoproduct.mk _ U₁)) = 𝟙 _ := (rfl)

/-- Taking inverse-image refinements respects composition of refinements. -/
@[simp]
theorem comapRefinement_comp {ι₁ ι₂ ι₃ : Type u} {U₁ : ι₁ → Opens Y} {U₂ : ι₂ → Opens Y}
    {U₃ : ι₃ → Opens Y} (φ : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂)
    (ψ : FormalCoproduct.mk _ U₂ ⟶ FormalCoproduct.mk _ U₃) :
    comapRefinement f (φ ≫ ψ) = comapRefinement f φ ≫ comapRefinement f ψ := (rfl)

/-- When the coefficient map induces isomorphisms on the Čech complexes of both families, the
inverse of pullback on homology commutes with refinement and its inverse-image refinement. -/
@[reassoc]
theorem inv_homologyMap_cechComplexPullbackAlong_comp [CategoryWithHomology A] (n : ℕ)
    {κ : Type u} {V : κ → Opens Y} (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)
    [IsIso ((cechComplexFunctor U).map α)] [IsIso ((cechComplexFunctor V).map α)] :
    inv (HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map f) U Q
      (fun _ _ ↦ inferInstance) α) n) ≫
        HomologicalComplex.homologyMap (cechComplexMap P φ) n =
      HomologicalComplex.homologyMap (cechComplexMap Q (comapRefinement f φ)) n ≫
        inv (HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map f) V Q
          (fun _ _ ↦ inferInstance) α) n) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (HomologicalComplex.homologyMap · n)
    (Functor.cechComplexMap_comp_cechComplexPullbackAlong (Opens.map f) V Q
      (fun _ _ ↦ inferInstance) φ (fun _ _ ↦ inferInstance) α)

/-- **Refinements commute with pullback on cohomology.** Let `r` refine a family `U₂` of opens of
`Y` to a family `U₁`, and let `a` and `b` refine `f⁻¹ U₁` and `f⁻¹ U₂` by the same family `W`. Then
pulling back along `f` and refining by `a` agrees on cohomology with refining by `r`, pulling back
and refining by `b`, since `a` and `b ≫ f⁻¹ r` are homotopic refinements. -/
theorem homologyMap_cechComplexPullbackAlong_comp_cechComplexMap [CategoryWithHomology A] (n : ℕ)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) {ν₁ ν₂ κ : Type u} {U₁ : ν₁ → Opens Y}
    {U₂ : ν₂ → Opens Y} {W : κ → Opens X} (r : FormalCoproduct.mk _ U₂ ⟶ FormalCoproduct.mk _ U₁)
    (a : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U₁ i))
    (b : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U₂ i)) :
    HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map f) U₁ Q
      (fun _ _ ↦ inferInstance) α ≫ cechComplexMap Q a) n =
      HomologicalComplex.homologyMap
        (cechComplexMap P r ≫ Functor.cechComplexPullbackAlong (Opens.map f) U₂ Q
          (fun _ _ ↦ inferInstance) α ≫ cechComplexMap Q b) n := by
  rw [Functor.cechComplexMap_comp_cechComplexPullbackAlong_assoc (Opens.map f) U₂ Q
    (fun _ _ ↦ inferInstance) r (fun _ _ ↦ inferInstance) α, ← cechComplexMap_comp]
  exact ((cechComplexMapHomotopy Q a (b ≫ comapRefinement f r)).compLeft _).homologyMap_eq n

/-- **Pullback along the identity.** Pulling back along the identity of `X`, with the canonical
identification `𝟙_* P ≅ P` as coefficient morphism, is the identity of the Čech complex. -/
@[simp]
theorem cechComplexPullbackAlong_opens_map_id (U : ι → Opens X) (P : X.Presheaf A) :
    Functor.cechComplexPullbackAlong (Opens.map (𝟙 X)) U P
      (fun _ _ ↦ inferInstance) (TopCat.Presheaf.Pushforward.id P).inv =
      𝟙 ((cechComplexFunctor U).obj P) := by
  have hcoeff : (TopCat.Presheaf.Pushforward.id P).inv = 𝟙 P := by
    ext W
    rw [TopCat.Presheaf.Pushforward.id_inv_app, NatTrans.id_app]
  refine (congrArg (Functor.cechComplexPullbackAlong (Opens.map (𝟙 X)) U P
    (fun _ _ ↦ inferInstance)) hcoeff).trans ?_
  exact (Functor.cechComplexPullbackAlong_id U (𝟙 P)).trans ((cechComplexFunctor U).map_id P)

/-- **Pullback along a composite.** For continuous maps `f : X ⟶ Y` and `g : Y ⟶ Z` and coefficient
morphisms `β : T ⟶ g_* P` and `α : P ⟶ f_* Q`, pulling back along `f ≫ g` with the composite
coefficient morphism `T ⟶ g_* f_* Q ≅ (f ≫ g)_* Q` is pulling back along `g` and then along `f`. -/
theorem cechComplexPullbackAlong_opens_map_comp {Z : TopCat.{u}} (g : Y ⟶ Z) (V : ι → Opens Z)
    {T : Z.Presheaf A} (β : T ⟶ (TopCat.Presheaf.pushforward A g).obj P)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    Functor.cechComplexPullbackAlong (Opens.map (f ≫ g)) V Q (fun _ _ ↦ inferInstance)
        (β ≫ (TopCat.Presheaf.pushforward A g).map α ≫
          (TopCat.Presheaf.Pushforward.comp f g Q).inv) =
      Functor.cechComplexPullbackAlong (Opens.map g) V P
        (fun _ _ ↦ inferInstance) β ≫ Functor.cechComplexPullbackAlong (Opens.map f)
        (fun i ↦ (Opens.map g).obj (V i)) Q (fun _ _ ↦ inferInstance) α := by
  have hcoeff : β ≫ (TopCat.Presheaf.pushforward A g).map α ≫
        (TopCat.Presheaf.Pushforward.comp f g Q).inv =
      β ≫ Functor.whiskerLeft (Opens.map g).op α := by
    ext W
    simp only [NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app',
      TopCat.Presheaf.Pushforward.comp_inv_app, Functor.whiskerLeft_app]
    exact β.app W ≫= Category.comp_id (α.app ((Opens.map g).op.obj W))
  refine (congrArg (Functor.cechComplexPullbackAlong (Opens.map (f ≫ g)) V Q
    (fun _ _ ↦ inferInstance)) hcoeff).trans ?_
  exact Functor.cechComplexPullbackAlong_comp (Opens.map g) V P (fun _ _ ↦ inferInstance)
    (Opens.map f) (fun _ _ ↦ inferInstance) β α

/-- A commutative square of coefficient maps induces a commutative square of pullback maps
followed by a refinement of the inverse-image family. -/
theorem cechComplexPullbackAlong_comp_cechComplexMap_naturality {P' : Y.Presheaf A}
    {Q' : X.Presheaf A} (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)
    (α' : P' ⟶ (TopCat.Presheaf.pushforward A f).obj Q')
    (β : P ⟶ P') (γ : Q ⟶ Q')
    (h : β ≫ α' = α ≫ (TopCat.Presheaf.pushforward A f).map γ) {κ : Type u} {W : κ → Opens X}
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i)) :
    (cechComplexFunctor U).map β ≫ Functor.cechComplexPullbackAlong (Opens.map f) U Q'
      (fun _ _ ↦ inferInstance) α' ≫ cechComplexMap Q' φ =
      (Functor.cechComplexPullbackAlong (Opens.map f) U Q
        (fun _ _ ↦ inferInstance) α ≫ cechComplexMap Q φ) ≫ (cechComplexFunctor W).map γ := by
  rw [Functor.cechComplexPullbackAlong_naturality_assoc (Opens.map f) U Q
      (fun _ _ ↦ inferInstance) α α' β γ h, Category.assoc,
    cechComplexMap_naturality]

end TopCat.Hom

namespace TopologicalSpace.Opens

open TopCat.Hom

/-- Restrict the Čech complex of a presheaf to an open subspace. The presheaf on the subspace
is evaluated by regarding each of its opens as an open of the ambient space. -/
def cechComplexRestrict (W : Opens X) (U : ι → Opens X) (P : X.Presheaf A) :
    (cechComplexFunctor U).obj P ⟶
      (cechComplexFunctor (fun i ↦ (Opens.map W.inclusion').obj (U i))).obj
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  Functor.cechComplexPullbackAlong (Opens.map W.inclusion') U
    (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) (fun _ _ ↦ inferInstance)
    (Functor.whiskerRight (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) P)

/-- Open restriction is pullback along the inclusion, with its canonical coefficient map. -/
theorem cechComplexRestrict_eq (W : Opens X) (U : ι → Opens X) (P : X.Presheaf A) :
    cechComplexRestrict W U P = Functor.cechComplexPullbackAlong (Opens.map W.inclusion') U
    (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) (fun _ _ ↦ inferInstance)
      (Functor.whiskerRight (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) P) :=
  (rfl)

/-- A tuple coordinate of open restriction is the usual restriction along the inclusion of
the corresponding intersection in the open subspace into the ambient intersection. -/
@[simp, reassoc]
theorem cechComplexRestrict_f_π (W : Opens X) (U : ι → Opens X) (P : X.Presheaf A)
    (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechComplexRestrict W U P).f n ≫
        Pi.π (fun b : Fin (n + 1) → ι ↦ P.obj (op
          (W.isOpenEmbedding.isOpenMap.functor.obj
            (∏ᶜ fun j ↦ (Opens.map W.inclusion').obj (U (b j)))))) a =
      Pi.π _ a ≫ P.map
        (W.isOpenEmbedding.isOpenMap.functor.map
            (inv (piComparison (Opens.map W.inclusion') (fun j ↦ U (a j)))) ≫
          W.isOpenEmbedding.isOpenMap.adjunction.counit.app (∏ᶜ fun j ↦ U (a j))).op := by
  refine (Functor.cechComplexPullbackAlong_f_π (Opens.map W.inclusion') U
    (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) (fun _ _ ↦ inferInstance)
    (Functor.whiskerRight (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) P)
    n a).trans ?_
  exact (_ ≫= (P.map_comp _ _).symm)

/-- Restricting a cover and refining it commute as cochain maps. -/
@[reassoc]
theorem cechComplexMap_comp_cechComplexRestrict (W : Opens X) (U : ι → Opens X)
    (P : X.Presheaf A) {κ : Type u} {V : κ → Opens X}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechComplexMap P φ ≫ cechComplexRestrict W U P =
      cechComplexRestrict W V P ≫
        cechComplexMap (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P)
          (comapRefinement W.inclusion' φ) :=
  Functor.cechComplexMap_comp_cechComplexPullbackAlong (Opens.map W.inclusion') U
    (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) (fun _ _ ↦ inferInstance)
    φ (fun _ _ ↦ inferInstance)
    (Functor.whiskerRight (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) P)

/-- Restricting a cover commutes with the homotopy between the maps induced by two actual
refinements. -/
@[reassoc]
theorem cechComplexRestrict_f_comp_cechComplexMapHomotopy_hom (W : Opens X) (U : ι → Opens X)
    (P : X.Presheaf A) {κ : Type u} {V : κ → Opens X}
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (i j : ℕ) :
    (cechComplexRestrict W V P).f i ≫
        (cechComplexMapHomotopy (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P)
          (comapRefinement W.inclusion' φ) (comapRefinement W.inclusion' ψ)).hom i j =
      (cechComplexMapHomotopy P φ ψ).hom i j ≫ (cechComplexRestrict W U P).f j :=
  Functor.cechComplexPullbackAlong_f_comp_cechComplexMapHomotopy_hom (Opens.map W.inclusion') U
    (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) (fun _ _ ↦ inferInstance)
    φ ψ (fun _ _ ↦ inferInstance)
    (Functor.whiskerRight (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) P) i j

end TopologicalSpace.Opens
