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

For a continuous map `f : X ⟶ Y` and a morphism of presheaves `α : P ⟶ f_* Q`,
`TopCat.Hom.cechComplexPullback` sends the Čech complex of `P` for a family `U` to the Čech
complex of `Q` for the inverse-image family. It uses the native tuple complex,
including repeated indices and empty intersections. No covering condition is needed. On each
tuple it applies the coefficient map (`TopCat.Hom.cechComplexPullback_f_π`), also when followed by
a refinement of the inverse-image family
(`TopCat.Hom.cechComplexPullback_comp_cechComplexMap_f_π`).

The map commutes with actual refinement functions, with the homotopies between the maps
induced by two refinement functions, and with coefficient morphisms, and it is an isomorphism when
the coefficient morphism is (`TopCat.Hom.isIso_cechComplexPullback`). Its inverse on homology then
also commutes with refinement maps (`TopCat.Hom.inv_homologyMap_cechComplexPullback_comp`).
Consequently, restriction to an open subspace can be performed before or after a
refinement. `TopologicalSpace.Opens.cechComplexRestrict` is this restriction map, with the
presheaf on the subspace obtained by evaluating on its open subsets regarded as opens of the
ambient space. These chain maps supply restriction maps before taking cover colimits.

On homology, refining an inverse-image family after pulling back agrees with refining first, then
pulling back and refining by any other map from the same family
(`TopCat.Hom.homologyMap_cechComplexPullback_comp_cechComplexMap`).

Pullback is functorial: along the identity, with the canonical identification `𝟙_* P ≅ P`, it is
the identity (`TopCat.Hom.cechComplexPullback_id`), and along a composite `f ≫ g` it is the
pullback along `g` followed by the pullback along `f` of the inverse-image family
(`TopCat.Hom.cechComplexPullback_comp`).

The construction uses `TauCeti.CategoryTheory.cechComplexCompIso`, and the refinement
maps are those of the Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY).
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

/-- The map of tuple Čech complexes induced by a continuous map and a morphism
`P ⟶ f_* Q`. The inverse-image family has the same index type as the original family. -/
def cechComplexPullback (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    (cechComplexFunctor U).obj P ⟶
      (cechComplexFunctor (fun i ↦ (Opens.map f).obj (U i))).obj Q :=
  (cechComplexFunctor U).map α ≫
    (cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)).inv

/-- The pullback map is the coefficient map followed by the inverse of the comparison between
inverse images of intersections and intersections of inverse images. -/
theorem cechComplexPullback_def (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    cechComplexPullback f U α =
      (cechComplexFunctor U).map α ≫
        (cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)).inv :=
  (rfl)

/-- The pullback map is characterized by the coefficient map and the canonical comparison
between inverse images of intersections and intersections of inverse images. -/
@[reassoc (attr := simp)]
private theorem cechComplexPullback_comp_comparison
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    cechComplexPullback f U α ≫
        (cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)).hom =
      (cechComplexFunctor U).map α := by
  simp [cechComplexPullback]

/-- On each tuple, pullback applies the coefficient map and identifies the inverse image of
the intersection with the intersection of the inverse images. -/
@[simp, reassoc]
theorem cechComplexPullback_f_π
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)
    (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechComplexPullback f U α).f n ≫
        Pi.π (fun b : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ (Opens.map f).obj (U (b j))))) a =
      Pi.π _ a ≫ α.app (op (∏ᶜ fun j ↦ U (a j))) ≫
        Q.map (inv (piComparison (Opens.map f) (fun j ↦ U (a j)))).op := by
  let e := cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)
  have ht : (cechComplexPullback f U α).f n ≫ e.hom.f n =
      ((cechComplexFunctor U).map α).f n :=
    congrArg (fun z ↦ z.f n) (cechComplexPullback_comp_comparison f U α)
  have hπ := cechComplexCompIso_hom_f_π (Opens.map f) U Q (fun _ _ ↦ inferInstance) n a
  -- The tuple projections use native Čech term wrappers. Composing their equations as terms
  -- avoids unfolding these wrappers during rewriting.
  have hl := (Category.assoc _ _ _).trans
    (((cechComplexPullback f U α).f n) ≫= hπ.symm)
  have h := hl.trans ((Category.assoc _ _ _).symm.trans (ht =≫ Pi.π _ a))
  apply (cancel_mono (Q.map (piComparison (Opens.map f) (fun j ↦ U (a j))).op)).mp
  refine h.trans ((cechComplexFunctor_map_f_π U P α n a).trans ?_)
  have hc : Q.map (inv (piComparison (Opens.map f) (fun j ↦ U (a j)))).op ≫
      Q.map (piComparison (Opens.map f) (fun j ↦ U (a j))).op = 𝟙 _ := by
    rw [← Q.map_comp, ← op_comp, IsIso.hom_inv_id, op_id, Q.map_id]
  exact ((Category.assoc _ _ _).trans <| (Pi.π _ a ≫=
    ((Category.assoc _ _ _).trans ((α.app _ ≫= hc).trans (Category.comp_id _))))).symm

/-- On each tuple, pullback followed by a refinement `φ` of the inverse-image family applies the
coefficient map on the tuple `φ.f ∘ a`, identifies the inverse image of the intersection with the
intersection of the inverse images, and restricts along the product of the `φ.φ (a j)`. -/
@[reassoc]
theorem cechComplexPullback_comp_cechComplexMap_f_π
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) {κ : Type u} {W : κ → Opens X}
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i))
    (n : ℕ) (a : Fin (n + 1) → κ) :
    (cechComplexPullback f U α ≫ cechComplexMap Q φ).f n ≫ Pi.π _ a =
      Pi.π _ (φ.f ∘ a) ≫ α.app (op (∏ᶜ fun j ↦ U (φ.f (a j)))) ≫
        Q.map (inv (piComparison (Opens.map f) fun j ↦ U (φ.f (a j)))).op ≫
          Q.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op := by
  -- compose the factor equations as terms, as the projections of the two complexes are only
  -- definitionally equal
  have h₁ := (cechComplexPullback f U α).f n ≫= cechComplexMap_f_π Q φ n a
  have h₂ := cechComplexPullback_f_π_assoc f U α n (φ.f ∘ a)
    (Q.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op)
  exact (Category.assoc _ _ _).trans (h₁.trans ((Category.assoc _ _ _).symm.trans
    (h₂.trans ((Category.assoc _ _ _).trans (_ ≫= Category.assoc _ _ _)))))

/-- Pullback along an isomorphism of coefficients is an isomorphism of Čech complexes. -/
instance isIso_cechComplexPullback (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) [IsIso α] :
    IsIso (cechComplexPullback f U α) := by
  rw [cechComplexPullback]
  infer_instance

/-- The refinement of inverse-image families induced by a refinement `φ` of families of opens of
`Y`: it has the same index map, with each inclusion pulled back along `f`. -/
def comapRefinement {ι₁ ι₂ : Type u} {U₁ : ι₁ → Opens Y} {U₂ : ι₂ → Opens Y}
    (φ : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂) :
    FormalCoproduct.mk _ (fun i ↦ (Opens.map f).obj (U₁ i)) ⟶
      FormalCoproduct.mk _ (fun i ↦ (Opens.map f).obj (U₂ i)) :=
  ⟨φ.f, fun i ↦ (Opens.map f).map (φ.φ i)⟩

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

/-- Pullback commutes with every actual refinement, not just with its induced cohomology map. -/
@[reassoc]
theorem cechComplexMap_comp_cechComplexPullback {κ : Type u} {V : κ → Opens Y}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    cechComplexMap P φ ≫ cechComplexPullback f U α =
      cechComplexPullback f V α ≫ cechComplexMap Q (comapRefinement f φ) := by
  rw [← cancel_mono (cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)).hom]
  simp only [Category.assoc, cechComplexPullback_comp_comparison]
  have h := cechComplexMap_comp_cechComplexCompIso_hom (Opens.map f) U Q
    (fun _ _ ↦ inferInstance) φ (fun _ _ ↦ inferInstance)
  exact (cechComplexMap_naturality P α φ).symm.trans <|
    ((cechComplexPullback_comp_comparison f V α =≫ _).symm.trans <|
      (Category.assoc _ _ _).trans (cechComplexPullback f V α ≫= h.symm))

/-- Pullback carries the homotopy between the maps induced by two actual refinements
(`TauCeti.CategoryTheory.cechComplexMapHomotopy`) to the homotopy between the maps induced by the
inverse-image refinements. -/
@[reassoc]
theorem cechComplexPullback_f_comp_cechComplexMapHomotopy_hom {κ : Type u} {V : κ → Opens Y}
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) (i j : ℕ) :
    (cechComplexPullback f V α).f i ≫
        (cechComplexMapHomotopy Q (comapRefinement f φ) (comapRefinement f ψ)).hom i j =
      (cechComplexMapHomotopy P φ ψ).hom i j ≫ (cechComplexPullback f U α).f j := by
  rw [← cancel_mono ((cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)).hom.f j),
    Category.assoc, Category.assoc, comapRefinement, comapRefinement,
    cechComplexMapHomotopy_hom_comp_cechComplexCompIso_hom _ _ _ _ _ _ (fun _ _ ↦ inferInstance),
    ← Category.assoc, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
    cechComplexPullback_comp_comparison, cechComplexPullback_comp_comparison]
  exact cechComplexMapHomotopy_hom_naturality P α φ ψ i j

/-- When the coefficient map is an isomorphism, the inverse of pullback on homology commutes with
the maps induced by an actual refinement and by its inverse-image refinement. -/
@[reassoc]
theorem inv_homologyMap_cechComplexPullback_comp [CategoryWithHomology A] (n : ℕ)
    {κ : Type u} {V : κ → Opens Y} (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) [IsIso α] :
    inv (HomologicalComplex.homologyMap (cechComplexPullback f U α) n) ≫
        HomologicalComplex.homologyMap (cechComplexMap P φ) n =
      HomologicalComplex.homologyMap (cechComplexMap Q (comapRefinement f φ)) n ≫
        inv (HomologicalComplex.homologyMap (cechComplexPullback f V α) n) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    cechComplexMap_comp_cechComplexPullback]

/-- **Refinements commute with pullback on cohomology.** Let `r` refine a family `U₂` of opens of
`Y` to a family `U₁`, and let `a` and `b` refine `f⁻¹ U₁` and `f⁻¹ U₂` by the same family `W`. Then
pulling back along `f` and refining by `a` agrees on cohomology with refining by `r`, pulling back
and refining by `b`, since `a` and `b ≫ f⁻¹ r` are homotopic refinements. -/
theorem homologyMap_cechComplexPullback_comp_cechComplexMap [CategoryWithHomology A] (n : ℕ)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) {ν₁ ν₂ κ : Type u} {U₁ : ν₁ → Opens Y}
    {U₂ : ν₂ → Opens Y} {W : κ → Opens X} (r : FormalCoproduct.mk _ U₂ ⟶ FormalCoproduct.mk _ U₁)
    (a : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U₁ i))
    (b : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U₂ i)) :
    HomologicalComplex.homologyMap (cechComplexPullback f U₁ α ≫ cechComplexMap Q a) n =
      HomologicalComplex.homologyMap
        (cechComplexMap P r ≫ cechComplexPullback f U₂ α ≫ cechComplexMap Q b) n := by
  rw [cechComplexMap_comp_cechComplexPullback_assoc, ← cechComplexMap_comp]
  exact ((cechComplexMapHomotopy Q a (b ≫ comapRefinement f r)).compLeft _).homologyMap_eq n

/-- A commutative square of coefficient maps induces a commutative square of pullback maps. -/
@[reassoc]
theorem cechComplexPullback_naturality {P' : Y.Presheaf A} {Q' : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)
    (α' : P' ⟶ (TopCat.Presheaf.pushforward A f).obj Q')
    (β : P ⟶ P') (γ : Q ⟶ Q')
    (h : β ≫ α' = α ≫ (TopCat.Presheaf.pushforward A f).map γ) :
    (cechComplexFunctor U).map β ≫ cechComplexPullback f U α' =
      cechComplexPullback f U α ≫
        (cechComplexFunctor (fun i ↦ (Opens.map f).obj (U i))).map γ := by
  rw [← cancel_mono (cechComplexCompIso (Opens.map f) U Q' (fun _ _ ↦ inferInstance)).hom]
  simp only [Category.assoc, cechComplexPullback_comp_comparison,
    cechComplexFunctor_map_comp_cechComplexCompIso_hom,
    cechComplexPullback_comp_comparison_assoc]
  exact ((cechComplexFunctor U).map_comp β α').symm.trans
    ((congrArg (cechComplexFunctor U).map h).trans ((cechComplexFunctor U).map_comp _ _))

/-- **Pullback along the identity.** Pulling back along the identity of `X`, with the canonical
identification `𝟙_* P ≅ P` as coefficient morphism, is the identity of the Čech complex. -/
@[simp]
theorem cechComplexPullback_id (U : ι → Opens X) (P : X.Presheaf A) :
    cechComplexPullback (𝟙 X) U (TopCat.Presheaf.Pushforward.id P).inv =
      𝟙 ((cechComplexFunctor U).obj P) := by
  ext n : 1
  refine Pi.hom_ext (f := fun b : Fin (n + 1) → ι ↦
    P.obj (op (∏ᶜ fun j ↦ (Opens.map (𝟙 X)).obj (U (b j))))) _ _ fun a ↦ ?_
  refine (cechComplexPullback_f_π (𝟙 X) U _ n a).trans ?_
  -- the comparison map is an endomorphism in the thin category of opens
  have h : inv (piComparison (Opens.map (𝟙 X)) fun j ↦ U (a j)) = 𝟙 _ := Subsingleton.elim _ _
  simp only [TopCat.Presheaf.Pushforward.id_inv_app, h, HomologicalComplex.id_f]
  -- the inverse image of an open under `𝟙 X` is the open itself only up to unfolding, so the
  -- identity laws are composed as terms
  exact (_ ≫= ((Category.id_comp _).trans ((congrArg P.map op_id).trans (P.map_id _)))).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Pullback along a composite.** For continuous maps `f : X ⟶ Y` and `g : Y ⟶ Z` and coefficient
morphisms `β : T ⟶ g_* P` and `α : P ⟶ f_* Q`, pulling back along `f ≫ g` with the composite
coefficient morphism `T ⟶ g_* f_* Q ≅ (f ≫ g)_* Q` is pulling back along `g` and then along `f`. -/
theorem cechComplexPullback_comp {Z : TopCat.{u}} (g : Y ⟶ Z) (V : ι → Opens Z)
    {T : Z.Presheaf A} (β : T ⟶ (TopCat.Presheaf.pushforward A g).obj P)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    cechComplexPullback (f ≫ g) V
        (β ≫ (TopCat.Presheaf.pushforward A g).map α ≫
          (TopCat.Presheaf.Pushforward.comp f g Q).inv) =
      cechComplexPullback g V β ≫ cechComplexPullback f (fun i ↦ (Opens.map g).obj (V i)) α := by
  ext n : 1
  refine Pi.hom_ext (f := fun b : Fin (n + 1) → ι ↦
    Q.obj (op (∏ᶜ fun j ↦ (Opens.map f).obj ((Opens.map g).obj (V (b j)))))) _ _ fun a ↦ ?_
  refine (cechComplexPullback_f_π (f ≫ g) V _ n a).trans ?_
  have hf := cechComplexPullback_f_π f (fun i ↦ (Opens.map g).obj (V i)) α n a
  have hg := cechComplexPullback_f_π_assoc g V β n a
    (α.app (op (∏ᶜ fun j ↦ (Opens.map g).obj (V (a j)))) ≫
      Q.map (inv (piComparison (Opens.map f) fun j ↦ (Opens.map g).obj (V (a j)))).op)
  -- The tuple projections of the three complexes agree only up to unfolding the Čech term
  -- wrappers, so the factor equations are composed as terms.
  refine Eq.trans ?_ ((HomologicalComplex.comp_f _ _ n =≫ _).trans ((Category.assoc _ _ _).trans
    ((cechComplexPullback g V β).f n ≫= hf))).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans hg).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Pi.π _ a ≫= ?_
  simp only [CategoryTheory.NatTrans.comp_app, TopCat.Presheaf.Pushforward.comp_inv_app,
    TopCat.Presheaf.pushforward_map_app']
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine β.app _ ≫= ?_
  -- the remaining restriction maps are parallel morphisms in the thin category of opens
  exact ((Category.comp_id _ =≫ _).trans (α.app _ ≫= ((congrArg Q.map (Subsingleton.elim _ _)).trans
    (Q.map_comp _ _)))).trans (α.naturality_assoc _ _).symm

/-- A commutative square of coefficient maps induces a commutative square of pullback maps
followed by a refinement of the inverse-image family. -/
theorem cechComplexPullback_comp_cechComplexMap_naturality {P' : Y.Presheaf A}
    {Q' : X.Presheaf A} (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)
    (α' : P' ⟶ (TopCat.Presheaf.pushforward A f).obj Q')
    (β : P ⟶ P') (γ : Q ⟶ Q')
    (h : β ≫ α' = α ≫ (TopCat.Presheaf.pushforward A f).map γ) {κ : Type u} {W : κ → Opens X}
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i)) :
    (cechComplexFunctor U).map β ≫ cechComplexPullback f U α' ≫ cechComplexMap Q' φ =
      (cechComplexPullback f U α ≫ cechComplexMap Q φ) ≫ (cechComplexFunctor W).map γ := by
  rw [cechComplexPullback_naturality_assoc f U α α' β γ h, Category.assoc,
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
  cechComplexPullback W.inclusion' U
    (Functor.whiskerRight (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) P)

/-- Open restriction is pullback along the inclusion, with its canonical coefficient map. -/
theorem cechComplexRestrict_eq (W : Opens X) (U : ι → Opens X) (P : X.Presheaf A) :
    cechComplexRestrict W U P = cechComplexPullback W.inclusion' U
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
  refine (cechComplexPullback_f_π W.inclusion' U (P := P)
    (Q := W.isOpenEmbedding.isOpenMap.functor.op ⋙ P)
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
  cechComplexMap_comp_cechComplexPullback W.inclusion' U φ _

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
  cechComplexPullback_f_comp_cechComplexMapHomotopy_hom W.inclusion' U φ ψ _ i j

end TopologicalSpace.Opens

namespace TopCat.Hom

variable [HasZeroObject A]

/-- Pullback is compatible with the Čech augmentation and the map on global sections. -/
@[reassoc]
theorem cechAugmentation_comp_cechComplexPullback
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    cechAugmentation U isTerminalTop P ≫ cechComplexPullback f U α =
      (CochainComplex.single₀ A).map (α.app (op ⊤)) ≫
        cechAugmentation (fun i ↦ (Opens.map f).obj (U i)) isTerminalTop Q := by
  rw [← cancel_mono (cechComplexCompIso (Opens.map f) U Q (fun _ _ ↦ inferInstance)).hom]
  simp only [Category.assoc, cechComplexPullback_comp_comparison]
  have h := cechAugmentation_comp_cechComplexCompIso_hom (Opens.map f) U Q
    (fun _ _ ↦ inferInstance) isTerminalTop isTerminalTop
  exact (cechAugmentation_naturality U isTerminalTop P α).trans <|
    (((CochainComplex.single₀ A).map (α.app (op ⊤)) ≫= h.symm).trans
      (Category.assoc _ _ _).symm)

end TopCat.Hom
