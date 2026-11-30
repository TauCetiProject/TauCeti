/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Functoriality

/-!
# Čech cohomology of a pushforward along a closed embedding

Let `f : X ⟶ Y` be a closed embedding of a nonempty space `X`, or more generally an inducing map
with closed range, and `Q` a presheaf on `X`. The Čech cohomology of the pushforward `f_* Q` on
`Y` is the Čech cohomology of `Q` on `X`, in every degree: pullback along `f`
(`TopCat.Hom.cechCohomologyPullback`) is an isomorphism `Hⁿ(Y, f_* Q) ≅ Hⁿ(X, Q)`
(`TauCeti.Topology.cechCohomologyPushforwardIso`). No separation, compactness or sheaf condition
is needed. For instance, cohomology on a component of a nodal curve, pushed forward to the
curve, is computed on the component.

For a cover `U` of `Y`, the Čech complex of `f_* Q` for `U` is the Čech complex of `Q` for the
inverse-image family `f⁻¹ U`, so the pullback is computed cover by cover. Its inverse extends
covers of `X` to covers of `Y`: a point-neighborhood cover `V` of `X` gives the cover of `Y`
assigning to a point `f x` of the range the open `f (V x) ∪ (range f)ᶜ`, and to a point outside
the range the open complement of the range. Since `f` is inducing, the inverse image of this
cover is `V` together with empty members, so the two have the same Čech cohomology.

The space `X` must be nonempty: if `X` is empty and `Y` is a point, the degree `0` Čech cohomology
of `f_* Q` is `Q(∅)`, while every Čech cohomology group on the empty space vanishes.

## Main results

* `TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range`: for an inducing map
  with closed range and an isomorphism of coefficients `P ≅ f_* Q`, the pullback
  `Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` is an isomorphism.
* `TauCeti.Topology.cechCohomologyPushforwardIso`: the isomorphism `Hⁿ(Y, f_* Q) ≅ Hⁿ(X, Q)`,
  natural in `Q` (`TauCeti.Topology.cechCohomologyPushforwardIso_hom_naturality`).

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Lemma III.2.10, for the corresponding statement in sheaf cohomology.
* The Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY), for refinement maps of Čech
  complexes.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite _root_.Topology
open TauCeti.CategoryTheory TauCeti.Topology

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A]
  [CategoryWithHomology A] {X Y : TopCat.{u}}

namespace TopCat.Hom

section Extension

variable {f : X ⟶ Y} (hf : IsInducing f) (hr : IsClosed (Set.range f))

/-- The open `f V ∪ (range f)ᶜ` of `Y` extending an open `V` of `X`. -/
private def extendOpen (V : Opens X) : Opens Y :=
  ⟨f '' V ∪ (Set.range f)ᶜ, by
    obtain ⟨O, hO, hOV⟩ := hf.isOpen_iff.1 V.isOpen
    have h : f '' V ∪ (Set.range f)ᶜ = O ∪ (Set.range f)ᶜ := by
      rw [← hOV, Set.image_preimage_eq_inter_range]
      ext y
      by_cases hy : y ∈ Set.range f <;> simp [hy]
    exact h ▸ hO.union hr.isOpen_compl⟩

/-- The inverse image of the extended open is the original open. -/
private theorem map_extendOpen (V : Opens X) : (Opens.map f).obj (extendOpen hf hr V) = V := by
  obtain ⟨O, -, hOV⟩ := hf.isOpen_iff.1 V.isOpen
  refine Opens.ext ?_
  rw [Opens.map_coe, extendOpen, Opens.coe_mk, Set.preimage_union, Set.preimage_compl,
    Set.preimage_range, Set.compl_univ, Set.union_empty, ← hOV, Set.preimage_image_preimage]

variable [Nonempty X]

/-- The cover of `Y` extending a point-neighborhood cover `V` of `X`: the point `y` is assigned the
extension of the open of `V` at a preimage of `y`, if there is one. -/
private def extendCover (V : PointOpenCover X) : PointOpenCover Y where
  opens y := extendOpen hf hr (V.opens (Function.invFun f y))
  mem_opens y := by
    by_cases hy : y ∈ Set.range f
    · exact Or.inl ⟨_, V.mem_opens _, Function.invFun_eq hy⟩
    · exact Or.inr hy

/-- The inverse image of the extension of `V` refines `V`. -/
private def extendCoverRefinement (V : PointOpenCover X) :
    FormalCoproduct.mk Y (fun y ↦ (Opens.map f).obj ((extendCover hf hr V).opens y)) ⟶
      V.toFormalCoproduct :=
  ⟨Function.invFun f, fun _ ↦ homOfLE (map_extendOpen hf hr _).le⟩

end Extension

variable {f : X ⟶ Y} (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
  (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)

/-- The refinement of inverse-image families induced by a refinement `r` of families of opens
of `Y`. -/
private abbrev comapRefinement {ι κ : Type u} {U : ι → Opens Y} {V : κ → Opens Y}
    (r : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) :
    FormalCoproduct.mk _ (fun i ↦ (Opens.map f).obj (V i)) ⟶
      FormalCoproduct.mk _ (fun i ↦ (Opens.map f).obj (U i)) :=
  ⟨r.f, fun i ↦ (Opens.map f).map (r.φ i)⟩

/-- On homology, the inverse of the pullback commutes with refinement maps. -/
@[reassoc]
private theorem inv_homologyMap_cechComplexPullback_comp [IsIso α] {ι κ : Type u}
    {U : ι → Opens Y} {V : κ → Opens Y}
    (r : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) :
    inv (HomologicalComplex.homologyMap (cechComplexPullback f U α) n) ≫
        HomologicalComplex.homologyMap (cechComplexMap P r) n =
      HomologicalComplex.homologyMap (cechComplexMap Q (comapRefinement r)) n ≫
        inv (HomologicalComplex.homologyMap (cechComplexPullback f V α) n) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    cechComplexMap_comp_cechComplexPullback]

variable [HasColimitsOfShape (PointOpenCover Y) A] (hf : IsInducing f)
  (hr : IsClosed (Set.range f)) [Nonempty X] [IsIso α]

/-- The candidate inverse of the pullback on the cohomology of a point-neighborhood cover `V` of
`X`: refine to the inverse image of the extension of `V`, invert the pullback, and map to the
Čech cohomology of `Y`. -/
private def pushforwardLeg (V : PointOpenCover X) :
    ((cechComplexFunctor V.opens).obj Q).homology n ⟶
      (TauCeti.Topology.cechCohomology Y A n).obj P :=
  HomologicalComplex.homologyMap (cechComplexMap Q (extendCoverRefinement hf hr V)) n ≫
    inv (HomologicalComplex.homologyMap
      (cechComplexPullback f (extendCover hf hr V).opens α) n) ≫
      (TauCeti.Topology.toCechCohomology A n (extendCover hf hr V).opens
        (extendCover hf hr V).isOpenCover).app P

/-- `pushforwardLeg` may be computed through any cover `U` of `Y` refining the extension of `V`
whose inverse image refines `V`. -/
private theorem pushforwardLeg_eq (V : PointOpenCover X) {κ : Type u} {U : κ → Opens Y}
    (hU : IsOpenCover U) (r : FormalCoproduct.mk _ U ⟶ (extendCover hf hr V).toFormalCoproduct)
    (ψ : FormalCoproduct.mk _ (fun i ↦ (Opens.map f).obj (U i)) ⟶ V.toFormalCoproduct) :
    pushforwardLeg n α hf hr V =
      HomologicalComplex.homologyMap (cechComplexMap Q ψ) n ≫
        inv (HomologicalComplex.homologyMap (cechComplexPullback f U α) n) ≫
          (TauCeti.Topology.toCechCohomology A n U hU).app P := by
  rw [pushforwardLeg, ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n r
      (extendCover hf hr V).isOpenCover hU, inv_homologyMap_cechComplexPullback_comp_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, ← cechComplexMap_comp,
    (cechComplexMapHomotopy Q _ ψ).homologyMap_eq n]

/-- The legs `pushforwardLeg` are compatible with refinement: compare the extensions of `V` and
of a refinement `W` through their common refinement. -/
private theorem homologyMap_cechComplexMap_comp_pushforwardLeg {V W : PointOpenCover X}
    (φ : W.toFormalCoproduct ⟶ V.toFormalCoproduct) :
    HomologicalComplex.homologyMap (cechComplexMap Q φ) n ≫ pushforwardLeg n α hf hr W =
      pushforwardLeg n α hf hr V := by
  let T := (extendCover hf hr V).inter (extendCover hf hr W)
  let r₁ := ((extendCover hf hr V).le_inter_left (extendCover hf hr W)).some
  let r₂ := ((extendCover hf hr V).le_inter_right (extendCover hf hr W)).some
  rw [pushforwardLeg_eq n α hf hr V T.isOpenCover r₁
      (comapRefinement r₂ ≫ extendCoverRefinement hf hr W ≫ φ),
    pushforwardLeg_eq n α hf hr W T.isOpenCover r₂
      (comapRefinement r₂ ≫ extendCoverRefinement hf hr W),
    ← HomologicalComplex.homologyMap_comp_assoc, ← cechComplexMap_comp, Category.assoc]

variable [HasColimitsOfShape (PointOpenCover X) A]

/-- The inverse of the pullback along an inducing map with closed range, assembled from
`pushforwardLeg`. -/
private def pushforwardInv :
    (TauCeti.Topology.cechCohomology X A n).obj Q ⟶
      (TauCeti.Topology.cechCohomology Y A n).obj P :=
  cechCohomologyDesc PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
    (pushforwardLeg n α hf hr) fun _ _ _ φ ↦
      homologyMap_cechComplexMap_comp_pushforwardLeg n α hf hr φ

@[reassoc]
private theorem toCechCohomology_app_comp_pushforwardInv (V : PointOpenCover X) :
    (TauCeti.Topology.toCechCohomology A n V.opens V.isOpenCover).app Q ≫
        pushforwardInv n α hf hr = pushforwardLeg n α hf hr V := by
  rw [toCechCohomology_opens]
  exact cechCohomologyι_app_cechCohomologyDesc _ _ n _ _ V

/-- Pulling back after `pushforwardInv` is the identity on the Čech cohomology of `X`. -/
private theorem pushforwardInv_comp_cechCohomologyPullback :
    pushforwardInv n α hf hr ≫ cechCohomologyPullback f n α = 𝟙 _ := by
  ext V
  have h : pushforwardLeg n α hf hr V ≫ cechCohomologyPullback f n α =
      (TauCeti.Topology.toCechCohomology A n V.opens V.isOpenCover).app Q := by
    -- state the cover proof of the inverse-image family for `Opens.map`, as the complex is
    have hV : IsOpenCover fun y ↦ (Opens.map f).obj ((extendCover hf hr V).opens y) :=
      (extendCover hf hr V).isOpenCover.comap f.hom
    have e : (TauCeti.Topology.toCechCohomology A n (extendCover hf hr V).opens
        (extendCover hf hr V).isOpenCover).app P ≫ cechCohomologyPullback f n α =
        HomologicalComplex.homologyMap (cechComplexPullback f (extendCover hf hr V).opens α) n ≫
          (TauCeti.Topology.toCechCohomology A n _ hV).app Q :=
      toCechCohomology_app_comp_cechCohomologyPullback f n α _ _
    rw [pushforwardLeg, Category.assoc, Category.assoc, e, IsIso.inv_hom_id_assoc,
      homologyMap_cechComplexMap_comp_toCechCohomology_app]
  rw [← toCechCohomology_opens]
  exact (toCechCohomology_app_comp_pushforwardInv_assoc n α hf hr V _).trans <|
    h.trans (Category.comp_id _).symm

/-- `pushforwardInv` after pulling back is the identity on the Čech cohomology of `Y`: compare a
cover `U` of `Y` with the extension of a cover `V` of `X` refining `f⁻¹ U` through their common
refinement. -/
private theorem cechCohomologyPullback_comp_pushforwardInv :
    cechCohomologyPullback f n α ≫ pushforwardInv n α hf hr = 𝟙 _ := by
  ext U
  -- state the cover proof of the inverse-image family for `Opens.map`, as the complex is
  have hU : IsOpenCover fun y ↦ (Opens.map f).obj (U.opens y) := U.isOpenCover.comap f.hom
  obtain ⟨V, ⟨φ⟩⟩ := PointOpenCover.exists_refinement _ hU
  let W := U.inter (extendCover hf hr V)
  let r₁ := (U.le_inter_left (extendCover hf hr V)).some
  let r₂ := (U.le_inter_right (extendCover hf hr V)).some
  -- the refinements from `f⁻¹ W` to `f⁻¹ U` through `V` and directly agree on homology
  have key : HomologicalComplex.homologyMap (cechComplexMap Q φ) n ≫
      HomologicalComplex.homologyMap
        (cechComplexMap Q (comapRefinement r₂ ≫ extendCoverRefinement hf hr V)) n =
      HomologicalComplex.homologyMap (cechComplexMap Q (comapRefinement r₁)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← cechComplexMap_comp]
    exact (cechComplexMapHomotopy Q _ _).homologyMap_eq n
  have h : (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P ≫
      cechCohomologyPullback f n α ≫ pushforwardInv n α hf hr =
      (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P := by
    have e : (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P ≫
        cechCohomologyPullback f n α =
        HomologicalComplex.homologyMap (cechComplexPullback f U.opens α) n ≫
          (TauCeti.Topology.toCechCohomology A n _ hU).app Q :=
      toCechCohomology_app_comp_cechCohomologyPullback f n α _ _
    rw [reassoc_of% e,
      ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n φ hU V.isOpenCover,
      Category.assoc, toCechCohomology_app_comp_pushforwardInv,
      pushforwardLeg_eq n α hf hr V W.isOpenCover r₂
        (comapRefinement r₂ ≫ extendCoverRefinement hf hr V),
      reassoc_of% key, ← inv_homologyMap_cechComplexPullback_comp_assoc, IsIso.hom_inv_id_assoc,
      homologyMap_cechComplexMap_comp_toCechCohomology_app]
  rw [← toCechCohomology_opens]
  exact h.trans (Category.comp_id _).symm

include hf hr in
/-- **Pullback along an inducing map with closed range is an isomorphism on Čech cohomology.** If
`f` is an inducing map with closed range from a nonempty space, for instance a closed embedding,
and the coefficient morphism `P ⟶ f_* Q` is an isomorphism, then pullback
`Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` is an isomorphism. -/
theorem isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range :
    IsIso (cechCohomologyPullback f n α) :=
  ⟨pushforwardInv n α hf hr, cechCohomologyPullback_comp_pushforwardInv n α hf hr,
    pushforwardInv_comp_cechCohomologyPullback n α hf hr⟩

end TopCat.Hom

namespace TauCeti.Topology

variable [HasColimitsOfShape (PointOpenCover X) A] [HasColimitsOfShape (PointOpenCover Y) A]
  {f : X ⟶ Y} (hf : IsInducing f) (hr : IsClosed (Set.range f)) [Nonempty X] (n : ℕ)
  (Q : X.Presheaf A)

include hf hr in
/-- **Čech cohomology of a pushforward along a closed embedding.** For an inducing map `f` with
closed range from a nonempty space `X`, for instance a closed embedding, and a presheaf `Q` on `X`,
the Čech cohomology of `f_* Q` on `Y` is the Čech cohomology of `Q` on `X`, by pullback along
`f`. -/
def cechCohomologyPushforwardIso :
    (cechCohomology Y A n).obj ((TopCat.Presheaf.pushforward A f).obj Q) ≅
      (cechCohomology X A n).obj Q :=
  have := TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range n
    (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q)) hf hr
  asIso (TopCat.Hom.cechCohomologyPullback f n (𝟙 _))

/-- The isomorphism `Hⁿ(Y, f_* Q) ≅ Hⁿ(X, Q)` is pullback along `f`. -/
@[simp]
theorem cechCohomologyPushforwardIso_hom :
    (cechCohomologyPushforwardIso hf hr n Q).hom =
      TopCat.Hom.cechCohomologyPullback f n (𝟙 _) :=
  (rfl)

/-- The isomorphism `Hⁿ(Y, f_* Q) ≅ Hⁿ(X, Q)` is natural in the presheaf `Q`. -/
@[reassoc]
theorem cechCohomologyPushforwardIso_hom_naturality {Q' : X.Presheaf A} (γ : Q ⟶ Q') :
    (cechCohomology Y A n).map ((TopCat.Presheaf.pushforward A f).map γ) ≫
        (cechCohomologyPushforwardIso hf hr n Q').hom =
      (cechCohomologyPushforwardIso hf hr n Q).hom ≫ (cechCohomology X A n).map γ := by
  rw [cechCohomologyPushforwardIso_hom, cechCohomologyPushforwardIso_hom]
  exact TopCat.Hom.cechCohomologyPullback_naturality f n (𝟙 _) (𝟙 _) _ γ (by simp)

end TauCeti.Topology
