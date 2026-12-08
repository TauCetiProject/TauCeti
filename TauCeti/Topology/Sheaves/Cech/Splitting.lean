/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Functoriality

/-!
# Pullback isomorphisms of Čech cohomology from splittings

Let `f : X ⟶ Y` be a continuous map and `α : P ⟶ f_* Q` a morphism from a presheaf on `Y` to the
pushforward of a presheaf on `X`. Pullback along `f` (`TopCat.Hom.cechCohomologyPullback`) maps
the Čech cohomology `Hⁿ(Y, P)` to `Hⁿ(X, Q)`. To show that it is an isomorphism, one wants to
compute the Čech cohomology of `X` with covers coming from `Y`. In general the inverse image
`f⁻¹ U` of a cover of `Y` does not compute it, but often a suitable refinement `W` of `f⁻¹ U` does:
the composite of the pullback `Č(U, P) ⟶ Č(f⁻¹ U, Q)` with the refinement map
`Č(f⁻¹ U, Q) ⟶ Č(W, Q)` is an isomorphism of Čech complexes.

A *splitting* refining a family `T` of opens of `X` (`TopCat.Hom.CechPullbackSplitting`) is an
open cover `U` of `Y` with such a refinement `W` of `f⁻¹ U`, where `W` covers `X` and refines `T`.
This file proves that if every open cover of `X` and every point-neighborhood cover of `Y` admit a
splitting, refining the first and with cover refining the second, then pullback is an isomorphism
in every degree (`TopCat.Hom.isIso_cechCohomologyPullback_of_forall_exists_splitting`).

The inverse is built as in the Stacks Project: on the cohomology of `Č(T, Q)` for a cover `T` of
`X`, refine to the family `W` of a splitting, invert the comparison isomorphism, and map to the
Čech cohomology of `Y`. Any two splittings have a common refinement, the splitting of the
pairwise intersections, and refinement maps agree on cohomology, so this does not depend on the
splitting; the maps are glued over the point-neighborhood covers of `X` by
`TauCeti.CategoryTheory.cechCohomologyDesc`.

Pullback along a closed map with finite fibres, for sheaves, is an isomorphism by this criterion,
with `W` splitting each `f⁻¹ U` into disjoint pieces (`TauCeti.Topology.Sheaves.Cech.FiniteFibers`);
so is pullback along an open embedding, for coefficients supported in a closed subset of its range,
with `W` discarding the members outside the range (`TauCeti.Topology.Sheaves.Cech.Excision`), and
pullback along an inducing map with closed range, for an isomorphism of coefficients, with `W`
the inverse image `f⁻¹ U` itself (`TauCeti.Topology.Sheaves.Cech.ClosedEmbedding`).

## Main definitions

* `TopCat.Hom.CechPullbackSplitting`: a splitting of the pullback along `f`, refining a family
  `T` of opens of `X`.

## Main results

* `TopCat.Hom.isIso_cechCohomologyPullback_of_forall_exists_splitting`: if splittings refining
  every open cover of `X`, with covers refining every point-neighborhood cover of `Y`, exist, then
  pullback `Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` is an isomorphism.

## References

* The Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY), for refinement maps of Čech
  complexes.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.CategoryTheory TauCeti.Topology

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A] {X Y : TopCat.{u}}

namespace TopCat.Hom

variable {f : X ⟶ Y} {P : Y.Presheaf A} {Q : X.Presheaf A}

/-- A **splitting** of the pullback along `f` for the coefficient morphism `α : P ⟶ f_* Q`,
refining a family `T` of opens of `X`: an open cover `U` of `Y` and an open cover `W` of `X`
refining `T` and the inverse image `f⁻¹ U`, such that pulling back from `Č(U, P)` to
`Č(f⁻¹ U, Q)` and refining to `Č(W, Q)` is an isomorphism of Čech complexes. -/
structure CechPullbackSplitting (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) {τ : Type u}
    (T : τ → Opens X) where
  /-- The index type of the cover of `Y`. -/
  I : Type u
  /-- The cover of `Y`. -/
  U : I → Opens Y
  isOpenCover : IsOpenCover U
  /-- The index type of the refinement. -/
  K : Type u
  /-- The refinement of the inverse image of the cover of `Y`. -/
  W : K → Opens X
  isOpenCover_W : IsOpenCover W
  /-- The refinement refines `T`. -/
  toFamily : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ T
  /-- The refinement refines the inverse image of the cover of `Y`. -/
  split : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i)
  isIso_comparison : IsIso (cechComplexPullback f U α ≫ cechComplexMap Q split)

namespace CechPullbackSplitting

variable {α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q} {τ τ' : Type u} {T : τ → Opens X}
  {T' : τ' → Opens X}

/-- A splitting refining `T` refines every family that `T` refines. -/
private def comp (D : CechPullbackSplitting α T)
    (g : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ T') : CechPullbackSplitting α T' where
  __ := D
  toFamily := D.toFamily ≫ g

private theorem comp_toFamily (D : CechPullbackSplitting α T)
    (g : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ T') :
    (D.comp g).toFamily = D.toFamily ≫ g :=
  (rfl)

/-- The comparison map `Č(U, P) ⟶ Č(W, Q)` of a splitting: pullback to `f⁻¹ U`, followed by the
refinement to `W`. -/
private abbrev comparison (D : CechPullbackSplitting α T) :
    (cechComplexFunctor D.U).obj P ⟶ (cechComplexFunctor D.W).obj Q :=
  cechComplexPullback f D.U α ≫ cechComplexMap Q D.split

/-- The inverse image of the cover of `Y` of a splitting is a cover of `X`. -/
theorem isOpenCover_comap (D : CechPullbackSplitting α T) :
    IsOpenCover fun i ↦ (Opens.map f).obj (D.U i) :=
  D.isOpenCover.comap f.hom

/-- If splittings exist for all covers, then any two splittings refining `T` have a common
refinement refining `T`: a splitting refining the pairwise intersections of their families, with
cover refining the pairwise intersections of their covers. -/
private theorem exists_common_refinement
    (h : ∀ {σ : Type u} (S : σ → Opens X), IsOpenCover S → ∀ U₀ : PointOpenCover Y,
      ∃ D : CechPullbackSplitting α S, Nonempty (FormalCoproduct.mk _ D.U ⟶ U₀.toFormalCoproduct))
    (D₁ D₂ : CechPullbackSplitting α T) :
    ∃ D : CechPullbackSplitting α T,
      Nonempty (FormalCoproduct.mk _ D.U ⟶ FormalCoproduct.mk _ D₁.U) ∧
      Nonempty (FormalCoproduct.mk _ D.W ⟶ FormalCoproduct.mk _ D₁.W) ∧
      Nonempty (FormalCoproduct.mk _ D.U ⟶ FormalCoproduct.mk _ D₂.U) ∧
      Nonempty (FormalCoproduct.mk _ D.W ⟶ FormalCoproduct.mk _ D₂.W) := by
  -- the pairwise intersections of the two refinements, and of the two covers of `Y`
  let S : D₁.K × D₂.K → Opens X := fun k ↦ D₁.W k.1 ⊓ D₂.W k.2
  have hS : IsOpenCover S := by
    refine IsOpenCover.mk (top_unique fun x _ ↦ ?_)
    obtain ⟨k₁, h₁⟩ := D₁.isOpenCover_W.exists_mem x
    obtain ⟨k₂, h₂⟩ := D₂.isOpenCover_W.exists_mem x
    exact Opens.mem_iSup.2 ⟨(k₁, k₂), h₁, h₂⟩
  let R : D₁.I × D₂.I → Opens Y := fun i ↦ D₁.U i.1 ⊓ D₂.U i.2
  have hR : IsOpenCover R := by
    refine IsOpenCover.mk (top_unique fun y _ ↦ ?_)
    obtain ⟨i₁, h₁⟩ := D₁.isOpenCover.exists_mem y
    obtain ⟨i₂, h₂⟩ := D₂.isOpenCover.exists_mem y
    exact Opens.mem_iSup.2 ⟨(i₁, i₂), h₁, h₂⟩
  obtain ⟨U₀, ⟨ρ⟩⟩ := PointOpenCover.exists_refinement R hR
  obtain ⟨D, ⟨r⟩⟩ := h S hS U₀
  let s₁ : FormalCoproduct.mk _ S ⟶ FormalCoproduct.mk _ D₁.W :=
    ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let s₂ : FormalCoproduct.mk _ S ⟶ FormalCoproduct.mk _ D₂.W :=
    ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  let r₁ : FormalCoproduct.mk _ R ⟶ FormalCoproduct.mk _ D₁.U :=
    ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let r₂ : FormalCoproduct.mk _ R ⟶ FormalCoproduct.mk _ D₂.U :=
    ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  exact ⟨D.comp (s₁ ≫ D₁.toFamily), ⟨r ≫ ρ ≫ r₁⟩, ⟨D.toFamily ≫ s₁⟩, ⟨r ≫ ρ ≫ r₂⟩,
    ⟨D.toFamily ≫ s₂⟩⟩

variable [CategoryWithHomology A] (n : ℕ) [HasColimitsOfShape (PointOpenCover Y) A]

/-- The map from the cohomology of `Č(T, Q)` to the Čech cohomology of `P` given by a splitting:
refine to the splitting, invert its comparison map, and map to the Čech cohomology of `Y`. -/
private def leg (D : CechPullbackSplitting α T) :
    ((cechComplexFunctor T).obj Q).homology n ⟶ (TauCeti.Topology.cechCohomology Y A n).obj P :=
  haveI := D.isIso_comparison
  HomologicalComplex.homologyMap (cechComplexMap Q D.toFamily) n ≫
    inv (HomologicalComplex.homologyMap D.comparison n) ≫
      (TauCeti.Topology.toCechCohomology A n D.U D.isOpenCover).app P

/-- Refining before `leg` is `leg` of the composite splitting. -/
private theorem homologyMap_cechComplexMap_comp_leg (D : CechPullbackSplitting α T)
    (g : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ T') :
    HomologicalComplex.homologyMap (cechComplexMap Q g) n ≫ D.leg n = (D.comp g).leg n := by
  rw [leg, leg, ← HomologicalComplex.homologyMap_comp_assoc, ← cechComplexMap_comp, comp_toFamily]
  -- the remaining data of `D.comp g` (the covers, `split` and hence the comparison map) are
  -- those of `D` by definition
  rfl

/-- `leg` does not change when passing to a splitting refining both the cover of `Y` and the
family of `X`; no compatibility of the refinement maps is needed. -/
private theorem leg_eq_of_hom (D D' : CechPullbackSplitting α T)
    (r : FormalCoproduct.mk _ D'.U ⟶ FormalCoproduct.mk _ D.U)
    (t : FormalCoproduct.mk _ D'.W ⟶ FormalCoproduct.mk _ D.W) :
    D.leg n = D'.leg n := by
  have := D.isIso_comparison
  have := D'.isIso_comparison
  -- the comparison maps commute with the refinements, up to the homotopy between the two
  -- refinements of `f⁻¹ U` by the family `W'`
  have key : HomologicalComplex.homologyMap D.comparison n ≫
      HomologicalComplex.homologyMap (cechComplexMap Q t) n =
      HomologicalComplex.homologyMap (cechComplexMap P r) n ≫
        HomologicalComplex.homologyMap D'.comparison n := by
    simp only [comparison, ← HomologicalComplex.homologyMap_comp, Category.assoc,
      ← cechComplexMap_comp]
    exact homologyMap_cechComplexPullback_comp_cechComplexMap f n α r (t ≫ D.split) D'.split
  have key' : inv (HomologicalComplex.homologyMap D.comparison n) ≫
      HomologicalComplex.homologyMap (cechComplexMap P r) n =
      HomologicalComplex.homologyMap (cechComplexMap Q t) n ≫
        inv (HomologicalComplex.homologyMap D'.comparison n) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, key]
  rw [leg, leg, ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n r D.isOpenCover
      D'.isOpenCover P, reassoc_of% key', ← HomologicalComplex.homologyMap_comp_assoc,
    ← cechComplexMap_comp, (cechComplexMapHomotopy Q (t ≫ D.toFamily) D'.toFamily).homologyMap_eq n]

/-- Pulling back after `leg` recovers the structure map of the cover `T`. -/
private theorem leg_comp_cechCohomologyPullback [HasColimitsOfShape (PointOpenCover X) A]
    (D : CechPullbackSplitting α T) (hT : IsOpenCover T) :
    D.leg n ≫ cechCohomologyPullback f n α =
      (TauCeti.Topology.toCechCohomology A n T hT).app Q := by
  have := D.isIso_comparison
  rw [leg, Category.assoc, Category.assoc, toCechCohomology_app_comp_cechCohomologyPullback,
    ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n D.split D.isOpenCover_comap
      D.isOpenCover_W Q, ← HomologicalComplex.homologyMap_comp_assoc, ← comparison,
    IsIso.inv_hom_id_assoc, homologyMap_cechComplexMap_comp_toCechCohomology_app]

/-- `leg` after pulling back a class of a cover `U'` of `Y` refined by the splitting, through a
refinement of `f⁻¹ U'` by `T`, recovers the structure map of `U'`. -/
private theorem homologyMap_cechComplexPullback_comp_leg (D : CechPullbackSplitting α T)
    {ν : Type u} {U' : ν → Opens Y} (hU' : IsOpenCover U')
    (r : FormalCoproduct.mk _ D.U ⟶ FormalCoproduct.mk _ U')
    (ψ : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U' i)) :
    HomologicalComplex.homologyMap (cechComplexPullback f U' α) n ≫
        HomologicalComplex.homologyMap (cechComplexMap Q ψ) n ≫ D.leg n =
      (TauCeti.Topology.toCechCohomology A n U' hU').app P := by
  have := D.isIso_comparison
  have key : HomologicalComplex.homologyMap (cechComplexPullback f U' α) n ≫
      HomologicalComplex.homologyMap (cechComplexMap Q ψ) n ≫
        HomologicalComplex.homologyMap (cechComplexMap Q D.toFamily) n =
      HomologicalComplex.homologyMap (cechComplexMap P r) n ≫
        HomologicalComplex.homologyMap D.comparison n := by
    simp only [comparison, ← HomologicalComplex.homologyMap_comp, ← cechComplexMap_comp]
    exact homologyMap_cechComplexPullback_comp_cechComplexMap f n α r (D.toFamily ≫ ψ) D.split
  rw [leg, ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n r hU' D.isOpenCover P,
    reassoc_of% key, IsIso.hom_inv_id_assoc]

end CechPullbackSplitting

variable [CategoryWithHomology A] (n : ℕ) {α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q}
  [HasColimitsOfShape (PointOpenCover Y) A]
  (h : ∀ {τ : Type u} (T : τ → Opens X), IsOpenCover T → ∀ U₀ : PointOpenCover Y,
    ∃ D : CechPullbackSplitting α T, Nonempty (FormalCoproduct.mk _ D.U ⟶ U₀.toFormalCoproduct))

/-- The candidate inverse of the pullback on the cohomology of a point-neighborhood cover `V` of
`X`: `leg` of a chosen splitting refining `V`. -/
private def splittingLeg (V : PointOpenCover X) :
    ((cechComplexFunctor V.opens).obj Q).homology n ⟶
      (TauCeti.Topology.cechCohomology Y A n).obj P :=
  (h V.opens V.isOpenCover default).choose.leg n

/-- `splittingLeg` may be computed with any splitting refining `V`. -/
private theorem splittingLeg_eq (V : PointOpenCover X) (D : CechPullbackSplitting α V.opens) :
    splittingLeg n h V = D.leg n := by
  obtain ⟨D', ⟨r₁⟩, ⟨t₁⟩, ⟨r₂⟩, ⟨t₂⟩⟩ :=
    CechPullbackSplitting.exists_common_refinement h (h V.opens V.isOpenCover default).choose D
  exact (CechPullbackSplitting.leg_eq_of_hom n _ D' r₁ t₁).trans
    (CechPullbackSplitting.leg_eq_of_hom n D D' r₂ t₂).symm

/-- The legs `splittingLeg` are compatible with refinement. -/
private theorem homologyMap_cechComplexMap_comp_splittingLeg {V V' : PointOpenCover X}
    (φ : V'.toFormalCoproduct ⟶ V.toFormalCoproduct) :
    HomologicalComplex.homologyMap (cechComplexMap Q φ) n ≫ splittingLeg n h V' =
      splittingLeg n h V := by
  rw [splittingLeg_eq n h V' (h V'.opens V'.isOpenCover default).choose,
    CechPullbackSplitting.homologyMap_cechComplexMap_comp_leg, splittingLeg_eq]

variable [HasColimitsOfShape (PointOpenCover X) A]

/-- The inverse of the pullback, assembled from `splittingLeg`. -/
private def splittingInv :
    (TauCeti.Topology.cechCohomology X A n).obj Q ⟶
      (TauCeti.Topology.cechCohomology Y A n).obj P :=
  cechCohomologyDesc PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
    (splittingLeg n h) fun _ _ _ φ ↦ homologyMap_cechComplexMap_comp_splittingLeg n h φ

@[reassoc]
private theorem toCechCohomology_app_comp_splittingInv (V : PointOpenCover X) :
    (TauCeti.Topology.toCechCohomology A n V.opens V.isOpenCover).app Q ≫ splittingInv n h =
      splittingLeg n h V := by
  rw [toCechCohomology_opens]
  exact cechCohomologyι_app_cechCohomologyDesc _ _ n _ _ V

/-- Pulling back after `splittingInv` is the identity on the Čech cohomology of `X`. -/
private theorem splittingInv_comp_cechCohomologyPullback :
    splittingInv n h ≫ cechCohomologyPullback f n α = 𝟙 _ := by
  ext V
  rw [← toCechCohomology_opens]
  refine (toCechCohomology_app_comp_splittingInv_assoc n h V _).trans ?_
  rw [splittingLeg, CechPullbackSplitting.leg_comp_cechCohomologyPullback n _ V.isOpenCover]
  exact (Category.comp_id _).symm

/-- `splittingInv` after pulling back is the identity on the Čech cohomology of `Y`: compute
`splittingInv` on a cover of `X` refining `f⁻¹ U` with a splitting whose cover of `Y` refines
`U`. -/
private theorem cechCohomologyPullback_comp_splittingInv :
    cechCohomologyPullback f n α ≫ splittingInv n h = 𝟙 _ := by
  ext U
  -- state the cover proof of the inverse-image family for `Opens.map`, as the complex is
  have hU : IsOpenCover fun y ↦ (Opens.map f).obj (U.opens y) := U.isOpenCover.comap f.hom
  obtain ⟨V, ⟨ψ⟩⟩ := PointOpenCover.exists_refinement _ hU
  obtain ⟨D, ⟨r⟩⟩ := h V.opens V.isOpenCover U
  have e : (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P ≫
      cechCohomologyPullback f n α ≫ splittingInv n h =
      (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P := by
    rw [toCechCohomology_app_comp_cechCohomologyPullback_assoc,
      ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n ψ hU V.isOpenCover Q,
      Category.assoc, toCechCohomology_app_comp_splittingInv, splittingLeg_eq n h V D,
      CechPullbackSplitting.homologyMap_cechComplexPullback_comp_leg n D U.isOpenCover r ψ]
  rw [← toCechCohomology_opens]
  exact e.trans (Category.comp_id _).symm

include h in
/-- **Pullback isomorphisms from splittings.** If for every open cover `T` of `X` and every
point-neighborhood cover `U₀` of `Y` there is a splitting refining `T` whose cover of `Y` refines
`U₀`, then pullback `Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` is an isomorphism. -/
theorem isIso_cechCohomologyPullback_of_forall_exists_splitting :
    IsIso (cechCohomologyPullback f n α) :=
  ⟨splittingInv n h, cechCohomologyPullback_comp_splittingInv n h,
    splittingInv_comp_cechCohomologyPullback n h⟩

end TopCat.Hom
