/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Map
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.PatchedModule
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.SerreSwan
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Patching

/-!
# Clutching data and patching triples of modules of sections

Let `m : S → A` and `g : S → B` be continuous maps of compact normal spaces and let `𝕜` be `ℝ` or
`ℂ`. A *clutching datum* is a triple `(E, F, φ)` of vector bundles `E` over `A` and `F` over `B` and
an isomorphism `φ : m* E ≅ g* F`. Clutching data are the objects of the categorical pullback
`pullbackFunctor 𝕜 m ⊡ pullbackFunctor 𝕜 g`. A *patching triple* is a triple `(P₁, P₂, α)` of
finitely generated projective modules over `C(A, 𝕜)` and `C(B, 𝕜)` and an isomorphism `α` of their
extensions to `C(S, 𝕜)`. Patching triples are the objects of the categorical pullback of the two
extension of scalars functors.

Taking sections is an equivalence between these two categories
(`TauCeti.FiniteRankAtlas.clutchingSectionFunctor`). It sends `(E, F, φ)` to
`(Γ(A, E), Γ(B, F), α)`, where `α` is the gluing map `TauCeti.FiniteRankAtlas.Section.gluing φ`. It
is an equivalence because taking sections is one over each of `S`, `A` and `B`, by Swan's theorem,
compatibly with pullback and extension of scalars.

For a commutative square `i ∘ m = j ∘ g` with corner a compact normal space `X`, a bundle over `X`
gives a clutching datum by pullback to `A` and `B`, and a finitely generated projective module over
`C(X, 𝕜)` gives a patching triple by extension of scalars to `C(A, 𝕜)` and `C(B, 𝕜)`. Taking
sections identifies these two constructions
(`TauCeti.FiniteRankAtlas.patchingFunctorCompClutchingSectionFunctorIso`). When `X` is a pushout,
this compares clutching of vector bundles with Milnor's patching of projective modules.

Both categories of modules consist of left modules. The patching triples `RingHom.PatchingTriples`
of a fibre product of possibly noncommutative rings are formed with right modules.

## Main definitions

* `TauCeti.FiniteRankAtlas.clutchingSectionFunctor`: the functor from clutching data to patching
  triples, an equivalence of categories.
* `TauCeti.FiniteRankAtlas.patchingFunctorCompClutchingSectionFunctorIso`: taking sections of the
  clutching datum of a bundle over `X` is forming the patching triple of its module of sections.

## Main results

* `TauCeti.FiniteRankAtlas.clutchingSectionFunctor_obj_iso_hom_hom_hom`,
  `TauCeti.FiniteRankAtlas.clutchingSectionFunctor_obj_iso_inv_hom_hom`: the gluing isomorphism of
  the patching triple of `(E, F, φ)` is the gluing map on sections of `φ`, and its inverse is that
  of the inverse of `φ`.
* `TauCeti.FiniteRankAtlas.patchingFunctorCompClutchingSectionFunctorIso_inv_app_fst_hom_hom`,
  `TauCeti.FiniteRankAtlas.patchingFunctorCompClutchingSectionFunctorIso_inv_app_snd_hom_hom`: the
  inverse of the comparison for a bundle over `X` is given over `A` and over `B` by the comparison
  maps `c ⊗ s ↦ c • (s ∘ i)` and `c ⊗ s ↦ c • (s ∘ j)`.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press (1971), §2.
* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter I, Theorem 2.7 and §4.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

section Sections

variable {𝕜 : Type v} [RCLike 𝕜] {S A B : Type u} [TopologicalSpace S] [CompactSpace S]
  [NormalSpace S] [TopologicalSpace A] [CompactSpace A] [NormalSpace A] [TopologicalSpace B]
  [CompactSpace B] [NormalSpace B] (m : C(S, A)) (g : C(S, B))

variable (𝕜) in
/-- Taking sections, as a transformation from the cospan of pullback functors along `m : S → A` and
`g : S → B` to the cospan of extension of scalars functors along `C(A, 𝕜) → C(S, 𝕜)` and
`C(B, 𝕜) → C(S, 𝕜)`. Its squares commute by naturality of Swan's theorem in the base. -/
-- Exposed so that the functors of the transformation are definitionally the section functors.
@[expose, simps]
noncomputable def sectionCospanTransform : CatCospanTransform (pullbackFunctor 𝕜 m)
    (pullbackFunctor 𝕜 g)
    (RingHom.finiteProjectiveModulesExtendScalars
      (ContinuousMap.compRightAlgHom 𝕜 𝕜 m : C(A, 𝕜) →+* C(S, 𝕜)))
    (RingHom.finiteProjectiveModulesExtendScalars
      (ContinuousMap.compRightAlgHom 𝕜 𝕜 g : C(B, 𝕜) →+* C(S, 𝕜))) where
  left := finiteProjectiveSectionFunctor 𝕜 A
  base := finiteProjectiveSectionFunctor 𝕜 S
  right := finiteProjectiveSectionFunctor 𝕜 B
  squareLeft := ⟨pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 m⟩
  squareRight := ⟨pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 g⟩

variable (𝕜) in
/-- **From clutching data to patching triples.** The functor sending a clutching datum `(E, F, φ)`
to the triple of the modules of sections `Γ(A, E)` and `Γ(B, F)` and the isomorphism of their
extensions to `C(S, 𝕜)` induced by `φ`. -/
-- Exposed so that the components of the image of a datum are definitionally its modules of
-- sections.
@[expose]
noncomputable def clutchingSectionFunctor :
    (pullbackFunctor 𝕜 m) ⊡ (pullbackFunctor 𝕜 g) ⥤
      (RingHom.finiteProjectiveModulesExtendScalars
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 m : C(A, 𝕜) →+* C(S, 𝕜))) ⊡
      (RingHom.finiteProjectiveModulesExtendScalars
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 g : C(B, 𝕜) →+* C(S, 𝕜))) :=
  CategoricalPullback.map (sectionCospanTransform 𝕜 m g)

/-- **Clutching data are patching triples.** By Swan's theorem over `S`, `A` and `B`, taking
sections is an equivalence from clutching data to patching triples of finitely generated projective
modules. -/
instance : (clutchingSectionFunctor 𝕜 m g).IsEquivalence :=
  have : (sectionCospanTransform 𝕜 m g).left.IsEquivalence :=
    inferInstanceAs (finiteProjectiveSectionFunctor 𝕜 A).IsEquivalence
  have : (sectionCospanTransform 𝕜 m g).base.Full :=
    inferInstanceAs (finiteProjectiveSectionFunctor 𝕜 S).Full
  have : (sectionCospanTransform 𝕜 m g).base.Faithful :=
    inferInstanceAs (finiteProjectiveSectionFunctor 𝕜 S).Faithful
  have : (sectionCospanTransform 𝕜 m g).right.IsEquivalence :=
    inferInstanceAs (finiteProjectiveSectionFunctor 𝕜 B).IsEquivalence
  CategoricalPullback.isEquivalence_map _

variable {m g}

@[simp]
theorem clutchingSectionFunctor_obj_fst (P : (pullbackFunctor 𝕜 m) ⊡ (pullbackFunctor 𝕜 g)) :
    ((clutchingSectionFunctor 𝕜 m g).obj P).fst = (finiteProjectiveSectionFunctor 𝕜 A).obj P.fst :=
  (rfl)

@[simp]
theorem clutchingSectionFunctor_obj_snd (P : (pullbackFunctor 𝕜 m) ⊡ (pullbackFunctor 𝕜 g)) :
    ((clutchingSectionFunctor 𝕜 m g).obj P).snd = (finiteProjectiveSectionFunctor 𝕜 B).obj P.snd :=
  (rfl)

@[simp]
theorem clutchingSectionFunctor_map_fst {P Q : (pullbackFunctor 𝕜 m) ⊡ (pullbackFunctor 𝕜 g)}
    (f : P ⟶ Q) : ((clutchingSectionFunctor 𝕜 m g).map f).fst =
      (finiteProjectiveSectionFunctor 𝕜 A).map f.fst :=
  (rfl)

@[simp]
theorem clutchingSectionFunctor_map_snd {P Q : (pullbackFunctor 𝕜 m) ⊡ (pullbackFunctor 𝕜 g)}
    (f : P ⟶ Q) : ((clutchingSectionFunctor 𝕜 m g).map f).snd =
      (finiteProjectiveSectionFunctor 𝕜 B).map f.snd :=
  (rfl)

/-- On underlying linear maps, the isomorphism of the patching triple of a clutching datum
`(E, F, φ)` is the gluing map on sections of `φ`. -/
@[simp]
theorem clutchingSectionFunctor_obj_iso_hom_hom_hom
    (P : (pullbackFunctor 𝕜 m) ⊡ (pullbackFunctor 𝕜 g)) :
    ((clutchingSectionFunctor 𝕜 m g).obj P).iso.hom.hom.hom = Section.gluing P.iso.hom := by
  refine LinearMap.ext fun z ↦ ?_
  -- The two outer factors of the comparison are the comparison maps of the sections of `P.fst` and
  -- `P.snd`. The modules of the image of `P` are their extensions of scalars by definition.
  have hl := LinearMap.congr_fun
    (pullbackCompFiniteProjectiveSectionFunctorIso_inv_app_hom_hom m P.fst) z
  have hr := LinearMap.congr_fun
    (pullbackCompFiniteProjectiveSectionFunctorIso_hom_app_hom_hom g P.snd)
    (Section.map P.iso.hom (Section.baseChange P.fst m z))
  exact congr($(CategoricalPullback.map_obj_iso_hom
    (sectionCospanTransform 𝕜 m g) P).hom.hom z).trans <|
      (congrArg (fun y ↦ ((pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 g).hom.app P.snd).hom.hom
        (Section.map P.iso.hom y)) hl).trans <| hr.trans (Section.gluing_apply _ _).symm

/-- On underlying linear maps, the inverse of the isomorphism of the patching triple of a clutching
datum `(E, F, φ)` is the gluing map on sections of the inverse of `φ`. -/
@[simp]
theorem clutchingSectionFunctor_obj_iso_inv_hom_hom
    (P : (pullbackFunctor 𝕜 m) ⊡ (pullbackFunctor 𝕜 g)) :
    ((clutchingSectionFunctor 𝕜 m g).obj P).iso.inv.hom.hom = Section.gluing P.iso.inv := by
  refine LinearMap.ext fun z ↦ ((LinearEquiv.eq_symm_apply _).2 ?_).trans
    (Section.gluingEquiv_symm_apply P.iso z)
  -- The last step is `inv_hom_id` evaluated at `z`. The modules of the image of `P` are extensions
  -- of scalars by definition, and composites of morphisms are composites of linear maps.
  exact (Section.gluingEquiv_apply P.iso _).trans <|
    (LinearMap.congr_fun (clutchingSectionFunctor_obj_iso_hom_hom_hom P) _).symm.trans
      congr($(((clutchingSectionFunctor 𝕜 m g).obj P).iso.inv_hom_id).hom.hom z)

section CommSq

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [NormalSpace X] {i : C(A, X)}
  {j : C(B, X)}

variable (𝕜) in
/-- **Clutching and Milnor patching agree.** Let `X` be a compact normal space and
`i ∘ m = j ∘ g` a commutative square with corner `X`. Taking the sections of the clutching datum
`(i* D, j* D)` of a bundle `D` over `X` is naturally isomorphic to forming the patching triple
`(C(A, 𝕜) ⊗ Γ(X, D), C(B, 𝕜) ⊗ Γ(X, D))` of its module of sections. -/
noncomputable def patchingFunctorCompClutchingSectionFunctorIso (h : i.comp m = j.comp g) :
    CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜 h) ⋙
        clutchingSectionFunctor 𝕜 m g ≅
      finiteProjectiveSectionFunctor 𝕜 X ⋙ CategoricalPullback.patchingFunctor
        (RingHom.finiteProjectiveModulesExtendScalarsCompIso _ _ _ _
          (ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜 h)) :=
  CategoricalPullback.patchingFunctorCompMapIso _ _ (sectionCospanTransform 𝕜 m g) _
    (pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 i)
    (pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 j) fun D ↦ by
      refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_))
      -- The underlying linear maps of the two outer faces and of the comparison of the image.
      have hl := (RingHom.finiteProjectiveModulesExtendScalars_map_hom_hom
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 m : C(A, 𝕜) →+* C(S, 𝕜)) _).trans
          (congrArg (BalancedExtension.map _)
            (pullbackCompFiniteProjectiveSectionFunctorIso_hom_app_hom_hom i D))
      have hr := (RingHom.finiteProjectiveModulesExtendScalars_map_hom_hom
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 g : C(B, 𝕜) →+* C(S, 𝕜)) _).trans
          (congrArg (BalancedExtension.map _)
            (pullbackCompFiniteProjectiveSectionFunctorIso_hom_app_hom_hom j D))
      let P := (CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜 h)).obj D
      have hm := congr($(CategoricalPullback.map_obj_iso_hom
        (sectionCospanTransform 𝕜 m g) P).hom.hom z).symm.trans
          (LinearMap.congr_fun (clutchingSectionFunctor_obj_iso_hom_hom_hom P) z)
      -- The two composites apply these maps in turn, by definition.
      exact (LinearMap.congr_fun
        (RingHom.finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv _ _ _ _
          (ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜 h)
          ((finiteProjectiveSectionFunctor 𝕜 X).obj D)) _).trans <|
        (congrArg _ (LinearMap.congr_fun hl z)).trans <|
        (Section.commSqEquiv_map_baseChangeEquiv_symm h D z).trans <|
        (congrArg _ hm.symm).trans (LinearMap.congr_fun hr _).symm

section PatchingFunctorCompClutchingSectionFunctorIso

variable (h : i.comp m = j.comp g) (D : FiniteRankAtlas 𝕜 X)

/-- Over `A`, the comparison is that of the sections of the pullback `i* D`. Not `@[simp]`:
`simp` computes the underlying linear map, by
`TauCeti.FiniteRankAtlas.patchingFunctorCompClutchingSectionFunctorIso_hom_app_fst_hom_hom`. -/
theorem patchingFunctorCompClutchingSectionFunctorIso_hom_app_fst :
    ((patchingFunctorCompClutchingSectionFunctorIso 𝕜 h).hom.app D).fst =
      (pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 i).hom.app D :=
  CategoricalPullback.patchingFunctorCompMapIso_hom_app_fst _ D

/-- Over `A`, the comparison is, on underlying linear maps, the inverse of `c ⊗ s ↦ c • (s ∘ i)`. -/
@[simp]
theorem patchingFunctorCompClutchingSectionFunctorIso_hom_app_fst_hom_hom :
    ((patchingFunctorCompClutchingSectionFunctorIso 𝕜 h).hom.app D).fst.hom.hom =
      (Section.baseChangeEquiv D i).symm.toLinearMap :=
  congr($(patchingFunctorCompClutchingSectionFunctorIso_hom_app_fst h D).hom.hom).trans
    (pullbackCompFiniteProjectiveSectionFunctorIso_hom_app_hom_hom i D)

/-- Over `B`, the comparison is that of the sections of the pullback `j* D`. Not `@[simp]`:
`simp` computes the underlying linear map, by
`TauCeti.FiniteRankAtlas.patchingFunctorCompClutchingSectionFunctorIso_hom_app_snd_hom_hom`. -/
theorem patchingFunctorCompClutchingSectionFunctorIso_hom_app_snd :
    ((patchingFunctorCompClutchingSectionFunctorIso 𝕜 h).hom.app D).snd =
      (pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 j).hom.app D :=
  CategoricalPullback.patchingFunctorCompMapIso_hom_app_snd _ D

/-- Over `B`, the comparison is, on underlying linear maps, the inverse of `c ⊗ s ↦ c • (s ∘ j)`. -/
@[simp]
theorem patchingFunctorCompClutchingSectionFunctorIso_hom_app_snd_hom_hom :
    ((patchingFunctorCompClutchingSectionFunctorIso 𝕜 h).hom.app D).snd.hom.hom =
      (Section.baseChangeEquiv D j).symm.toLinearMap :=
  congr($(patchingFunctorCompClutchingSectionFunctorIso_hom_app_snd h D).hom.hom).trans
    (pullbackCompFiniteProjectiveSectionFunctorIso_hom_app_hom_hom j D)

/-- Over `A`, the inverse comparison is that of the sections of the pullback `i* D`. Not `@[simp]`:
`simp` computes the underlying linear map, by
`TauCeti.FiniteRankAtlas.patchingFunctorCompClutchingSectionFunctorIso_inv_app_fst_hom_hom`. -/
theorem patchingFunctorCompClutchingSectionFunctorIso_inv_app_fst :
    ((patchingFunctorCompClutchingSectionFunctorIso 𝕜 h).inv.app D).fst =
      (pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 i).inv.app D :=
  CategoricalPullback.patchingFunctorCompMapIso_inv_app_fst _ D

/-- Over `A`, the inverse comparison is, on underlying linear maps, `c ⊗ s ↦ c • (s ∘ i)`. -/
@[simp]
theorem patchingFunctorCompClutchingSectionFunctorIso_inv_app_fst_hom_hom :
    ((patchingFunctorCompClutchingSectionFunctorIso 𝕜 h).inv.app D).fst.hom.hom =
      Section.baseChange D i :=
  congr($(patchingFunctorCompClutchingSectionFunctorIso_inv_app_fst h D).hom.hom).trans
    (pullbackCompFiniteProjectiveSectionFunctorIso_inv_app_hom_hom i D)

/-- Over `B`, the inverse comparison is that of the sections of the pullback `j* D`. Not `@[simp]`:
`simp` computes the underlying linear map, by
`TauCeti.FiniteRankAtlas.patchingFunctorCompClutchingSectionFunctorIso_inv_app_snd_hom_hom`. -/
theorem patchingFunctorCompClutchingSectionFunctorIso_inv_app_snd :
    ((patchingFunctorCompClutchingSectionFunctorIso 𝕜 h).inv.app D).snd =
      (pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 j).inv.app D :=
  CategoricalPullback.patchingFunctorCompMapIso_inv_app_snd _ D

/-- Over `B`, the inverse comparison is, on underlying linear maps, `c ⊗ s ↦ c • (s ∘ j)`. -/
@[simp]
theorem patchingFunctorCompClutchingSectionFunctorIso_inv_app_snd_hom_hom :
    ((patchingFunctorCompClutchingSectionFunctorIso 𝕜 h).inv.app D).snd.hom.hom =
      Section.baseChange D j :=
  congr($(patchingFunctorCompClutchingSectionFunctorIso_inv_app_snd h D).hom.hom).trans
    (pullbackCompFiniteProjectiveSectionFunctorIso_inv_app_hom_hom j D)

end PatchingFunctorCompClutchingSectionFunctorIso

end CommSq

end Sections

end TauCeti.FiniteRankAtlas
