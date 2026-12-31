/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Refinement
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice

/-!
# Refinements of slices are essential equivalences

Let a topological group `G` act continuously on `M`, let `σ : X → M` be a family of slices, that is
a map whose slice map `(h, x) ↦ h • σ x` is a local homeomorphism `G × X → M`, and let `φ : Y → X`
and `b : Y → G` be continuous. Moving the slices along their orbits by the labels `b` and
reindexing them along `φ` gives the refined family

`τ y = b y • σ (φ y)`.

If `φ` is a local homeomorphism, then `τ` is again a family of slices
(`IsLocalHomeomorph.smul_slice_refine`). The functor
`CategoryTheory.InducedCategory.actionCategoryRefine` from the pullback of `G ⋉ M` along `τ` to the
one along `σ` is topologically full for any continuous `φ` and `b`, since the label of an arrow is
recovered continuously from the label of its image and from its endpoints. When `φ` is a local
homeomorphism and every point `σ x` lies in the orbit of some `τ y` it is a topological essential
equivalence
(`CategoryTheory.InducedCategory.isTopologicalEssentialEquivalence_actionCategoryRefine`), so
the two families present the open subset `G • σ(X) / G` of the orbit space, which is all of
`M ⧸ G` when `σ` meets every orbit, by essentially equivalent étale groupoids.

## Main results

* `CategoryTheory.InducedCategory.continuous_mapTotal_actionCategoryRefine`: the functor of a
  refinement is continuous on total arrows.
* `CategoryTheory.InducedCategory.isTopologicallyFull_actionCategoryRefine`: it is topologically
  full.
* `CategoryTheory.InducedCategory.isTopologicalEssentialEquivalence_actionCategoryRefine`: it is
  a topological essential equivalence when every point `σ x` lies in the orbit of some `τ y`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Section 5.4.
-/

public section

open CategoryTheory Topology

variable {G M X Y : Type*} [Group G] [MulAction G M] [TopologicalSpace G] [TopologicalSpace M]
  [TopologicalSpace X] [TopologicalSpace Y] {σ : X → M} {τ : Y → M} {φ : Y → X} {b : Y → G}

namespace CategoryTheory.InducedCategory

variable [IsTopologicalGroup G] (h : ∀ y, b y • σ (φ y) = τ y)

/-- The functor of a refinement is continuous on total arrows when `σ`, `φ` and `b` are
continuous. -/
theorem continuous_mapTotal_actionCategoryRefine (hσ : Continuous σ) (hφ : Continuous φ)
    (hb : Continuous b) : Continuous (actionCategoryRefine h).toPrefunctor.mapTotal := by
  have hs := continuous_source fun y : Y ↦ ActionCategory.objEquiv G M (τ y)
  have ht := continuous_target fun y : Y ↦ ActionCategory.objEquiv G M (τ y)
  refine continuous_total_iff.2 ⟨(hφ.comp hs).congr fun a ↦ ?_, (hφ.comp ht).congr fun a ↦ ?_,
    (TauCeti.ActionGroupoid.arrowHomeomorph G M).isInducing.continuous_iff.2 <|
      (((hb.comp ht).inv.mul (continuous_label_total τ)).mul (hb.comp hs)).prodMk
        (hσ.comp (hφ.comp hs)) |>.congr fun a ↦ ?_⟩
  · exact (actionCategoryRefine_obj h a.left).symm
  · exact (actionCategoryRefine_obj h a.right).symm
  · simp only [Function.comp_apply, TauCeti.ActionGroupoid.arrowHomeomorph_apply]
    refine Prod.ext (actionCategoryRefine_map_hom_hom h a.hom).symm ?_
    simp only [Prefunctor.mapTotal_left, Functor.toPrefunctor_obj, inducedFunctor_obj,
      actionCategoryRefine_obj]
    exact (ActionCategory.coe_back (M := G) (σ (φ a.left))).symm

/-- **The functor of a refinement is topologically full.** For continuous `σ`, `τ`, `φ` and `b`,
the arrows of the pullback of `G ⋉ M` along `τ` carry the topology induced by their images in the
pullback along `σ` and by their endpoints. -/
theorem isTopologicallyFull_actionCategoryRefine (hσ : Continuous σ) (hτ : Continuous τ)
    (hφ : Continuous φ) (hb : Continuous b) :
    (actionCategoryRefine h).IsTopologicallyFull where
  full := inferInstance
  continuous_obj := (actionCategoryRefine_obj_eq h).symm ▸ hφ
  isInducing := by
    have hs := continuous_source fun y : Y ↦ ActionCategory.objEquiv G M (τ y)
    have ht := continuous_target fun y : Y ↦ ActionCategory.objEquiv G M (τ y)
    -- An arrow from `y` to `y'` whose image is labelled `g` is labelled `b y' * g * (b y)⁻¹`.
    let r (p : Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) × Y × Y) : (G × M) × Y × Y :=
      ((b p.2.2 * p.1.hom.hom.hom * (b p.2.1)⁻¹, τ p.2.1), p.2)
    have hr : Continuous r :=
      ((((hb.comp (continuous_snd.comp continuous_snd)).mul
        ((continuous_label_total σ).comp continuous_fst)).mul
        (hb.comp (continuous_fst.comp continuous_snd)).inv).prodMk
          (hτ.comp (continuous_fst.comp continuous_snd))).prodMk continuous_snd
    refine .of_comp ((continuous_mapTotal_actionCategoryRefine h hσ hφ hb).prodMk
      (hs.prodMk ht)) hr ?_
    have hrR : r ∘ (fun a ↦ ((actionCategoryRefine h).toPrefunctor.mapTotal a, a.left, a.right)) =
        Prod.map (TauCeti.ActionGroupoid.arrowHomeomorph G M) id ∘ fun a ↦ ((inducedFunctor
          fun y : Y ↦ ActionCategory.objEquiv G M (τ y)).toPrefunctor.mapTotal a,
            a.left, a.right) := by
      funext a
      simp only [Function.comp_apply, Prod.map_apply, id_eq, r,
        TauCeti.ActionGroupoid.arrowHomeomorph_apply, Prefunctor.mapTotal_left,
        Functor.toPrefunctor_obj, inducedFunctor_obj]
      refine Prod.ext (Prod.ext ?_ (ActionCategory.coe_back (M := G) (τ a.left)).symm) rfl
      -- The label of the image of `a` is `(b a.right)⁻¹ * g * b a.left`, for `g` that of `a`.
      exact (congrArg (fun g : G ↦ b a.right * g * (b a.left)⁻¹)
        (actionCategoryRefine_map_hom_hom h a.hom)).trans (by simp [mul_assoc])
    rw [hrR]
    exact ((TauCeti.ActionGroupoid.arrowHomeomorph G M).isInducing.prodMap .id).comp
      (isTopologicallyFull_inducedFunctor _
        (TauCeti.ActionGroupoid.continuous_objEquiv_comp G M hτ)).isInducing

/-- **Refining the slices gives an essentially equivalent presentation.** Let `σ` be a family of
slices, `φ` a local homeomorphism and `b` continuous with `b y • σ (φ y) = τ y`. If every point
`σ x` lies in the orbit of some `τ y`, for instance because `τ` meets every orbit, the functor from
the pullback of `G ⋉ M` along `τ` to the pullback along `σ` is a topological essential equivalence.
It is also faithful (`CategoryTheory.InducedCategory.faithful_actionCategoryRefine`). -/
theorem isTopologicalEssentialEquivalence_actionCategoryRefine [ContinuousSMul G M]
    (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2) (hφ : IsLocalHomeomorph φ)
    (hb : Continuous b) (hcov : ∀ x : X, ∃ g : G, ∃ y : Y, g • τ y = σ x) :
    (actionCategoryRefine h).IsTopologicalEssentialEquivalence := by
  have hσ := TauCeti.MulAction.continuous_of_continuous_smul_slice hΦ.continuous
  have hτ : Continuous τ := (hb.smul (hσ.comp hφ.continuous)).congr h
  have := essSurj_actionCategoryRefine h hcov
  exact isTopologicalEssentialEquivalence_of_isLocalHomeomorph_smul hΦ
    (isTopologicallyFull_actionCategoryRefine h hσ hτ hφ.continuous hb)
    ((actionCategoryRefine_obj_eq h).symm ▸ hφ)

end CategoryTheory.InducedCategory
