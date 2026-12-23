/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.UniformSpace.Pi
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import TauCeti.Algebra.Category.Ring.SectionsSubring.Basic

/-!
# Topological and uniform API for `RingCat.sectionsSubring`

Building on the algebraic API in `TauCeti.Algebra.Category.Ring.SectionsSubring.Basic`, this file
equips `RingCat.sectionsSubring F` with its subspace topology inherited from `∀ j, F.obj j`:

* `TauCeti.SectionsSubring.continuous_eval` and `TauCeti.SectionsSubring.continuous_lift`:
  continuity of coordinate projections and compatible lifts.
* `TauCeti.SectionsSubring.isClosed`, `TauCeti.SectionsSubring.compactSpace`,
  `TauCeti.SectionsSubring.completeSpace`: when transition maps are continuous and coordinate rings
  are Hausdorff, `RingCat.sectionsSubring F` is closed; it is compact when the coordinate rings are
  also compact, and complete when they are complete uniform spaces.
* `TauCeti.SectionsSubring.denseRange_of_forall_eval_comp_surjective`: over a cofiltered diagram,
  any map into `RingCat.sectionsSubring F` that surjects onto every coordinate has dense range.
* `TauCeti.SectionsSubring.restrictHomeomorph`: restriction to an initial subdiagram `G : K ⥤ J`
  is a homeomorphism preserving all retained coordinate evaluations.

## References

* T. Gee and J. Newton, *Patching and the completed homology of locally symmetric spaces*,
  Definition 2.1.11 and Remark 2.1.13, pp. 10–11 (motivating source for the product topology,
  density, and cofinal reindexing).
-/

public section

open CategoryTheory

namespace TauCeti.SectionsSubring

section Topological

universe u v w

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v})

/-- Every coordinate projection `eval F j` is continuous for the subspace topology inherited from
`∀ j, F.obj j`. -/
theorem continuous_eval [∀ j, TopologicalSpace (F.obj j)] (j : J) :
    Continuous (eval F j) := by
  have hfun : (eval F j : RingCat.sectionsSubring F → F.obj j) = fun x ↦ x.val j :=
    funext fun x ↦ eval_apply F j x
  rw [hfun]
  exact (continuous_apply j).comp continuous_subtypeVal

/-- A compatible family of continuous ring homomorphisms lifts continuously to
`RingCat.sectionsSubring F`. -/
theorem continuous_lift [∀ j, TopologicalSpace (F.obj j)] {S : Type*} [NonAssocSemiring S]
    [TopologicalSpace S] (φ : ∀ j, S →+* F.obj j)
    (hφ : ∀ {i j} (g : i ⟶ j) (s : S), (F.map g).hom (φ i s) = φ j s)
    (hcont : ∀ j, Continuous (φ j)) : Continuous (lift F φ hφ) := by
  refine continuous_induced_rng.mpr (continuous_pi fun j ↦ ?_)
  have hfun : (fun s : S ↦ (lift F φ hφ s).val j) = φ j :=
    funext fun s ↦ by rw [← eval_apply F j, eval_lift]
  exact hfun ▸ hcont j

/-- When each coordinate ring is Hausdorff and transition maps are continuous,
`RingCat.sectionsSubring F` is closed in `∀ j, F.obj j`. -/
theorem isClosed [∀ j, TopologicalSpace (F.obj j)] [∀ j, T2Space (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    IsClosed (RingCat.sectionsSubring F : Set (∀ j, F.obj j)) := by
  have heq : (RingCat.sectionsSubring F : Set (∀ j, F.obj j)) =
      ⋂ (i : J) (j : J) (g : i ⟶ j), {x : ∀ k, F.obj k | (F.map g).hom (x i) = x j} := by
    ext x
    simp [RingCat.sectionsSubring, Functor.sections]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun g ↦
    isClosed_eq ((hcont g).comp (continuous_apply i)) (continuous_apply j)

/-- When each coordinate ring is compact Hausdorff and transition maps are continuous,
`RingCat.sectionsSubring F` is compact. -/
theorem compactSpace [∀ j, TopologicalSpace (F.obj j)] [∀ j, CompactSpace (F.obj j)]
    [∀ j, T2Space (F.obj j)] (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    CompactSpace (RingCat.sectionsSubring F) :=
  isCompact_iff_compactSpace.mp (isClosed F hcont).isCompact

/-- When each coordinate ring is a complete Hausdorff uniform space and transition maps are
continuous, `RingCat.sectionsSubring F` is complete. -/
theorem completeSpace [∀ j, UniformSpace (F.obj j)] [∀ j, CompleteSpace (F.obj j)]
    [∀ j, T2Space (F.obj j)] (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    CompleteSpace (RingCat.sectionsSubring F) :=
  (isClosed F hcont).completeSpace_coe

end Topological

section Cofiltered

universe u v w

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v}) [IsCofiltered J]

/-- Over a cofiltered diagram, any map into `RingCat.sectionsSubring F` whose composition with
every coordinate projection is surjective has dense range. -/
theorem denseRange_of_forall_eval_comp_surjective {H : Type*}
    [∀ j, TopologicalSpace (F.obj j)] (φ : H → RingCat.sectionsSubring F)
    (hφ : ∀ j, Function.Surjective (eval F j ∘ φ)) : DenseRange φ := by
  rw [DenseRange, dense_iff_inter_open]
  rintro U ⟨V, hV, rfl⟩ ⟨x, hx⟩
  obtain ⟨S, W, hW, hsub⟩ := isOpen_pi_iff.mp hV x.val hx
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists S
  obtain ⟨h, hh⟩ := hφ k (x.val k)
  refine ⟨φ h, hsub fun j hj ↦ ?_, h, rfl⟩
  obtain ⟨g⟩ := hk hj
  have hval : (φ h).val j = x.val j := by
    calc (φ h).val j = eval F j (φ h) := (eval_apply F j (φ h)).symm
      _ = (F.map g).hom (eval F k (φ h)) := (map_eval F g (φ h)).symm
      _ = (F.map g).hom (x.val k) := congrArg (F.map g).hom hh
      _ = (F.map g).hom (eval F k x) := by rw [eval_apply]
      _ = eval F j x := map_eval F g x
      _ = x.val j := eval_apply F j x
  rw [hval]
  exact (hW j hj).2

end Cofiltered

section Initial

universe u u' v w w'

/-- Coordinate topologies pulled back along a reindexing functor `G : K ⥤ J`. -/
scoped instance instTopologicalSpaceCompObj {J : Type u} [Category.{w} J] {F : J ⥤ RingCat.{v}}
    {K : Type u'} [Category.{w'} K] {G : K ⥤ J}
    [t : ∀ j, TopologicalSpace (F.obj j)] (k : K) :
    TopologicalSpace ((G ⋙ F).obj k) :=
  t (G.obj k)

/-- Coordinate topologies transfer across `forget₂ CommRingCat RingCat`. -/
scoped instance instTopologicalSpaceCompForget₂ {J : Type u} [Category.{w} J]
    {F : J ⥤ CommRingCat.{v}} [t : ∀ j, TopologicalSpace (F.obj j)] (j : J) :
    TopologicalSpace ((F ⋙ forget₂ CommRingCat RingCat).obj j) :=
  t j

/-- Compactness of coordinate rings transfers across `forget₂ CommRingCat RingCat`. -/
scoped instance instCompactSpaceCompForget₂ {J : Type u} [Category.{w} J]
    {F : J ⥤ CommRingCat.{v}} [∀ j, TopologicalSpace (F.obj j)] [h : ∀ j, CompactSpace (F.obj j)]
    (j : J) : CompactSpace ((F ⋙ forget₂ CommRingCat RingCat).obj j) :=
  h j

/-- Hausdorffness of coordinate rings transfers across `forget₂ CommRingCat RingCat`. -/
scoped instance instT2SpaceCompForget₂ {J : Type u} [Category.{w} J]
    {F : J ⥤ CommRingCat.{v}} [∀ j, TopologicalSpace (F.obj j)] [h : ∀ j, T2Space (F.obj j)]
    (j : J) : T2Space ((F ⋙ forget₂ CommRingCat RingCat).obj j) :=
  h j

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v})
  {K : Type u'} [Category.{w'} K] (G : K ⥤ J)

/-- Restriction along `G : K ⥤ J` is continuous. -/
theorem continuous_restrict [∀ j, TopologicalSpace (F.obj j)] :
    Continuous (restrict F G) := by
  refine continuous_induced_rng.mpr (continuous_pi fun k ↦ ?_)
  have hfun : (fun x : RingCat.sectionsSubring F ↦ (restrict F G x).val k) = eval F (G.obj k) :=
    funext fun x ↦ by rw [← eval_apply (G ⋙ F) k, eval_restrict]
  exact hfun ▸ continuous_eval F (G.obj k)

variable [G.Initial]

/-- The inverse of `restrictEquiv` is continuous when all transition maps are continuous. -/
theorem continuous_restrictEquiv_symm [∀ j, TopologicalSpace (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    Continuous (restrictEquiv F G).symm := by
  refine continuous_induced_rng.mpr (continuous_pi fun j ↦ ?_)
  let c : CostructuredArrow G j := Classical.arbitrary (CostructuredArrow G j)
  have hfun : (fun y : RingCat.sectionsSubring (G ⋙ F) ↦ ((restrictEquiv F G).symm y).val j) =
      fun y ↦ (F.map c.hom).hom (eval (G ⋙ F) c.left y) :=
    funext fun y ↦ by rw [← eval_apply F j, ← map_eval_restrictEquiv_symm F G y c.hom]
  exact hfun ▸ (hcont c.hom).comp (continuous_eval (G ⋙ F) c.left)

/-- Restriction to an initial subdiagram `G : K ⥤ J` is a homeomorphism when all transition maps
are continuous. -/
noncomputable def restrictHomeomorph [∀ j, TopologicalSpace (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    RingCat.sectionsSubring F ≃ₜ RingCat.sectionsSubring (G ⋙ F) where
  toEquiv := (restrictEquiv F G).toEquiv
  continuous_toFun := by
    have hfun : (restrictEquiv F G).toFun = restrict F G :=
      funext fun x ↦ restrictEquiv_apply F G x
    exact hfun ▸ continuous_restrict F G
  continuous_invFun := continuous_restrictEquiv_symm F G hcont

@[simp]
theorem restrictHomeomorph_apply [∀ j, TopologicalSpace (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) (x : RingCat.sectionsSubring F) :
    restrictHomeomorph F G hcont x = restrict F G x := by
  rw [restrictHomeomorph]
  exact restrictEquiv_apply F G x

@[simp]
theorem restrictHomeomorph_symm_apply [∀ j, TopologicalSpace (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom)
    (y : RingCat.sectionsSubring (G ⋙ F)) :
    (restrictHomeomorph F G hcont).symm y = (restrictEquiv F G).symm y := by
  rw [restrictHomeomorph]
  rfl

end Initial

end TauCeti.SectionsSubring
