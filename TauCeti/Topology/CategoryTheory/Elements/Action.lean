/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action.ActionGroupoid
public import TauCeti.Topology.CategoryTheory.Cutoff
public import TauCeti.Topology.CategoryTheory.Elements.Basic
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic

/-!
# The topology of the action groupoid

Let a category `C` act on a map `p : X → C` from a topological space (`TauCeti.GroupoidAction`).
The objects of the action groupoid `C ⋉ X` (`TauCeti.GroupoidAction.ActionGroupoid`) carry the
topology of `X` (`TauCeti.GroupoidAction.ActionGroupoid.objHomeomorph`), and its arrows the topology
of the category of elements (`TauCeti.Topology.CategoryTheory.Elements.Basic`). If the anchor and
the action are continuous, then `C ⋉ X` is a topological groupoid when `C` is one
(`TauCeti.GroupoidAction.ActionGroupoid.isTopologicalGroupoid`).

The arrows out of `x` are those of `C` out of `p x`. Hence a cutoff function of `C` pulls back to a
cutoff function of `C ⋉ X` (`TauCeti.GroupoidAction.ActionGroupoid.isCutoff_comp_obj`), one that is
constant on the fibres of `p`.

## Main definitions

* `TauCeti.GroupoidAction.ActionGroupoid.objHomeomorph`: the identification of `X` with the
  objects, as a homeomorphism.

## Main results

* `TauCeti.GroupoidAction.ActionGroupoid.continuous_target`: the target map is continuous.
* `TauCeti.GroupoidAction.ActionGroupoid.isCutoff_comp_obj`: cutoff functions pull back along the
  anchor.
* `TauCeti.GroupoidAction.ActionGroupoid.isTopologicalGroupoid`: the action groupoid of a
  continuous action of a topological groupoid is a topological groupoid.

## References

* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. **78** (2003), Section 2 (cutoff functions of proper groupoids).
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.3 (action groupoids of
  groupoid actions).
-/

public section

open CategoryTheory Function Set Topology

namespace TauCeti.GroupoidAction.ActionGroupoid

variable {C : Type*} [Category C] {X : Type*} [TopologicalSpace X] {p : X → C}
  [GroupoidAction C p]

/-- The objects carry the topology of `X`. -/
instance instTopologicalSpaceObjects : TopologicalSpace (ActionGroupoid C p) :=
  .induced (objEquiv C p).symm inferInstance

variable (C p) in
/-- The identification of `X` with the objects of the action groupoid, as a homeomorphism. -/
def objHomeomorph : X ≃ₜ ActionGroupoid C p :=
  ((objEquiv C p).symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm

/-- The homeomorphism of `X` with the objects is `objEquiv`. -/
@[simp]
theorem coe_objHomeomorph : ⇑(objHomeomorph C p) = objEquiv C p := (rfl)

/-- The inverse of the homeomorphism of `X` with the objects is the inverse of `objEquiv`. -/
@[simp]
theorem coe_objHomeomorph_symm : ⇑(objHomeomorph C p).symm = (objEquiv C p).symm := (rfl)

/-- The objects are Hausdorff when `X` is. -/
instance [T2Space X] : T2Space (ActionGroupoid C p) :=
  (objHomeomorph C p).symm.isEmbedding.t2Space

/-- The objects are second-countable when `X` is. -/
instance [SecondCountableTopology X] : SecondCountableTopology (ActionGroupoid C p) :=
  (objHomeomorph C p).symm.isEmbedding.isInducing.secondCountableTopology

/-- The object of `C` under an object of the action groupoid depends continuously on it, when the
anchor is continuous. -/
theorem continuous_obj [TopologicalSpace C] (hp : Continuous p) :
    Continuous (Functor.Elements.obj : ActionGroupoid C p → C) :=
  (hp.comp (objHomeomorph C p).symm.continuous).congr anchor_objEquiv_symm

variable [TopologicalSpace (Quiver.Total C)]

/-- The target map of the action groupoid of a continuous action is continuous. -/
theorem continuous_target
    (ha : Continuous fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦
      GroupoidAction.act q.val.1 q.val.2 q.property) :
    Continuous (Quiver.Total.right : Quiver.Total (ActionGroupoid C p) → ActionGroupoid C p) := by
  have h : Continuous fun a : Quiver.Total (ActionGroupoid C p) ↦
      (⟨(⟨a.left.obj, a.right.obj, a.hom.hom⟩, (objEquiv C p).symm a.left),
        (anchor_objEquiv_symm _).symm⟩ : {q : Quiver.Total C × X // q.1.left = p q.2}) :=
    (Functor.Elements.continuous_total_π.prodMk ((objHomeomorph C p).symm.continuous.comp
      Functor.Elements.continuous_source)).subtype_mk _
  exact ((objHomeomorph C p).continuous.comp (ha.comp h)).congr fun a ↦
    (right_eq_objEquiv_act a).symm

/-- **Cutoff functions pull back along the anchor.** If `c` is a cutoff function of `C`, then
`c ∘ p` is a cutoff function of the action groupoid of a continuous action. The arrows out of `x`
are those of `C` out of `p x`, so the sums agree, and the arrows with source in a compact set `K`
and target in the support lie over `K` and a compact set of arrows of `C`. -/
theorem isCutoff_comp_obj [TopologicalSpace C] [T2Space C] {c : C → ℝ} (hc : Quiver.IsCutoff c)
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C)) (hp : Continuous p)
    (ha : Continuous fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦
      GroupoidAction.act q.val.1 q.val.2 q.property) :
    Quiver.IsCutoff fun z : ActionGroupoid C p ↦ c z.obj where
  nonneg z := hc.nonneg _
  finsum_eq_one z :=
    (Quiver.Total.finsum_mem_preimage_left_singleton
      (fun a : Quiver.Total (ActionGroupoid C p) ↦ c a.right.obj) z).trans
      ((finsum_comp_equiv
        (Equiv.ofBijective _ (Functor.Elements.bijective_star_π (toFunctor C p) z))
        (f := fun q : Σ n, (z.obj ⟶ n) ↦ c q.1)).trans (hc.finsum_sigma_eq_one z.obj))
  isCompact_preimage_inter K hK := by
    have hobj := continuous_obj (C := C) hp
    -- The arrows are the pairs `(a, z)` with `a.left = z.obj`, a closed condition.
    have hemb : IsClosedEmbedding fun a : Quiver.Total (ActionGroupoid C p) ↦
        ((⟨a.left.obj, a.right.obj, a.hom.hom⟩ : Quiver.Total C), a.left) := by
      refine ⟨Functor.Elements.isEmbedding_total, ?_⟩
      have hrange : range (fun a : Quiver.Total (ActionGroupoid C p) ↦
          ((⟨a.left.obj, a.right.obj, a.hom.hom⟩ : Quiver.Total C), a.left)) =
          {q | q.1.left = q.2.obj} := by
        refine Set.ext fun q ↦ ⟨?_, fun h ↦ ⟨(Functor.Elements.totalEquiv _).symm ⟨q, h⟩, ?_⟩⟩
        · rintro ⟨a, rfl⟩
          rfl
        · simpa only [Functor.Elements.totalEquiv_apply] using
            congrArg Subtype.val ((Functor.Elements.totalEquiv _).apply_symm_apply ⟨q, h⟩)
      exact hrange ▸ isClosed_eq (hs.comp continuous_fst) (hobj.comp continuous_snd)
    have hcpt := hemb.isCompact_preimage ((hc.isCompact_preimage_inter (hK.image hobj)).prod hK)
    convert hcpt.inter_right ((isClosed_tsupport (fun z : ActionGroupoid C p ↦ c z.obj)).preimage
      (continuous_target ha)) using 1
    exact Set.ext fun a ↦ ⟨fun h ↦ ⟨⟨⟨mem_image_of_mem _ h.1,
      tsupport_comp_subset_preimage c hobj h.2⟩, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩

/-- The action groupoid of a continuous action of a topological groupoid is a topological
groupoid. -/
theorem isTopologicalGroupoid [TopologicalSpace C] [IsGroupoid C] [IsTopologicalGroupoid C]
    (hp : Continuous p)
    (ha : Continuous fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦
      GroupoidAction.act q.val.1 q.val.2 q.property) :
    IsTopologicalGroupoid (ActionGroupoid C p) where
  continuous_source := Functor.Elements.continuous_source
  continuous_target := continuous_target ha
  continuous_unit := Functor.Elements.continuous_unit IsTopologicalGroupoid.continuous_unit
    (continuous_obj hp)
  continuous_inverse := by
    let := Groupoid.ofIsGroupoid (C := C)
    exact Functor.Elements.continuous_inverse (G := C) IsTopologicalGroupoid.continuous_inverse
      (continuous_target ha)
  continuous_comp := by
    simpa only [Quiver.Total.comp_def] using
      Functor.Elements.continuous_comp (F := GroupoidAction.toFunctor C p)
        (by simpa only [Quiver.Total.comp_def] using IsTopologicalGroupoid.continuous_comp (C := C))

end TauCeti.GroupoidAction.ActionGroupoid
