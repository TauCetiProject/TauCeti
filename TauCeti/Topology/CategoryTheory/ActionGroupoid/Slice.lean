/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.SliceChart
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Coarse
public import TauCeti.Topology.CategoryTheory.Functor.IsomorphismClasses
public import TauCeti.Topology.CategoryTheory.InducedCategory
public import TauCeti.Topology.IsLocalHomeomorph.Basic

import TauCeti.Topology.CategoryTheory.Groupoid.Constructions
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Slice charts of topological action groupoids

Let a group `G` act on a topological space `X`, let `H` be a subgroup of `G` and let `S` be an
`H`-invariant subset of `X`. The inclusion functor
`CategoryTheory.ActionCategory.inclusion S : H ⋉ S ⥤ G ⋉ X` keeps the label of each arrow. With
the object and arrow topologies of action groupoids, it is a topological chart of `G ⋉ X`: when
`S` is open, it is an open embedding on objects, and, when `H` is also open in `G` (for instance
when `G` is discrete), on total arrows. When `S` is a slice for `H`, that is every element of `G`
carrying a point of `S` into `S` lies in `H`, its arrows are exactly the arrows of `G ⋉ X` with
source and target in `S` (`CategoryTheory.ActionCategory.range_inclusion_total`).

So the full restriction of `G ⋉ X` to an open slice `S` for an open subgroup `H` is isomorphic
to `H ⋉ S`, as a topological groupoid: on objects and on arrows the inclusion is a homeomorphism
onto the restriction, and it is fully faithful by
`CategoryTheory.ActionCategory.full_inclusion_iff`. For a proper action of a discrete group,
`ProperSMul.exists_slice` provides such slices `S` at `x` for the finite stabilizer `G_x`, inside
any neighbourhood of `x`. This is the local isotropy chart
`Γ|S ≅ G_x ⋉ S` of the action presentation `Γ = G ⋉ X` of `[X/G]`. Every label is retained,
including elements of `G_x` that act trivially on `S`.

For a group of positive dimension the open slice charts above do not exist, and the étale
presentation of the orbit space is built from slices transverse to the orbits instead. Let
`σ : X → M` be a map such that the *slice map* `Φ (h, y) = h • σ y` is a local homeomorphism
`G × X → M`; for a locally free smooth action, `X` is a disjoint union of slices through the orbits
and `σ` their inclusion. The pullback of `G ⋉ M` along `σ` is Mathlib's induced category
`CategoryTheory.InducedCategory (ActionCategory G M) σ`: its objects are the points of `X`, and its
arrows from `x` to `y` are the elements `g ∈ G` with `g • σ x = σ y`, all of them kept. An arrow
from `x` to `y` labelled `g` is recorded by the pair `(g⁻¹, y)`, a point of `G × X` sent by the
slice map to `σ x`. This identifies the total arrows of the pullback with the fibre product of the
slice map and `σ`, and the source with the second projection of that fibre product, which is a local
homeomorphism because the slice map is one (`IsLocalHomeomorph.pullback_snd`). So the source of the
pullback is a local homeomorphism
(`CategoryTheory.InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul`), although
neither `G ⋉ M` nor `σ` is étale. If moreover every orbit meets the image of `σ`, the pullback
presents the orbit space: the induced functor induces a homeomorphism of coarse spaces (in the
namespace `CategoryTheory.InducedCategory`,
`isHomeomorph_isomorphismClasses_map_inducedFunctor_of_isLocalHomeomorph_smul`), and the coarse
space of `G ⋉ M` is the orbit space by
`TauCeti.ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses`. Here `σ` need not be open; what
is open is `x ↦ [σ x]`, since the image of an open `V ⊆ X` in the orbit space is that of the open
set `G • σ V`.

Under the same hypotheses the pullback is related to `G ⋉ M` itself by the induced functor, which
is a topological essential equivalence (in the namespace `CategoryTheory.InducedCategory`,
`isTopologicalEssentialEquivalence_inducedFunctor_of_isLocalHomeomorph_smul`), and it is faithful.
It is topologically full because the arrows of any pullback carry the topology of the fibre
product. It is topologically essentially surjective although the target of `G ⋉ M` is not a local
homeomorphism: near a point `y = g • σ x`, a local inverse of the slice map at `(g, x)` writes every
nearby `y'` as `g' • σ x'`, with `g'` and `x'` depending continuously on `y'`, and the arrow from
`σ x'` to `y'` labelled `g'` is the required local choice, continuous on a neighbourhood of `y`
(`hasContinuousLocalLifts_inducedFunctor_of_isLocalHomeomorph_smul`). So the étale presentation of
`M ⧸ G` does not depend on the slices: any two families of slices meeting every orbit give pullbacks
with topological essential equivalences to the same groupoid `G ⋉ M`. A refinement of a family of
slices, the pullback of its presentation along a local homeomorphism `φ : Y → X` such that every
point `σ x` lies in the orbit of some `σ (φ z)` (for instance because every orbit meets the image of
`σ ∘ φ`), is also a topological essential equivalence onto it (in the namespace
`CategoryTheory.InducedCategory`,
`isTopologicalEssentialEquivalence_inducedFunctor_of_isLocalHomeomorph_smul_of_isLocalHomeomorph`),
so the refined presentation maps to `G ⋉ M` by a topological essential equivalence as well
(`CategoryTheory.Functor.IsTopologicalEssentialEquivalence.comp`).

## Main results

* `TauCeti.ActionGroupoid.isOpenEmbedding_inclusion_obj`: on objects, the inclusion of an open
  invariant subset is an open embedding.
* `TauCeti.ActionGroupoid.isOpenEmbedding_inclusion_total`: for an open subgroup, the inclusion
  of an open invariant subset is an open embedding on total arrows.
* `CategoryTheory.InducedCategory.totalHomeomorphPullbackSMul`: the total arrows of the pullback
  of `G ⋉ M` along `σ` are the fibre product of the slice map with `σ`.
* `CategoryTheory.InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul`: the source
  of the pullback of `G ⋉ M` along `σ` is a local homeomorphism when the slice map is.
* `isHomeomorph_isomorphismClasses_map_inducedFunctor_of_isLocalHomeomorph_smul`, in the namespace
  `CategoryTheory.InducedCategory`: when every orbit meets the image of `σ`, the coarse space of
  the pullback is that of `G ⋉ M`.
* `isTopologicalEssentialEquivalence_inducedFunctor_of_isLocalHomeomorph_smul`, in the namespace
  `CategoryTheory.InducedCategory`: then the pullback is topologically essentially equivalent to
  `G ⋉ M`.
* `CategoryTheory.InducedCategory.isTopologicalEssentialEquivalence_of_isLocalHomeomorph_smul`:
  a topologically full, essentially surjective functor into the pullback whose object map is a
  local homeomorphism is a topological essential equivalence.
* `isTopologicalEssentialEquivalence_inducedFunctor_of_isLocalHomeomorph_smul_of_isLocalHomeomorph`,
  in the namespace `CategoryTheory.InducedCategory`: refining the slices along a local
  homeomorphism `φ` such that every point `σ x` lies in the orbit of some `σ (φ z)` gives a
  topological essential equivalence of presentations.
* `CategoryTheory.InducedCategory.exists_homeomorph_isomorphismClasses_orbitRel`: when every orbit
  meets the image of `σ`, the coarse space of the pullback is the orbit space `M ⧸ G`.
* `CategoryTheory.InducedCategory.exists_isCompact_forall_nonempty_hom_of_isOpenMap_smul`: when the
  orbit space `M ⧸ G` is compact and every orbit meets the image of `σ`, a compact set of objects
  of the pullback meets every isomorphism class.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Sections 5.1, 5.3 and
  5.4.
-/

public section

open CategoryTheory Topology
open CategoryTheory.ActionCategory

namespace TauCeti.ActionGroupoid

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} (S : SubMulAction H X)

variable [TopologicalSpace X]

/-- On objects, the inclusion of the action groupoid of a subgroup on an open invariant subset is
an open embedding. -/
theorem isOpenEmbedding_inclusion_obj (hS : IsOpen (S : Set X)) :
    IsOpenEmbedding (inclusion S).obj := by
  have : (inclusion S).obj =
      (objectHomeomorph G X).symm ∘ ((↑) : S → X) ∘ objectHomeomorph H S := by
    funext a
    apply (objectHomeomorph G X).injective
    simp [objEquiv]
  rw [this]
  exact (objectHomeomorph G X).symm.isOpenEmbedding.comp
    (hS.isOpenEmbedding_subtypeVal.comp (objectHomeomorph H S).isOpenEmbedding)

variable [TopologicalSpace G]

/-- The inclusion of the action groupoid of an open subgroup on an open invariant subset is an
open embedding on total arrows. In label-source coordinates it is the product of the inclusions
of the subgroup and of the subset. Every subgroup of a discrete group is open. -/
theorem isOpenEmbedding_inclusion_total (hH : IsOpen (H : Set G)) (hS : IsOpen (S : Set X)) :
    IsOpenEmbedding (inclusion S).toPrefunctor.mapTotal := by
  rw [inclusion_eq_map]
  exact isOpenEmbedding_mapTotal_map _ _ hH.isOpenEmbedding_subtypeVal hS.isOpenEmbedding_subtypeVal

end TauCeti.ActionGroupoid

namespace CategoryTheory.InducedCategory

variable {G M X : Type*} [Group G] [MulAction G M] {σ : X → M}

variable [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace X]

variable (σ) in
/-- The label of an arrow is continuous on the total arrows of the pullback of `G ⋉ M` along `σ`. -/
theorem continuous_label_total :
    Continuous fun a : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ↦ a.hom.hom.hom :=
  (TauCeti.ActionGroupoid.continuous_label G M).comp (continuous_mapTotal_inducedFunctor _)

variable (σ) in
/-- A point `((h, y), x)` of the fibre product of the slice map `(h, y) ↦ h • σ y` with `σ`, read as
the arrow of `G ⋉ M` from `σ x` to `σ y` labelled `h⁻¹`, together with its endpoints `x` and `y`. -/
private def pullbackSMulArrow (q : (fun p : G × X ↦ p.1 • σ p.2).Pullback σ) :
    (fun a : Quiver.Total (ActionCategory G M) ↦ (a.left, a.right)).Pullback
      (Prod.map (fun x : X ↦ ActionCategory.objEquiv G M (σ x))
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) :=
  ⟨((ActionCategory.totalEquiv G M).symm (q.val.1.1⁻¹, σ q.val.2), (q.val.2, q.val.1.2)),
    Prod.ext (ActionCategory.totalEquiv_symm_apply_left _)
      ((ActionCategory.totalEquiv_symm_apply_right _).trans
        (congrArg (ActionCategory.objEquiv G M) (inv_smul_eq_iff.2 q.property.symm)))⟩

variable (σ) in
/-- The total arrows of the pullback of `G ⋉ M` along `σ` are the fibre product of the slice map
`(h, y) ↦ h • σ y` with `σ`: an arrow from `x` to `y` labelled `g` is recorded as
`((g⁻¹, y), x)`. -/
def totalHomeomorphPullbackSMul [ContinuousInv G] (hσ : Continuous σ) :
    Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ≃ₜ
      (fun p : G × X ↦ p.1 • σ p.2).Pullback σ where
  toFun a := ⟨((a.hom.hom.hom⁻¹, a.right), a.left),
    inv_smul_eq_iff.2 (ActionCategory.hom_smul a.hom.hom).symm⟩
  invFun q := (totalHomeomorph _).symm (pullbackSMulArrow σ q)
  left_inv a := by
    refine (totalHomeomorph _).injective ?_
    rw [Homeomorph.apply_symm_apply, totalHomeomorph_apply]
    refine Subtype.ext (Prod.ext ?_ rfl)
    rw [pullbackSMulArrow, Equiv.symm_apply_eq]
    simp only [inv_inv, ActionCategory.totalEquiv_apply]
    -- The arrow of `G ⋉ M` underlying `a` is labelled `a.hom.hom.hom` and has source
    -- `objEquiv G M (σ a.left)`, whose underlying point is `σ a.left`, all by definition.
    rfl
  right_inv q := by
    have h := congrArg (fun p ↦ ActionCategory.totalEquiv G M p.val.1)
      ((totalHomeomorph _).apply_symm_apply (pullbackSMulArrow σ q))
    simp only [totalHomeomorph_apply, pullbackSMulArrow, Equiv.apply_symm_apply,
      ActionCategory.totalEquiv_apply] at h
    refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) ?_)
    · exact inv_eq_iff_eq_inv.2 (Prod.ext_iff.1 h).1
    · simp only [totalHomeomorph_symm_apply, pullbackSMulArrow]
    · simp only [totalHomeomorph_symm_apply, pullbackSMulArrow]
  continuous_toFun :=
    ((((continuous_label_total σ).inv).prodMk (continuous_target _)).prodMk
      (continuous_source _)).subtype_mk _
  continuous_invFun := by
    have h₁ : Continuous fun q : (fun p : G × X ↦ p.1 • σ p.2).Pullback σ ↦ q.val.1 :=
      continuous_fst.comp continuous_subtypeVal
    have h₂ : Continuous fun q : (fun p : G × X ↦ p.1 • σ p.2).Pullback σ ↦ q.val.2 :=
      continuous_snd.comp continuous_subtypeVal
    have h₃ : Continuous fun q : (fun p : G × X ↦ p.1 • σ p.2).Pullback σ ↦
        (ActionCategory.totalEquiv G M).symm (q.val.1.1⁻¹, σ q.val.2) := by
      simpa only [Function.comp_def, Pi.inv_apply,
        TauCeti.ActionGroupoid.arrowHomeomorph_symm_apply] using
        (TauCeti.ActionGroupoid.arrowHomeomorph G M).symm.continuous.comp
          ((continuous_fst.comp h₁).inv.prodMk (hσ.comp h₂))
    exact (totalHomeomorph _).symm.continuous.comp
      ((h₃.prodMk (h₂.prodMk (continuous_snd.comp h₁))).subtype_mk _)

/-- An arrow of the pullback from `x` to `y` labelled `g` is the point `((g⁻¹, y), x)` of the fibre
product. -/
@[simp]
theorem coe_totalHomeomorphPullbackSMul_apply [ContinuousInv G] (hσ : Continuous σ)
    (a : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :
    (totalHomeomorphPullbackSMul σ hσ a : (G × X) × X) = ((a.hom.hom.hom⁻¹, a.right), a.left) :=
  (rfl)

/-- The point `((h, y), x)` of the fibre product is an arrow with source `x`. -/
@[simp]
theorem totalHomeomorphPullbackSMul_symm_apply_left [ContinuousInv G] (hσ : Continuous σ)
    (q : (fun p : G × X ↦ p.1 • σ p.2).Pullback σ) :
    ((totalHomeomorphPullbackSMul σ hσ).symm q).left = q.val.2 := by
  simpa only [coe_totalHomeomorphPullbackSMul_apply] using
    congrArg (fun p ↦ p.val.2) ((totalHomeomorphPullbackSMul σ hσ).apply_symm_apply q)

/-- The point `((h, y), x)` of the fibre product is an arrow with target `y`. -/
@[simp]
theorem totalHomeomorphPullbackSMul_symm_apply_right [ContinuousInv G] (hσ : Continuous σ)
    (q : (fun p : G × X ↦ p.1 • σ p.2).Pullback σ) :
    ((totalHomeomorphPullbackSMul σ hσ).symm q).right = q.val.1.2 := by
  simpa only [coe_totalHomeomorphPullbackSMul_apply] using
    congrArg (fun p ↦ p.val.1.2) ((totalHomeomorphPullbackSMul σ hσ).apply_symm_apply q)

/-- The point `((h, y), x)` of the fibre product is an arrow labelled `h⁻¹`. -/
@[simp]
theorem totalHomeomorphPullbackSMul_symm_apply_hom [ContinuousInv G] (hσ : Continuous σ)
    (q : (fun p : G × X ↦ p.1 • σ p.2).Pullback σ) :
    ((totalHomeomorphPullbackSMul σ hσ).symm q).hom.hom.hom = q.val.1.1⁻¹ := by
  refine inv_eq_iff_eq_inv.1 ?_
  simpa only [coe_totalHomeomorphPullbackSMul_apply] using
    congrArg (fun p ↦ p.val.1.1) ((totalHomeomorphPullbackSMul σ hσ).apply_symm_apply q)

/-- **The source of the pullback of an action groupoid along a slice is a local homeomorphism.**
If the slice map `(h, y) ↦ h • σ y` is a local homeomorphism `G × X → M`, the source of the
pullback of `G ⋉ M` along `σ` is a local homeomorphism. -/
theorem isLocalHomeomorph_source_of_isLocalHomeomorph_smul [ContinuousInv G]
    (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2) :
    IsLocalHomeomorph (Quiver.Total.left : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) → _) := by
  have hσ := TauCeti.MulAction.continuous_of_continuous_smul_slice hΦ.continuous
  -- The source is the second projection of the fibre product of the slice map with `σ`, which is
  -- a local homeomorphism because the slice map is one.
  exact (hΦ.pullback_snd hσ).comp (totalHomeomorphPullbackSMul σ hσ).isLocalHomeomorph

end CategoryTheory.InducedCategory

namespace CategoryTheory.InducedCategory

universe u

variable {G : Type*} {M X : Type u} [Group G] [MulAction G M] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace X] {σ : X → M}

/-- **The pullback along a slice presents the orbit space.** If the slice map
`(h, y) ↦ h • σ y` is a local homeomorphism `G × X → M`, `G` acts by homeomorphisms and every orbit
meets the image of `σ`, the induced functor induces a homeomorphism from the coarse space of the
pullback of `G ⋉ M` along `σ`, its space of isomorphism classes, onto that of `G ⋉ M`, whose points
are the orbits of `G`. -/
theorem isHomeomorph_isomorphismClasses_map_inducedFunctor_of_isLocalHomeomorph_smul
    [ContinuousConstSMul G M] (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    IsHomeomorph (X := _root_.Quotient (isIsomorphicSetoid (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))))
      (Y := _root_.Quotient (isIsomorphicSetoid (ActionCategory G M)))
      (isomorphismClasses.map
        (inducedFunctor fun x : X ↦ ActionCategory.objEquiv G M (σ x)).toCatHom) := by
  have hf := TauCeti.ActionGroupoid.continuous_objEquiv_comp G M
    (TauCeti.MulAction.continuous_of_continuous_smul_slice hΦ.continuous)
  have : (inducedFunctor fun x : X ↦ ActionCategory.objEquiv G M (σ x)).EssSurj := ⟨fun y ↦ by
    obtain ⟨g, x, hx⟩ := hsurj y.back
    refine ⟨x, ?_⟩
    rw [← ActionCategory.back_coe y]
    exact Groupoid.isIsomorphic_iff_nonempty_hom.2 (ActionCategory.nonempty_hom_iff.2 ⟨g, hx⟩)⟩
  refine (inducedFunctor _).isHomeomorph_isomorphismClasses_map hf fun V hV ↦ ?_
  -- The image of `V` in the coarse space is the image of the open set `G • σ V` in the orbit space.
  have h : (_root_.Quotient.mk (isIsomorphicSetoid (ActionCategory G M)) ∘
      (inducedFunctor fun x : X ↦ ActionCategory.objEquiv G M (σ x)).obj) '' V =
      TauCeti.ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses G M ''
        (_root_.Quotient.mk (MulAction.orbitRel G M) ''
          ((fun p : G × X ↦ p.1 • σ p.2) '' (Set.univ ×ˢ V))) := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, ⟨((1 : G), x), ⟨trivial, hx⟩, rfl⟩, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨_, ⟨⟨g, x⟩, ⟨-, hx⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [TauCeti.ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses_mk]
      exact _root_.Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.2
        (ActionCategory.nonempty_hom_iff.2 ⟨g, rfl⟩))
  rw [h]
  exact (TauCeti.ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses G M).isOpenMap _
    (MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (hΦ.isOpenMap _ (isOpen_univ.prod hV)))

/-- **The coarse space of the pullback along a slice is the orbit space.** If the slice map
`(h, y) ↦ h • σ y` is a local homeomorphism `G × X → M`, `G` acts by homeomorphisms and every orbit
meets the image of `σ`, the coarse space of the pullback of `G ⋉ M` along `σ`, its space of
isomorphism classes, is homeomorphic to the orbit space `M ⧸ G`, by the homeomorphism sending the
class of `x` to the orbit of `σ x`. -/
theorem exists_homeomorph_isomorphismClasses_orbitRel [ContinuousConstSMul G M]
    (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    ∃ e : _root_.Quotient (isIsomorphicSetoid (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) ≃ₜ MulAction.orbitRel.Quotient G M,
      ∀ x, e (_root_.Quotient.mk _ x) = _root_.Quotient.mk _ (σ x) := by
  refine ⟨((isHomeomorph_isomorphismClasses_map_inducedFunctor_of_isLocalHomeomorph_smul hΦ
    hsurj).homeomorph _).trans
      (TauCeti.ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses G M).symm, fun x ↦ ?_⟩
  -- The map on isomorphism classes sends the class of `x` to that of the object of `σ x`. Its
  -- domain is the coarse space of the bundled category, a type equal to the one in the statement
  -- only up to unfolding `Cat.of`, so the step is applied as a term rather than rewritten.
  refine (congrArg (TauCeti.ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses G M).symm
    ((inducedFunctor fun x : X ↦ ActionCategory.objEquiv G M (σ x)).isomorphismClasses_map_mk
      x)).trans ?_
  -- The inverse of `objEquiv` is `ActionCategory.back`.
  have hback : (ActionCategory.objEquiv G M (σ x)).back = σ x :=
    (ActionCategory.objEquiv G M).symm_apply_apply (σ x)
  rw [inducedFunctor_obj, TauCeti.ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses_symm_mk,
    hback]

end CategoryTheory.InducedCategory

namespace CategoryTheory.InducedCategory

variable {G M X : Type*} [Group G] [MulAction G M] [TopologicalSpace G] [TopologicalSpace M]
  [TopologicalSpace X] {σ : X → M}

/-- **A compact set of slice points meets every orbit of a cocompact action.** If the slice map
`(h, y) ↦ h • σ y` is an open map `G × X → M`, every orbit meets the image of `σ`, the orbit space
`M ⧸ G` is compact and `X` is weakly locally compact, there is a compact set of objects of the
pullback of `G ⋉ M` along `σ` from which every object receives an arrow. -/
theorem exists_isCompact_forall_nonempty_hom_of_isOpenMap_smul
    [CompactSpace (MulAction.orbitRel.Quotient G M)] [WeaklyLocallyCompactSpace X]
    (hΦ : IsOpenMap fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    ∃ L : Set (InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)),
      IsCompact L ∧ ∀ y, ∃ x ∈ L, Nonempty (x ⟶ y) := by
  let := MulAction.orbitRel G M
  let q (x : X) : MulAction.orbitRel.Quotient G M := Quotient.mk' (σ x)
  have hq (x : X) (y : M) : q x = Quotient.mk' y ↔ ∃ g : G, g • σ x = y :=
    Quotient.eq''.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_symm)
  have hqo : IsOpenMap q := TauCeti.MulAction.isOpenMap_quotientMk_of_isOpenMap_smul hΦ
  obtain ⟨L, hL, hLs⟩ := hqo.exists_isCompact_subset_image isCompact_univ fun y _ ↦
    Quotient.inductionOn y fun y ↦ let ⟨g, x, h⟩ := hsurj y; ⟨x, (hq x y).2 ⟨g, h⟩⟩
  refine ⟨L, hL, fun y ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hLs (Set.mem_univ (q y))
  exact ⟨x, hx, ActionCategory.nonempty_hom_inducedCategory_iff.2 ((hq x (σ y)).1 hxy)⟩

/-- **Continuous local lifts along a slice.** If the slice map `(h, y) ↦ h • σ y` is a local
homeomorphism `G × X → M` and every orbit meets the image of `σ`, then every point of `M` has a
neighbourhood on which a point `x` of `X` and an arrow of `G ⋉ M` from `σ x` to `y` can be chosen
continuously in `y`, although the target of `G ⋉ M` is not a local homeomorphism. -/
theorem hasContinuousLocalLifts_inducedFunctor_of_isLocalHomeomorph_smul
    (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    (inducedFunctor fun x : X ↦ ActionCategory.objEquiv G M (σ x)).HasContinuousLocalLifts := by
  refine ⟨fun y ↦ ?_⟩
  have hσ := TauCeti.MulAction.continuous_of_continuous_smul_slice hΦ.continuous
  have hb : Continuous fun y' : ActionCategory G M ↦ y'.back :=
    (TauCeti.ActionGroupoid.objectHomeomorph G M).continuous.congr
      (TauCeti.ActionGroupoid.objectHomeomorph_apply G M)
  obtain ⟨g, x, hx⟩ := hsurj y.back
  obtain ⟨e, hxe, he⟩ := hΦ (g, x)
  have hy : y.back ∈ e.target := by
    have := e.map_source hxe
    rw [← he] at this
    simpa only [hx] using this
  -- The local inverse of the slice map near `y`, read on objects of `G ⋉ M`.
  have he' : ContinuousOn (fun y' : ActionCategory G M ↦ e.symm y'.back)
      ((fun y' ↦ y'.back) ⁻¹' e.target) :=
    e.continuousOn_symm.comp hb.continuousOn fun _ h ↦ h
  refine ⟨(fun y' ↦ y'.back) ⁻¹' e.target, (e.open_target.preimage hb).mem_nhds hy,
    fun y' ↦ (e.symm y'.back).2,
    fun y' ↦ (ActionCategory.totalEquiv G M).symm ((e.symm y'.back).1, σ (e.symm y'.back).2),
    continuous_snd.comp_continuousOn he', ?_, fun y' hy' ↦ ?_⟩
  · simpa only [Function.comp_def, TauCeti.ActionGroupoid.arrowHomeomorph_symm_apply] using
      (TauCeti.ActionGroupoid.arrowHomeomorph G M).symm.continuous.comp_continuousOn
        ((continuous_fst.comp_continuousOn he').prodMk
          (hσ.comp_continuousOn (continuous_snd.comp_continuousOn he')))
  · have h : (e.symm y'.back).1 • σ (e.symm y'.back).2 = y'.back := by
      have h := e.right_inv (x := y'.back) hy'
      rw [← he] at h
      exact h
    simp only [ActionCategory.totalEquiv_symm_apply_left, inducedFunctor_obj,
      ActionCategory.totalEquiv_symm_apply_right, h, true_and]
    -- `y'.back` is `(ActionCategory.objEquiv G M).symm y'` by definition.
    exact (ActionCategory.objEquiv G M).apply_symm_apply y'

/-- **The pullback along a slice is topologically essentially surjective onto `G ⋉ M`.** If the
slice map `(h, y) ↦ h • σ y` is a local homeomorphism `G × X → M` and every orbit meets the image
of `σ`, then near every point `y` of `M` a point `x'` of `X` and an arrow of `G ⋉ M` from `σ x'` to
the nearby point `y'` can be chosen continuously in `y'`, although the target of `G ⋉ M` is not a
local homeomorphism. -/
theorem isTopologicallyEssSurj_inducedFunctor_of_isLocalHomeomorph_smul
    (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    (inducedFunctor fun x : X ↦ ActionCategory.objEquiv G M (σ x)).IsTopologicallyEssSurj :=
  (hasContinuousLocalLifts_inducedFunctor_of_isLocalHomeomorph_smul hΦ hsurj).isTopologicallyEssSurj

/-- **The pullback along a slice is essentially equivalent to the action groupoid.** If the slice
map `(h, y) ↦ h • σ y` is a local homeomorphism `G × X → M` and every orbit meets the image of
`σ`, the induced functor from the pullback of `G ⋉ M` along `σ` to `G ⋉ M` is a topological
essential equivalence. It is also faithful (`CategoryTheory.InducedCategory.faithful`). So the
étale presentation of `M ⧸ G` by the slices is independent of the slices: any two such families
give presentations with topological essential equivalences to `G ⋉ M`. -/
theorem isTopologicalEssentialEquivalence_inducedFunctor_of_isLocalHomeomorph_smul
    (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    (inducedFunctor fun x : X ↦
      ActionCategory.objEquiv G M (σ x)).IsTopologicalEssentialEquivalence where
  toIsTopologicallyFull := isTopologicallyFull_inducedFunctor _
    (TauCeti.ActionGroupoid.continuous_objEquiv_comp G M
      (TauCeti.MulAction.continuous_of_continuous_smul_slice hΦ.continuous))
  toIsTopologicallyEssSurj :=
    isTopologicallyEssSurj_inducedFunctor_of_isLocalHomeomorph_smul hΦ hsurj

/-- **Essential equivalences into a slice presentation.** Let the slice map `(h, y) ↦ h • σ y` be a
local homeomorphism `G × X → M`. A functor into the pullback of `G ⋉ M` along `σ` which is
topologically full and essentially surjective, and whose object map is a local homeomorphism, is a
topological essential equivalence: the target map of the pullback is a local homeomorphism, like
its source. -/
theorem isTopologicalEssentialEquivalence_of_isLocalHomeomorph_smul [IsTopologicalGroup G]
    [ContinuousSMul G M] {C : Type*} [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2)
    {F : C ⥤ InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)}
    (hF : F.IsTopologicallyFull) [F.EssSurj] (hFo : IsLocalHomeomorph F.obj) :
    F.IsTopologicalEssentialEquivalence := by
  have := isTopologicalGroupoid (D := ActionCategory G M)
    (TauCeti.ActionGroupoid.continuous_objEquiv_comp G M
      (TauCeti.MulAction.continuous_of_continuous_smul_slice hΦ.continuous))
  exact { hF with
    toIsTopologicallyEssSurj := Functor.isTopologicallyEssSurj_of_isLocalHomeomorph
      ((TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target _).mp
        (isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ)) hFo }

/-- **Refining the slices gives an essentially equivalent presentation.** Let `G` be a topological
group acting continuously on `M`, let the slice map of `σ : X → M` be a local homeomorphism, and
let `φ : Y → X` be a local homeomorphism such that every point `σ x` lies in the orbit of some
`σ (φ z)`, for instance because every orbit meets the image of `σ ∘ φ`. Then the pullback along `φ`
of the presentation by `σ` of the open subset `G • σ(X) / G` of the orbit space (all of `M ⧸ G`
when `σ` meets every orbit) maps to it by a topological essential equivalence. For
instance `φ` can be the inclusion of a subfamily of the slices that still meets every orbit that
`σ` meets, or the disjoint union of an open cover of the slices. -/
theorem
    isTopologicalEssentialEquivalence_inducedFunctor_of_isLocalHomeomorph_smul_of_isLocalHomeomorph
    [IsTopologicalGroup G] [ContinuousSMul G M] {Y : Type*} [TopologicalSpace Y]
    (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2) {φ : Y → X} (hφ : IsLocalHomeomorph φ)
    (hsurj : ∀ x : X, ∃ g : G, ∃ z : Y, g • σ (φ z) = σ x) :
    (inducedFunctor (D := InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) φ).IsTopologicalEssentialEquivalence := by
  have : (inducedFunctor (D := InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) φ).EssSurj := ⟨fun x ↦ by
    obtain ⟨g, z, hz⟩ := hsurj x
    obtain ⟨h⟩ := ActionCategory.nonempty_hom_iff.2 ⟨g, hz⟩
    exact ⟨z, ⟨isoMk (asIso h)⟩⟩⟩
  exact isTopologicalEssentialEquivalence_of_isLocalHomeomorph_smul hΦ
    (isTopologicallyFull_inducedFunctor _ hφ.continuous) hφ

end CategoryTheory.InducedCategory
