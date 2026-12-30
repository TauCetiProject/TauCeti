/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Topology.PartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Basic properties of open partial homeomorphisms

This file collects elementary topological facts about open partial homeomorphisms that are not
in Mathlib.

A chart of a manifold is an open partial homeomorphism `φ : M → E`, and subsets of `M` are often
built by pulling back sets from the model space, as `φ.symm '' K` for some `K ⊆ φ.target`. When
`K` is compact and `M` is Hausdorff, such a pulled-back set is closed in all of `M`, not just in
`φ.source`. This lets arguments that need closed subsets of `M` (for instance, the relative
Mayer–Vietoris sequence for the local homology groups `Hₖ(M, M ∖ A)`, whose complements must be
open) be applied to compact convex pieces of a chart.

The two closed-image statements hold for partial homeomorphisms whose source and target need not be
open, and are proved in that generality in `TauCeti.Topology.PartialHomeomorph.Basic`. They are
restated here in terms of the coercion and inverse of an open partial homeomorphism. Because the
source and target of an open partial homeomorphism are open, locally closed subsets of the source
or target are also sent to locally closed subsets of the ambient space.

## Main statements

* `OpenPartialHomeomorph.exists_isOpen_image_symm_subset_sdiff`: a neighbourhood in coordinates
  whose image under the inverse chart avoids a closed set.
* `OpenPartialHomeomorph.isClosed_image_symm_of_isCompact`: the inverse of an open partial
  homeomorphism from a Hausdorff space maps compact subsets of its target to closed sets.
* `OpenPartialHomeomorph.isClosed_image_of_closure_subset_target`: the image of a closed subset
  of the source is closed if its closure stays inside the target, without a compactness assumption.
* `OpenPartialHomeomorph.frontier_image_of_closure_subset`: the image of the frontier
  agrees with the frontier of the image when the closures stay in the source and target.
* `OpenPartialHomeomorph.isLocallyClosed_image_of_subset_source`,
  `OpenPartialHomeomorph.isLocallyClosed_image_symm_of_subset_target`: an open partial homeomorphism
  and its inverse preserve locally closed subsets contained in their source or target.
* `OpenPartialHomeomorph.mem_source_and_apply_eq_of_eqOn_symm`: if the inverses of two open
  partial homeomorphisms agree on a subset `s` of the second target, a point of the first source
  mapped into `s` lies in the second source, with the same image.
* `OpenPartialHomeomorph.sourceRestrict`: the restriction of an open partial homeomorphism to its
  source, as a continuous map.
* `OpenPartialHomeomorph.preimage_singleton_subset_of_eq`: a map agreeing with an open partial
  homeomorphism on a subset of its source takes each of its values there only once.
* `OpenPartialHomeomorph.imageCompact`: the compact image of a compact subset of the source.
* `OpenPartialHomeomorph.isOpenEmbedding_domRestrict`: its restriction to an open subset of the
  source is an open embedding.
* `OpenPartialHomeomorph.isOpenEmbedding_comp`: its composition with an open embedding whose range
  lies in the source is an open embedding.
* `OpenPartialHomeomorph.exists_isOpenEmbedding_range_eq`: the image of an open subset `U` of the
  source is open, and the inverse restricts to an open embedding of this image with range `U`.
* `Topology.IsOpenEmbedding.of_continuousOn_inverse`: a continuous map with a continuous inverse
  on an open set containing its range is an open embedding, being an open partial homeomorphism
  with source the whole space.
-/

public section

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y)

/-- In a product-valued chart, the second coordinates of points in an open set within
the chart domain form an open set. -/
theorem isOpen_snd_image_source_inter {Z : Type*} [TopologicalSpace Z]
    (φ : OpenPartialHomeomorph X (Y × Z)) {s : Set X} (hs : IsOpen s) :
    IsOpen ((Prod.snd ∘ φ) '' (φ.source ∩ s)) := by
  rw [Set.image_comp]
  exact isOpenMap_snd _ (φ.isOpen_image_source_inter hs)

/-- Suppose `z` maps `s` into the target of `e` over the interior of `N`, with `γ = e.symm ∘ z`
on `s`. If `γ '' s` avoids a closed set `R`, then `z '' s` has an open neighbourhood in the
target that `e.symm` maps into `N` away from `R`. -/
theorem exists_isOpen_image_symm_subset_sdiff {ι : Type*} (z : ι → Y) (s : Set ι)
    {γ : ι → X} {N R : Set X} (hR : IsClosed R) (hdisj : Disjoint (γ '' s) R)
    (hz : Set.MapsTo z s (e.target ∩ e.symm ⁻¹' interior N))
    (hγ : Set.EqOn γ (e.symm ∘ z) s) :
    ∃ V : Set Y, IsOpen V ∧ Set.MapsTo z s V ∧ V ⊆ e.target ∧ e.symm '' V ⊆ N \ R :=
  ⟨e.target ∩ e.symm ⁻¹' (interior N \ R),
    e.isOpen_inter_preimage_symm (isOpen_interior.sdiff hR),
    fun a ha ↦ ⟨(hz ha).1, (hz ha).2, Set.disjoint_left.1 hdisj ⟨a, ha, hγ ha⟩⟩,
    Set.inter_subset_left, Set.image_subset_iff.mpr fun _ hy ↦ ⟨interior_subset hy.2.1, hy.2.2⟩⟩

/-- The image under `e.symm` of a compact subset of `e.target` is closed when the source space
is Hausdorff. -/
lemma isClosed_image_symm_of_isCompact [T2Space X] {t : Set Y} (ht : IsCompact t)
    (hte : t ⊆ e.target) : IsClosed (e.symm '' t) :=
  e.toPartialHomeomorph.isClosed_image_symm_of_isCompact ht hte

/-- The image of a closed subset of the source is closed in the whole target space if its
closure does not leave the target of the partial homeomorphism. No compactness is required. -/
theorem isClosed_image_of_closure_subset_target {s : Set X} (hs : IsClosed s)
    (hse : s ⊆ e.source) (hclosure : closure (e '' s) ⊆ e.target) :
    IsClosed (e '' s) :=
  e.toPartialHomeomorph.isClosed_image_of_closure_subset_target hs hse hclosure

/-- An open partial homeomorphism maps the frontier of a set to the frontier of its image when
the closures of the set and its image lie in the source and target, respectively. -/
theorem frontier_image_of_closure_subset {s : Set X} (hs : closure s ⊆ e.source)
    (ht : closure (e '' s) ⊆ e.target) : frontier (e '' s) = e '' frontier s := by
  have himage : e.IsImage s (e '' s) := .of_image_eq (by
    rw [Set.inter_eq_right.mpr (subset_closure.trans hs),
      Set.inter_eq_right.mpr (subset_closure.trans ht)])
  simpa only [Set.inter_eq_right.mpr (frontier_subset_closure.trans hs),
    Set.inter_eq_right.mpr (frontier_subset_closure.trans ht)] using himage.frontier.image_eq.symm

/-- The image under an open partial homeomorphism of a locally closed subset of its source is
locally closed in the ambient target space. -/
theorem isLocallyClosed_image_of_subset_source {s : Set X} (hs : IsLocallyClosed s)
    (hse : s ⊆ e.source) : IsLocallyClosed (e '' s) := by
  rw [← Set.inter_eq_right.2 hse, ← Subtype.image_preimage_val, ← Set.image_comp]
  exact (hs.preimage continuous_subtypeVal).image e.isOpenEmbedding_restrict.isInducing
    e.isOpenEmbedding_restrict.isOpen_range.isLocallyClosed

/-- The image under `e.symm` of a locally closed subset of `e.target` is locally closed in the
ambient source space. -/
theorem isLocallyClosed_image_symm_of_subset_target {s : Set Y} (hs : IsLocallyClosed s)
    (hst : s ⊆ e.target) : IsLocallyClosed (e.symm '' s) :=
  e.symm.isLocallyClosed_image_of_subset_source hs hst

/-- Every point is in the source of the identity partial homeomorphism. -/
theorem mem_refl_source (x : X) : x ∈ (OpenPartialHomeomorph.refl X).source :=
  Set.mem_univ x

/-- **Charts with the same inverse on a set.** If the inverses of `e₁` and `e₂` agree on a subset
`s` of the target of `e₂`, a point of the source of `e₁` mapped into `s` by `e₁` lies in the source
of `e₂`, and `e₂` maps it to the same point. -/
theorem mem_source_and_apply_eq_of_eqOn_symm {e₁ e₂ : OpenPartialHomeomorph X Y} {s : Set Y}
    (hs : s ⊆ e₂.target) (h : Set.EqOn e₁.symm e₂.symm s) {x : X} (hx : x ∈ e₁.source)
    (hxs : e₁ x ∈ s) :
    x ∈ e₂.source ∧ e₂ x = e₁ x := by
  have hx' : e₂.symm (e₁ x) = x := by rw [← h hxs, e₁.left_inv hx]
  refine ⟨hx' ▸ e₂.map_target (hs hxs), ?_⟩
  conv_lhs => rw [← hx']
  exact e₂.right_inv (hs hxs)

/-- The restriction of an open partial homeomorphism to its source, as a continuous map. -/
def sourceRestrict : C(e.source, Y) :=
  ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩

/-- Restricting to the source agrees pointwise with the partial homeomorphism. -/
@[simp]
theorem sourceRestrict_apply (x : e.source) : e.sourceRestrict x = e x :=
  (rfl)

/-- The restriction to the source is an open embedding. -/
theorem isOpenEmbedding_sourceRestrict : Topology.IsOpenEmbedding e.sourceRestrict :=
  e.isOpenEmbedding_restrict

/-- The restriction of an open partial homeomorphism to an open subset of its source is an open
embedding. -/
theorem isOpenEmbedding_domRestrict {U : Set X} (hU : IsOpen U) (hUs : U ⊆ e.source) :
    Topology.IsOpenEmbedding (U.domRestrict e) :=
  e.isOpenEmbedding_restrict.comp
    (Topology.IsOpenEmbedding.inclusion hUs (hU.preimage continuous_subtypeVal))

/-- The composition of an open embedding whose range lies in the source of an open partial
homeomorphism with that homeomorphism is again an open embedding. -/
theorem isOpenEmbedding_comp {Z : Type*} [TopologicalSpace Z] {f : Z → X}
    (hf : Topology.IsOpenEmbedding f) (hfs : Set.range f ⊆ e.source) :
    Topology.IsOpenEmbedding (e ∘ f) :=
  e.isOpenEmbedding_sourceRestrict.comp
    ((Topology.IsOpenEmbedding.of_comp_iff
      (Set.codRestrict f e.source (Set.range_subset_iff.1 hfs))
      e.open_source.isOpenEmbedding_subtypeVal).1 hf)

/-- A point of the source is the only point of the source that `e` sends to its image. -/
theorem sourceRestrict_preimage {a : X} (ha : a ∈ e.source) :
    e.sourceRestrict ⁻¹' {e a} ⊆ ContinuousMap.subtypeVal e.source ⁻¹' {a} :=
  fun x hx ↦ e.injOn x.property ha hx

/-- On a subset `U` of the source of `e` containing `a`, a map which agrees with `e` sends no point
other than `a` to `b = e a`, since `e` is injective on its source. -/
theorem preimage_singleton_subset_of_eq {U : Set X} (hU : U ⊆ e.source) {j : U → Y}
    (hj : ∀ x, j x = e x) {a : X} (ha : a ∈ U) {b : Y} (hb : e a = b) :
    j ⁻¹' {b} ⊆ {⟨a, ha⟩} := fun x hx ↦
  Subtype.ext (e.injOn (hU x.property) (hU ha) ((hj x).symm.trans (Eq.trans hx hb.symm)))

/-- The image `Ω` under an open partial homeomorphism `e` of an open subset `U` of its source is an
open subset of the target space, and the restriction of the inverse `e.symm` to `Ω` is an open
embedding with range `U`. -/
theorem exists_isOpenEmbedding_range_eq {U : Set X} (hU : IsOpen U) (hUs : U ⊆ e.source) :
    ∃ Ω : TopologicalSpace.Opens Y, (Ω : Set Y) = e '' U ∧
      Topology.IsOpenEmbedding ((Ω : Set Y).domRestrict e.symm) ∧
      Set.range ((Ω : Set Y).domRestrict e.symm) = U :=
  have hΩ : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU hUs
  ⟨⟨e '' U, hΩ⟩, rfl, e.symm.isOpenEmbedding_domRestrict hΩ (e.mapsTo.mono_left hUs).image_subset,
    (Set.range_domRestrict _ _).trans (e.toPartialEquiv.symm_image_image_of_subset_source hUs)⟩

/-- The compact image of a compact subset of `e.source` under `e`. -/
def imageCompact {K : TopologicalSpace.Compacts X} (hK : (K : Set X) ⊆ e.source) :
    TopologicalSpace.Compacts Y :=
  ⟨e '' (K : Set X), K.isCompact.image_of_continuousOn (e.continuousOn.mono hK)⟩

/-- The carrier of the compact chart image is the set image. -/
@[simp]
theorem coe_imageCompact {K : TopologicalSpace.Compacts X} (hK : (K : Set X) ⊆ e.source) :
    (e.imageCompact hK : Set Y) = e '' K :=
  (rfl)

/-- The compact image of a compact subset of `e.source` lies in `e.target`. -/
theorem imageCompact_subset_target {K : TopologicalSpace.Compacts X}
    (hK : (K : Set X) ⊆ e.source) :
    (e.imageCompact hK : Set Y) ⊆ e.target :=
  Set.image_subset_iff.2 fun _ hx ↦ e.map_source (hK hx)

end OpenPartialHomeomorph

namespace Topology.IsOpenEmbedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map `f : X → Y` is an open embedding if it maps into an open set `W` on which a
map `g` is continuous and inverse to `f`: `g ∘ f = id` and `f ∘ g = id` on `W`. Then `f` is an
open partial homeomorphism with source `X` and target `W`. -/
theorem of_continuousOn_inverse {f : X → Y} {g : Y → X} {W : Set Y} (hf : Continuous f)
    (hW : IsOpen W) (hg : ContinuousOn g W) (hfW : ∀ x, f x ∈ W) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y ∈ W, f (g y) = y) : IsOpenEmbedding f :=
  OpenPartialHomeomorph.isOpenEmbedding
    { toFun := f
      invFun := g
      source := Set.univ
      target := W
      map_source' := fun x _ ↦ hfW x
      map_target' := fun _ _ ↦ Set.mem_univ _
      left_inv' := fun x _ ↦ hgf x
      right_inv' := hfg
      open_source := isOpen_univ
      open_target := hW
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hg } rfl

end Topology.IsOpenEmbedding
