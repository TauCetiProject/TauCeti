/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen
public import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Connected.Clopen

/-!
# Indexed families of connected components

A family of sets `U a`, indexed by `a : ι`, **is the family of connected components of a set
`s`** (`TauCeti.IsComponentFamily`) when each `U a` is nonempty and is the connected component of
`s` through any of its points, distinct indices give distinct sets, and the sets cover `s`. This is
how a critical set or a set of periodic points is presented as a disjoint union of pieces, for
instance by the images of a family of embeddings. Such a family is a reindexing of the ambient
carriers `ConnectedComponents.carrierIn` of the connected components of `s`
(`TauCeti.IsComponentFamily.exists_equiv`), and its properties below are those of the carriers.

Then each set lies in `s` (`TauCeti.IsComponentFamily.subset`) and the sets cover exactly `s`
(`TauCeti.IsComponentFamily.iUnion_eq`). Distinct sets are disjoint
(`TauCeti.IsComponentFamily.pairwise_disjoint`), so each point of `s` lies in exactly one of them
(`TauCeti.IsComponentFamily.existsUnique_mem`). Each set is preconnected
(`TauCeti.IsComponentFamily.isPreconnected`), contains every preconnected subset of `s` which it
meets (`TauCeti.IsComponentFamily.subset_of_isPreconnected`), and is closed when `s` is
(`TauCeti.IsComponentFamily.isClosed`).

A locally finite, pairwise disjoint family of closed connected sets is the family of connected
components of its union (`LocallyFinite.isComponentFamily_iUnion`), and so is a pairwise disjoint
family of open connected sets (`TauCeti.isComponentFamily_iUnion_of_isOpen`).

For a continuous self-map of `s` over a projection that is injective on each component,
`TauCeti.IsComponentFamily.eqOn_id_iff_image_inter_nonempty` characterizes pointwise fixation by
intersection of each component with its image. The image is preconnected, so a meeting point
puts it in the same component. Injectivity on that component suffices for pointwise equality.

In the boundary-relative induction for surfaces, two disjoint closed connected sides of a cut
form a component family on their union. The criterion applies if the lift preserves that union
and lies over the identity there, and the cut projection is injective on each side. In a Hausdorff
cut surface, continuity of the lift supplies a fixed point on each side that meets the closure of
the fixed part of the old boundary.

## References

The PaperLib contributors use covering uniqueness to propagate fixed points along the sides of
a rectangle in the annular covering strip.
[AlexanderSeam.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/AlexanderSeam.lean#L440-L481)
([Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/LICENSE)).
-/

public section

open Function Set

namespace TauCeti

variable {X ι : Type*} [TopologicalSpace X]

/-- A family of sets `U a` **is the family of connected components of `s`** when each `U a` is
nonempty and is the connected component of `s` through any of its points, distinct indices give
distinct sets, and the sets cover `s`. -/
structure IsComponentFamily (s : Set X) (U : ι → Set X) : Prop where
  /-- Each set is nonempty. -/
  nonempty (a : ι) : (U a).Nonempty
  /-- Each set is the connected component of `s` through any of its points. -/
  eq_connectedComponentIn (a : ι) {x : X} (hx : x ∈ U a) : U a = connectedComponentIn s x
  /-- Distinct indices give distinct sets. -/
  injective : Injective U
  /-- Every point of `s` lies in some set. -/
  subset_iUnion : s ⊆ ⋃ a, U a

namespace IsComponentFamily

open ConnectedComponents

variable {s : Set X} {U : ι → Set X} {x : X} (h : IsComponentFamily s U)
include h

/-- The family is a reindexing of the ambient carriers of the connected components of `s`. -/
theorem exists_equiv : ∃ e : ι ≃ ConnectedComponents s, ∀ a, U a = (e a).carrierIn := by
  have hx a : (h.nonempty a).some ∈ s := connectedComponentIn_nonempty_iff.1 <| by
    rw [← h.eq_connectedComponentIn a (h.nonempty a).some_mem]
    exact h.nonempty a
  let f a : ConnectedComponents s := ConnectedComponents.mk ⟨_, hx a⟩
  have hf a : U a = (f a).carrierIn := by
    rw [carrierIn_mk]
    exact h.eq_connectedComponentIn a (h.nonempty a).some_mem
  refine ⟨.ofBijective f ⟨fun a b hab ↦ h.injective ?_, fun c ↦ ?_⟩, hf⟩
  · rw [hf, hf, hab]
  obtain ⟨y, hy⟩ := carrierIn_nonempty c
  obtain ⟨a, ha⟩ := mem_iUnion.1 (h.subset_iUnion (carrierIn_subset c hy))
  exact ⟨a, eq_of_mem_carrierIn (hf a ▸ ha) hy⟩

/-- Each set of the family lies in `s`. -/
theorem subset (a : ι) : U a ⊆ s := by
  obtain ⟨e, he⟩ := h.exists_equiv
  rw [he]
  exact carrierIn_subset _

/-- The sets of the family cover exactly `s`. -/
theorem iUnion_eq : ⋃ a, U a = s := by
  obtain ⟨e, he⟩ := h.exists_equiv
  simp_rw [he]
  rw [e.surjective.iUnion_comp carrierIn, iUnion_carrierIn]

/-- Two sets of the family through the same point have the same index. -/
theorem eq_of_mem {a b : ι} (ha : x ∈ U a) (hb : x ∈ U b) : a = b := by
  obtain ⟨e, he⟩ := h.exists_equiv
  rw [he] at ha hb
  exact e.injective (eq_of_mem_carrierIn ha hb)

/-- Distinct sets of the family are disjoint. -/
theorem pairwise_disjoint : Pairwise (Disjoint on U) := by
  obtain ⟨e, he⟩ := h.exists_equiv
  rw [show U = carrierIn ∘ e from funext he]
  exact pairwise_disjoint_carrierIn.comp_of_injective e.injective

/-- Each point of `s` lies in exactly one set of the family. -/
theorem existsUnique_mem (hx : x ∈ s) : ∃! a, x ∈ U a := by
  obtain ⟨a, ha⟩ := mem_iUnion.1 (h.subset_iUnion hx)
  exact ⟨a, ha, fun b hb ↦ h.eq_of_mem hb ha⟩

/-- Each set of the family is preconnected. -/
theorem isPreconnected (a : ι) : IsPreconnected (U a) := by
  obtain ⟨e, he⟩ := h.exists_equiv
  rw [he]
  exact isPreconnected_carrierIn _

/-- A preconnected subset of `s` lies in every set of the family which it meets. -/
theorem subset_of_isPreconnected {t : Set X} (ht : IsPreconnected t) (hts : t ⊆ s) {a : ι}
    (hxt : x ∈ t) (hxa : x ∈ U a) : t ⊆ U a := by
  obtain ⟨e, he⟩ := h.exists_equiv
  rw [he] at hxa ⊢
  exact ht.subset_carrierIn hts hxt hxa

/-- A continuous self-map `f` of `s` with `q ∘ f = q` on `s` and `q` injective on each
component fixes `s` pointwise if and only if each component meets its image. -/
theorem eqOn_id_iff_image_inter_nonempty {Y : Type*} {f : X → X} {q : X → Y}
    (hf : ContinuousOn f s) (hm : MapsTo f s s) (hq : EqOn (q ∘ f) q s)
    (hi : ∀ a, InjOn q (U a)) : EqOn f id s ↔ ∀ a, (f '' U a ∩ U a).Nonempty := by
  constructor
  · intro hfix a
    rw [(hfix.mono (h.subset a)).image_eq_self, inter_self]
    exact h.nonempty a
  · intro hmeet x hx
    obtain ⟨a, hxa⟩ := (h.existsUnique_mem hx).exists
    obtain ⟨y, hy, hya⟩ := hmeet a
    have hsub : f '' U a ⊆ U a :=
      h.subset_of_isPreconnected ((h.isPreconnected a).image f (hf.mono (h.subset a)))
        ((image_mono (h.subset a)).trans hm.image_subset) hy hya
    exact hi a (hsub (mem_image_of_mem f hxa)) hxa (hq hx)

/-- The sets of the family of connected components of a closed set are closed. -/
theorem isClosed (hs : IsClosed s) (a : ι) : IsClosed (U a) := by
  obtain ⟨x, hx⟩ := h.nonempty a
  rw [h.eq_connectedComponentIn a hx]
  exact hs.connectedComponentIn

end IsComponentFamily

/-- A locally finite, pairwise disjoint family of closed connected sets is the family of connected
components of its union. -/
theorem _root_.LocallyFinite.isComponentFamily_iUnion {U : ι → Set X} (hf : LocallyFinite U)
    (hU : ∀ a, IsClosed (U a)) (hc : ∀ a, IsConnected (U a)) (hdisj : Pairwise (Disjoint on U)) :
    IsComponentFamily (⋃ a, U a) U where
  nonempty a := (hc a).nonempty
  eq_connectedComponentIn a x hx := by
    -- Near a point `y` of `U a`, only sets of the family containing `y` occur, and by disjointness
    -- `U a` is the only one of these.
    refine ((hc a).isPreconnected.subset_connectedComponentIn hx (subset_iUnion U a)).antisymm
      ((hU a).connectedComponentIn_subset_of_mem_nhdsWithin (fun y hy ↦ ?_) hx)
    filter_upwards [nhdsWithin_le_nhds (hf.eventually_subset hU y), self_mem_nhdsWithin]
      with z hz hzU
    obtain ⟨b, hb⟩ := mem_iUnion.1 hzU
    exact hdisj.eq (not_disjoint_iff.2 ⟨y, hy.2, hz hb⟩) ▸ hb
  injective a b hab := hdisj.eq fun h ↦ by
    rw [onFun, hab, disjoint_self] at h
    exact (hc b).nonempty.ne_empty h
  subset_iUnion := Subset.rfl

/-- A pairwise disjoint family of open connected sets is the family of connected components of its
union. -/
theorem isComponentFamily_iUnion_of_isOpen {U : ι → Set X} (hU : ∀ a, IsOpen (U a))
    (hc : ∀ a, IsConnected (U a)) (hdisj : Pairwise (Disjoint on U)) :
    IsComponentFamily (⋃ a, U a) U where
  nonempty a := (hc a).nonempty
  eq_connectedComponentIn a _ hx :=
    ((hc a).isPreconnected.connectedComponentIn_iUnion_eq hU hdisj hx).symm
  injective a b hab := hdisj.eq fun h ↦ by
    rw [onFun, hab, disjoint_self] at h
    exact (hc b).nonempty.ne_empty h
  subset_iUnion := Subset.rfl

end TauCeti
