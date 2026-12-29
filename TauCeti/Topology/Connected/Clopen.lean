/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen

/-!
# Clopen subsets and preconnected sets

A preconnected set `s` lies in a closed set `t` that it meets, as soon as `t` contains all points
of `s` near each point of `s ∩ t` (`IsPreconnected.subset_of_mem_nhdsWithin`): then `s ∩ t` is
open and closed in `s`. Applied to the connected component of a point in a set `s`
(`IsClosed.connectedComponentIn_subset_of_mem_nhdsWithin`), this turns a property that propagates to
nearby points of `s` into one that holds on the whole component.

This is the form in which the frontier condition of a decomposition is globalized: if the closure
of a piece contains every point of another piece near each of their common points, then a
connected component of the second piece meeting that closure lies in it.

The points of a set `v` in a set `u` form a clopen subset of `v` as soon as the frontier of `u`
misses `v` (`TauCeti.isClopen_preimage_val_of_disjoint_frontier`), with no openness assumption on
`u`, unlike Mathlib's `isClopen_preimage_val`.

A continuous closed map that is open on a set maps each open component contained in that set onto
a component (`IsClosedMap.image_connectedComponent_of_subset`), since the image is clopen and
preconnected.

For a coinducing map with preconnected fibres, for instance a quotient map with connected fibres,
every clopen subset of the source is a union of fibres, hence the preimage of a clopen subset of
the target (`Topology.IsCoinducing.exists_isClopen_preimage_eq_of_isPreconnected`).

A set `s` is preconnected if it is not the union of two nonempty separated sets, that is, sets
neither of which meets the closure of the other. If `s` has a preconnected subset `k`, only the
decompositions with `k` in the first set matter (`IsPreconnected.of_forall_not_separated`).
-/

public section

open Set Topology

variable {α : Type*} [TopologicalSpace α] {s t : Set α}

/-- A preconnected set `s` meeting a closed set `t` lies in `t` if, at each point of `s ∩ t`, the
set `t` contains all nearby points of `s`. -/
theorem IsPreconnected.subset_of_mem_nhdsWithin (hs : IsPreconnected s) (ht : IsClosed t)
    (h : ∀ x ∈ s ∩ t, t ∈ 𝓝[s] x) (hst : (s ∩ t).Nonempty) : s ⊆ t := by
  obtain ⟨x, hxs, hxt⟩ := hst
  -- Membership in `t` propagates along `s`: near a point of `s ∩ t` the set `s` stays in `t`, and
  -- near a point of `s \ t` it stays outside the closed set `t`.
  refine fun y hy ↦ hs.induction₂' (fun a b ↦ a ∈ t → b ∈ t) (fun a ha ↦ ?_)
    (fun _ _ _ _ _ _ h₁ h₂ h ↦ h₂ (h₁ h)) hxs hy hxt
  by_cases hat : a ∈ t
  · filter_upwards [h a ⟨ha, hat⟩] with b hb using ⟨fun _ ↦ hb, fun _ ↦ hat⟩
  · filter_upwards [nhdsWithin_le_nhds (ht.isOpen_compl.mem_nhds hat)] with b hb
      using ⟨fun h ↦ absurd h hat, fun h ↦ absurd h hb⟩

/-- To show that a set `s` with a preconnected subset `k` is preconnected, it is enough to rule out
that `s` is the union of two nonempty sets `A` and `B`, neither of which meets the closure of the
other, with `k ⊆ A`. -/
theorem IsPreconnected.of_forall_not_separated {k : Set α} (hk : IsPreconnected k) (hks : k ⊆ s)
    (H : ∀ A B : Set α, s = A ∪ B → Disjoint (closure A) B → Disjoint A (closure B) → k ⊆ A →
      A.Nonempty → B.Nonempty → False) : IsPreconnected s := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub huv
  -- By symmetry, `k` lies in `u`.
  wlog hku : k ⊆ u generalizing u v
  · have hkv : k ⊆ v := (isPreconnected_iff_subset_of_disjoint.1 hk u v hu hv (hks.trans hsub)
      (subset_empty_iff.1 (huv ▸ inter_subset_inter_left _ hks))).resolve_left hku
    exact (this v u hv hu (union_comm u v ▸ hsub) (inter_comm u v ▸ huv) hkv).symm
  by_contra! hne
  obtain ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩ := hne.imp not_subset.1 not_subset.1
  have hdisj : ∀ z ∈ s, z ∈ u → z ∉ v := fun z hz hzu hzv ↦ huv.subset ⟨hz, hzu, hzv⟩
  have huv' : Disjoint (s ∩ u) v := disjoint_left.2 fun z hz ↦ hdisj z hz.1 hz.2
  have hvu : Disjoint u (s ∩ v) := disjoint_left.2 fun z hzu hz ↦ hdisj z hz.1 hzu hz.2
  exact H (s ∩ u) (s ∩ v) (by rw [← inter_union_distrib_left, inter_eq_left.2 hsub])
    ((huv'.closure_left hv).mono_right inter_subset_right)
    ((hvu.closure_right hu).mono_left inter_subset_right) (subset_inter hks hku)
    ⟨y, hy, (hsub hy).resolve_right hyv⟩ ⟨x, hx, (hsub hx).resolve_left hxu⟩

/-- The connected component of a point `x ∈ t` in a set `s` lies in a closed set `t` if, at each
point of `s ∩ t`, the set `t` contains all nearby points of `s`. -/
theorem IsClosed.connectedComponentIn_subset_of_mem_nhdsWithin {x : α} (ht : IsClosed t)
    (h : ∀ y ∈ s ∩ t, t ∈ 𝓝[s] y) (hx : x ∈ t) : connectedComponentIn s x ⊆ t := by
  by_cases hxs : x ∈ s
  · refine (isPreconnected_connectedComponentIn).subset_of_mem_nhdsWithin ht
      (fun y hy ↦ ?_) ⟨x, mem_connectedComponentIn hxs, hx⟩
    exact nhdsWithin_mono y (connectedComponentIn_subset s x) (h y ⟨connectedComponentIn_subset
      s x hy.1, hy.2⟩)
  · rw [connectedComponentIn_eq_empty hxs]
    exact empty_subset t

/-- A continuous closed map that is open on a set containing the open component of `x` maps
that component onto the connected component of `i x`. -/
theorem IsClosedMap.image_connectedComponent_of_subset
    {β : Type*} [TopologicalSpace β] {i : α → β}
    (hi : IsClosedMap i) (hic : Continuous i) (hs : IsOpenMap (s.domRestrict i)) (x : α)
    (hopen : IsOpen (connectedComponent x))
    (hx : connectedComponent x ⊆ s) : i '' connectedComponent x = connectedComponent (i x) := by
  have hOpen : IsOpen (i '' connectedComponent x) := by
    have h := hs _ (hopen.preimage continuous_subtypeVal)
    rwa [Set.image_domRestrict, inter_eq_left.2 hx] at h
  have hmem : i x ∈ i '' connectedComponent x := mem_image_of_mem _ mem_connectedComponent
  exact ((isPreconnected_connectedComponent.image i hic.continuousOn).subset_connectedComponent
    hmem).antisymm (IsClopen.connectedComponent_subset
      ⟨hi _ isClosed_connectedComponent, hOpen⟩ hmem)

/-- For a coinducing map `f` with preconnected fibres, every clopen subset of the source is the
preimage of a clopen subset of the target: it is a union of fibres. -/
theorem Topology.IsCoinducing.exists_isClopen_preimage_eq_of_isPreconnected
    {β : Type*} [TopologicalSpace β] {f : α → β} (hf : IsCoinducing f)
    (hfib : ∀ b, IsPreconnected (f ⁻¹' {b})) (hs : IsClopen s) :
    ∃ t, IsClopen t ∧ f ⁻¹' t = s := by
  have h : f ⁻¹' (f '' s) = s := (subset_preimage_image f s).antisymm' fun y ⟨z, hz, hzy⟩ ↦
    (hfib (f y)).subset_isClopen hs ⟨z, hzy, hz⟩ rfl
  exact ⟨f '' s, ⟨hf.isClosed_preimage.mp (h.symm ▸ hs.isClosed),
    hf.isOpen_preimage.mp (h.symm ▸ hs.isOpen)⟩, h⟩

namespace TauCeti

open Set.Notation in
/-- When the frontier of `u` misses `v`, the points of `v` in `u` are those in the interior of `u`,
so they form a clopen subset of `v`. This is `isClopen_preimage_val` without the assumption that
`u` is open. -/
theorem isClopen_preimage_val_of_disjoint_frontier {u v : Set α} (h : Disjoint (frontier u) v) :
    IsClopen (v ↓∩ u) := by
  have hu : v ↓∩ u = v ↓∩ interior u := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ interior_subset (s := u) hx⟩
    by_contra hx'
    exact h.notMem_of_mem_right x.property ⟨subset_closure hx, hx'⟩
  rw [hu]
  exact isClopen_preimage_val isOpen_interior (h.mono_left frontier_interior_subset)

end TauCeti
