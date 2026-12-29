/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Maps.Proper.Basic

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

A map that is both open and closed sends clopen sets to clopen sets. Over a preconnected space, all
its nonempty clopen subsets therefore meet every fibre, so a single preconnected fibre forces the
source to be preconnected (`IsOpenMap.preconnectedSpace_of_isClosedMap`). For instance, for a
proper map `F : X → G` and a continuous map `h : U → G` with `U` preconnected, the projection of the
fibre product `X ×_G U` to `U` is closed, so `X ×_G U` is preconnected as soon as `F` is open at its
points and one fibre of `F` over a value of `h` is preconnected
(`TauCeti.preconnectedSpace_fiberProduct`).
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

/-- **One preconnected fibre suffices for an open and closed map.** If `f` is an open and closed map
to a preconnected space and one fibre of `f` is preconnected, then the source is preconnected. The
map `f` need not be continuous, nor the fibre nonempty. -/
theorem IsOpenMap.preconnectedSpace_of_isClosedMap {β : Type*} [TopologicalSpace β]
    [PreconnectedSpace β] {f : α → β} (ho : IsOpenMap f) (hc : IsClosedMap f) {b : β}
    (hb : IsPreconnected (f ⁻¹' {b})) : PreconnectedSpace α := by
  -- The image of a nonempty clopen set is clopen, hence everything, so every nonempty clopen set
  -- meets the given fibre; a clopen set and its complement cannot both do so.
  have key {u : Set α} (hu : IsClopen u) (hne : u.Nonempty) : ((f ⁻¹' {b}) ∩ u).Nonempty := by
    obtain ⟨x, hx, hxb⟩ : b ∈ f '' u :=
      (IsClopen.eq_univ ⟨hc u hu.isClosed, ho u hu.isOpen⟩ (hne.image f)) ▸ mem_univ b
    exact ⟨x, hxb, hx⟩
  refine preconnectedSpace_iff_clopen.2 fun u hu ↦ ?_
  by_contra! h
  obtain ⟨x, hxb, hx⟩ := key hu.compl (nonempty_compl.2 h.2)
  exact hx (hb.subset_isClopen hu (key hu h.1) hxb)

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

/-- **Fibre products along a map that is open at their points.** Let `F : X → G` be a proper map and
`h : U → G` a continuous map from a preconnected space. If `F` is open at the points of `X ×_G U`
and one fibre `F⁻¹(h u₀)` is preconnected, then `X ×_G U` is preconnected. -/
theorem preconnectedSpace_fiberProduct {X U G : Type*} [TopologicalSpace X]
    [TopologicalSpace U] [TopologicalSpace G] [PreconnectedSpace U]
    {F : X → G} {h : U → G} (hF : IsProperMap F) (hh : Continuous h)
    (hopen : ∀ x u, F x = h u → 𝓝 (F x) ≤ Filter.map F (𝓝 x)) {u₀ : U}
    (h₀ : IsPreconnected (F ⁻¹' {h u₀})) :
    PreconnectedSpace {q : X × U | F q.1 = h q.2} := by
  -- The projection to `U` is open and closed; its image of a closed set `K ∩ (X ×_G U)` is the
  -- preimage of the closed set `(F × id)(K)` under `u ↦ (h u, u)`.
  have hclosed : IsClosedMap fun q : {q : X × U | F q.1 = h q.2} ↦ q.val.2 := by
    intro C hC
    obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.1 hC
    convert (hF.universally_closed U K hK).preimage (hh.prodMk continuous_id) using 1
    ext u
    constructor
    · rintro ⟨⟨⟨x, v⟩, hxv⟩, hxK, rfl⟩
      exact ⟨(x, v), hxK, Prod.ext hxv rfl⟩
    · rintro ⟨⟨x, v⟩, hxK, hxv⟩
      obtain ⟨h₁, rfl : v = u⟩ := Prod.ext_iff.1 hxv
      exact ⟨⟨(x, v), h₁⟩, hxK, rfl⟩
  refine IsOpenMap.preconnectedSpace_of_isClosedMap
    (f := fun q : {q : X × U | F q.1 = h q.2} ↦ q.val.2) ?_ hclosed (b := u₀) ?_
  · refine IsOpenMap.of_nhds_le ?_
    rintro ⟨⟨x, u⟩, hxu⟩ s hs
    rw [Filter.mem_map, nhds_subtype_eq_comap, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ht
    have hFA : F '' A ∈ 𝓝 (h u) := hxu ▸ hopen x u hxu (Filter.image_mem_map hA)
    filter_upwards [hB, hh.continuousAt hFA] with v hvB ⟨y, hyA, hy⟩
    exact hts (a := ⟨(y, v), hy⟩) (hAB ⟨hyA, hvB⟩)
  · have := isPreconnected_iff_preconnectedSpace.1 h₀
    convert isPreconnected_range (f := fun x : F ⁻¹' {h u₀} ↦
      (⟨(x, u₀), x.property⟩ : {q : X × U | F q.1 = h q.2})) (by fun_prop) using 1
    ext ⟨⟨x, u⟩, hxu⟩
    constructor
    · rintro rfl
      exact ⟨⟨x, hxu⟩, rfl⟩
    · rintro ⟨y, hy⟩
      exact (congrArg (fun q ↦ q.val.2) hy).symm

end TauCeti
