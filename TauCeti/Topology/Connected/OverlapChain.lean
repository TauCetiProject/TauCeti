/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
import TauCeti.Topology.Connected.Basic

/-!
# Connected components of a union of open preconnected sets

Let `s i`, for `i` in an index set `t`, be open preconnected sets. Call two indices *linked* when
the corresponding sets meet. Then a point `y` lies in the connected component of a point `x` in
`⋃ i ∈ t, s i` exactly when a finite chain of linked indices leads from a set containing `x` to
a set containing `y` (`TauCeti.mem_connectedComponentIn_biUnion_iff`, and
`TauCeti.mem_connectedComponentIn_iUnion_iff` for a whole indexed family). So the component of `x`
is the union of the members reached by chains from a member containing `x`
(`TauCeti.connectedComponentIn_biUnion_eq`). The typical example is a union of open balls in a
real normed space; this is how the clusters of a Boolean model of continuum percolation are
described.

One direction needs no openness: the members reached by a chain from a member containing `x` lie
in the component of `x` (`TauCeti.subset_connectedComponentIn_biUnion_of_reflTransGen`).

The statements and proofs, except `TauCeti.connectedComponentIn_biUnion_eq`, are adapted from the
unmerged Tau Ceti pull request 62474 by the GitHub user blakeyoung1983.
-/

public section

open Set Relation

namespace TauCeti

variable {α ι : Type*} [TopologicalSpace α] {t : Set ι} {s : ι → Set α}

/-- **Chains of meeting preconnected sets stay in one component.** If the sets `s i`, `i ∈ t`, are
preconnected, `x ∈ s i` with `i ∈ t`, and `j` is reached from `i` by a chain of indices of `t`
whose consecutive sets meet, then `s j` lies in the connected component of `x` in
`⋃ i ∈ t, s i`. -/
theorem subset_connectedComponentIn_biUnion_of_reflTransGen
    (hsc : ∀ i ∈ t, IsPreconnected (s i)) {i j : ι} {x : α} (hi : i ∈ t) (hx : x ∈ s i)
    (h : ReflTransGen (fun i j ↦ i ∈ t ∧ j ∈ t ∧ (s i ∩ s j).Nonempty) i j) :
    s j ⊆ connectedComponentIn (⋃ i ∈ t, s i) x := by
  induction h with
  | refl => exact (hsc i hi).subset_connectedComponentIn hx (subset_biUnion_of_mem hi)
  | tail _ hkl ih =>
    obtain ⟨-, hl, z, hzk, hzl⟩ := hkl
    rw [connectedComponentIn_eq (ih hzk)]
    exact (hsc _ hl).subset_connectedComponentIn hzl (subset_biUnion_of_mem hl)

/-- **Components of a union of open preconnected sets.** For open preconnected sets `s i`,
`i ∈ t`, a point `y` lies in the connected component of `x` in `⋃ i ∈ t, s i` exactly when there
are `i, j ∈ t` with `x ∈ s i`, `y ∈ s j`, and a chain of indices of `t` from `i` to `j` whose
consecutive sets meet. -/
theorem mem_connectedComponentIn_biUnion_iff (hso : ∀ i ∈ t, IsOpen (s i))
    (hsc : ∀ i ∈ t, IsPreconnected (s i)) {x y : α} :
    y ∈ connectedComponentIn (⋃ i ∈ t, s i) x ↔
      ∃ i ∈ t, ∃ j ∈ t, x ∈ s i ∧ y ∈ s j ∧
        ReflTransGen (fun i j ↦ i ∈ t ∧ j ∈ t ∧ (s i ∩ s j).Nonempty) i j := by
  refine ⟨fun hy ↦ ?_, fun ⟨i, hi, j, _, hx, hy, h⟩ ↦
    subset_connectedComponentIn_biUnion_of_reflTransGen hsc hi hx h hy⟩
  have hxU : x ∈ ⋃ i ∈ t, s i := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxU
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hy)
  refine ⟨i, hi, j, hj, hxi, hyj, ?_⟩
  refine ReflTransGen.mono (fun k l ⟨hk, hl, z, hz, _⟩ ↦ ⟨hk, hl, z, hz⟩) _ _
    (isPreconnected_connectedComponentIn.reflTransGen_of_subset_biUnion hso
      (connectedComponentIn_subset _ _) hi ⟨x, hxi, mem_connectedComponentIn hxU⟩ hj
      ⟨y, hyj, hy⟩)

/-- **Components of a union of open preconnected sets**, for a whole indexed family: `y` lies in
the connected component of `x` in `⋃ i, s i` exactly when there are `i` and `j` with `x ∈ s i`,
`y ∈ s j`, and a chain of indices from `i` to `j` whose consecutive sets meet. -/
theorem mem_connectedComponentIn_iUnion_iff (hso : ∀ i, IsOpen (s i))
    (hsc : ∀ i, IsPreconnected (s i)) {x y : α} :
    y ∈ connectedComponentIn (⋃ i, s i) x ↔
      ∃ i j, x ∈ s i ∧ y ∈ s j ∧ ReflTransGen (fun i j ↦ (s i ∩ s j).Nonempty) i j := by
  simpa using mem_connectedComponentIn_biUnion_iff (t := univ) (fun i _ ↦ hso i) (fun i _ ↦ hsc i)
    (x := x) (y := y)

/-- The connected component of `x` in a union `⋃ i ∈ t, s i` of open preconnected sets is the
union of the members reached, by a chain of indices of `t` whose consecutive sets meet, from a
member containing `x`. -/
theorem connectedComponentIn_biUnion_eq (hso : ∀ i ∈ t, IsOpen (s i))
    (hsc : ∀ i ∈ t, IsPreconnected (s i)) (x : α) :
    connectedComponentIn (⋃ i ∈ t, s i) x =
      ⋃ j ∈ {j | ∃ i ∈ t, x ∈ s i ∧
        ReflTransGen (fun i j ↦ i ∈ t ∧ j ∈ t ∧ (s i ∩ s j).Nonempty) i j}, s j := by
  ext y
  rw [mem_connectedComponentIn_biUnion_iff hso hsc]
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨i, hi, j, _, hx, hy, h⟩ ↦ ⟨j, ⟨i, hi, hx, h⟩, hy⟩,
    fun ⟨j, ⟨i, hi, hx, h⟩, hy⟩ ↦ ⟨i, hi, j, ?_, hx, hy, h⟩⟩
  obtain rfl | ⟨_, _, _, hj, _⟩ := h.cases_tail
  exacts [hi, hj]

end TauCeti
