/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen

/-!
# Relatively clopen subsets of a preconnected set

A preconnected set `s` lies in a closed set `t` that it meets, as soon as `t` contains all points
of `s` near each point of `s ∩ t` (`IsPreconnected.subset_of_mem_nhdsWithin`): then `s ∩ t` is
open and closed in `s`. Applied to the connected component of a point in a set `s`
(`connectedComponentIn_subset_of_mem_nhdsWithin`), this turns a property that propagates to
nearby points of `s` into one that holds on the whole component.

This is the form in which the frontier condition of a decomposition is globalized: if the closure
of a piece contains every point of another piece near each of their common points, then a
connected component of the second piece meeting that closure lies in it.
-/

public section

open Set Topology

variable {α : Type*} [TopologicalSpace α] {s t : Set α}

/-- A preconnected set `s` meeting a closed set `t` lies in `t` if, at each point of `s ∩ t`, the
set `t` contains all nearby points of `s`. -/
theorem IsPreconnected.subset_of_mem_nhdsWithin (hs : IsPreconnected s) (ht : IsClosed t)
    (h : ∀ x ∈ s ∩ t, t ∈ 𝓝[s] x) (hst : (s ∩ t).Nonempty) : s ⊆ t := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  -- The trace of `t` on `s` is closed, and open since it is a neighbourhood of each of its points.
  have hclopen : IsClopen ((↑) ⁻¹' t : Set s) := by
    refine ⟨ht.preimage continuous_subtypeVal, isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
    rw [mem_nhds_subtype_iff_nhdsWithin, Subtype.image_preimage_coe]
    exact Filter.inter_mem self_mem_nhdsWithin (h x ⟨x.property, hx⟩)
  obtain ⟨x, hxs, hxt⟩ := hst
  intro y hy
  have huniv := hclopen.eq_univ ⟨⟨x, hxs⟩, hxt⟩
  exact (Set.ext_iff.1 huniv ⟨y, hy⟩).2 trivial

/-- The connected component of a point `x ∈ t` in a set `s` lies in a closed set `t` if, at each
point of `s ∩ t`, the set `t` contains all nearby points of `s`. -/
theorem connectedComponentIn_subset_of_mem_nhdsWithin {x : α} (ht : IsClosed t)
    (h : ∀ y ∈ s ∩ t, t ∈ 𝓝[s] y) (hx : x ∈ t) : connectedComponentIn s x ⊆ t := by
  by_cases hxs : x ∈ s
  · refine (isPreconnected_connectedComponentIn).subset_of_mem_nhdsWithin ht
      (fun y hy ↦ ?_) ⟨x, mem_connectedComponentIn hxs, hx⟩
    exact nhdsWithin_mono y (connectedComponentIn_subset s x) (h y ⟨connectedComponentIn_subset
      s x hy.1, hy.2⟩)
  · rw [connectedComponentIn_eq_empty hxs]
    exact empty_subset t
