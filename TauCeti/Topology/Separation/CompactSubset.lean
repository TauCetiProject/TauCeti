/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Compact subsets of Hausdorff spaces missing a point

A compact set `K` of a Hausdorff space need not be a neighbourhood of any of its points, but near
a point `x ≠ a` it can be replaced by a compact set that misses `a`
(`IsCompact.exists_isCompact_notMem_eventually`). No local compactness is assumed.
-/

public section

open Topology

/-- For a compact set `K` of a Hausdorff space and points `x ≠ a`, some compact set misses `a` and
contains all points of `K` close to `x`. -/
theorem IsCompact.exists_isCompact_notMem_eventually {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) {x a : X} (hx : x ≠ a) :
    ∃ K' : Set X, IsCompact K' ∧ a ∉ K' ∧ ∀ᶠ y in 𝓝 x, y ∈ K → y ∈ K' := by
  obtain ⟨U, V, hU, hV, hxU, haV, hUV⟩ := t2_separation hx
  exact ⟨K \ V, hK.diff hV, fun h ↦ h.2 haV,
    (hU.eventually_mem hxU).mono fun y hy hyK ↦ ⟨hyK, hUV.notMem_of_mem_left hy⟩⟩
