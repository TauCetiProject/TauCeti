/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proper maps and sets with compact closure

Mathlib's `IsProperMap.isCompact_preimage` says that the preimage of a compact set under a proper
map is compact. So a proper map reflects compactness of closures as well as preserving it, and
relative compactness of a set can be checked on its image.

## Main results

* `IsProperMap.isCompact_closure_image_iff`: the image of a set under a proper map has compact
  closure if and only if the set has.
-/

public section

/-- The image of a set under a proper map has compact closure if and only if the set has. No
separation axiom is needed. -/
theorem IsProperMap.isCompact_closure_image_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsProperMap f) {s : Set X} :
    IsCompact (closure (f '' s)) ↔ IsCompact (closure s) := by
  rw [hf.isClosedMap.closure_image_eq_of_continuous hf.continuous]
  exact ⟨fun h ↦ (hf.isCompact_preimage h).of_isClosed_subset isClosed_closure
    (Set.subset_preimage_image f _), fun h ↦ h.image hf.continuous⟩
