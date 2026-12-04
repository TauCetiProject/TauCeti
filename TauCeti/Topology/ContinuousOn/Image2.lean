/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import Mathlib.Data.Set.NAry
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic

/-!
# Binary images under continuous maps

A binary map continuous on a product preserves compactness and connectedness of the factors.
These forms apply directly to set-valued operations expressed using `Set.image2`, including
operations that are continuous only on the sets in question.
-/

public section

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
  {s : Set α} {t : Set β} {f : α → β → γ}

/-- The binary image of compact sets under a map continuous on their product is compact. -/
theorem IsCompact.image2_of_continuousOn (hs : IsCompact s) (ht : IsCompact t)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ t)) : IsCompact (Set.image2 f s t) := by
  rw [← Set.image_uncurry_prod]
  exact (hs.prod ht).image_of_continuousOn hf

/-- The binary image of connected sets under a map continuous on their product is connected. -/
theorem IsConnected.image2_of_continuousOn (hs : IsConnected s) (ht : IsConnected t)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ t)) : IsConnected (Set.image2 f s t) := by
  rw [← Set.image_uncurry_prod]
  exact (hs.prod ht).image _ hf
