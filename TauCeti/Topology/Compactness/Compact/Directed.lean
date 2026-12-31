/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact

/-!
# Neighbourhoods of directed intersections of closed sets

For a downward directed family of closed sets with a compact member, every neighbourhood of the
intersection contains a member of the family (`IsCompact.exists_subset_of_directed`). This lets
one replace the intersection by a single set when proving a neighbourhood inclusion.
-/

public section

open Set Topology

namespace IsCompact

variable {X : Type*} [TopologicalSpace X]

/-- Let `V` be a downward directed family of closed sets, at least one of them compact. Then every
neighbourhood of the intersection of the `V i` contains some `V i`. If all the `V i` are compact,
this is `exists_subset_nhds_of_isCompact'`. -/
theorem exists_subset_of_directed {ι : Type*} {V : ι → Set X} {i₀ : ι}
    (hcomp : IsCompact (V i₀)) (hclosed : ∀ i, IsClosed (V i)) (hdir : Directed (· ⊇ ·) V)
    {U : Set X} (hU : U ∈ 𝓝ˢ (⋂ i, V i)) : ∃ i, V i ⊆ U := by
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨W, hW, hVW, hWU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨i, hi⟩ := (hcomp.diff hW).elim_directed_family_closed V hclosed
    (disjoint_left.2 fun _ hx hxV ↦ hx.2 (hVW hxV)) hdir
  obtain ⟨k, hki, hk₀⟩ := hdir i i₀
  exact ⟨k, fun _ hx ↦ hWU (by_contra fun hxW ↦ disjoint_left.1 hi ⟨hk₀ hx, hxW⟩ (hki hx))⟩

end IsCompact
