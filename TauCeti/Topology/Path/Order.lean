/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Connected.Arcwise

/-!
# Paths and arcs in linearly ordered spaces

In a linearly ordered space a path from `a` to `b` passes through every point between `a` and `b`,
and an injective one through no other point. So an arc is determined, as a set, by its ends: it is
the interval `Set.uIcc a b`. If `a` and `b` are joined by a path at all, they are therefore joined
in a set exactly when the set contains the interval between them.

## Main results

* `Path.uIcc_subset_range`: a path passes through every point between its ends.
* `Path.range_eq_uIcc_of_injective`: the range of an injective path is the interval between its
  ends.
* `Joined.joinedIn_iff_uIcc_subset`: two points that are joined by a path are joined in a set
  exactly when the set contains the interval between them.
-/

public section

open Function Set

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] {a b : α}

/-- A path in a linearly ordered space passes through every point between its ends. -/
theorem Path.uIcc_subset_range (γ : Path a b) : uIcc a b ⊆ range γ :=
  (isPreconnected_range γ.continuous).ordConnected.uIcc_subset γ.source_mem_range
    γ.target_mem_range

/-- The range of an injective path in a linearly ordered space is the interval between its ends. -/
theorem Path.range_eq_uIcc_of_injective {γ : Path a b} (hγ : Injective γ) :
    range γ = uIcc a b := by
  refine (range_subset_iff.2 fun t ↦ ?_).antisymm γ.uIcc_subset_range
  suffices γ t ∈ uIcc (γ 0) (γ 1) by rwa [γ.source, γ.target] at this
  rcases γ.continuous.strictMono_of_inj_boundedOrder' hγ with h | h
  · exact Icc_subset_uIcc ⟨h.monotone unitInterval.nonneg', h.monotone unitInterval.le_one'⟩
  · exact Icc_subset_uIcc' ⟨h.antitone unitInterval.le_one', h.antitone unitInterval.nonneg'⟩

/-- Two points of a linearly ordered space that are joined by a path are joined by a path in a given
set exactly when the set contains the interval between them. -/
theorem Joined.joinedIn_iff_uIcc_subset (h : Joined a b) {F : Set α} :
    JoinedIn F a b ↔ uIcc a b ⊆ F := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ γ.uIcc_subset_range.trans (range_subset_iff.2 hγ), fun hF ↦ ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl (hF left_mem_uIcc)
  · obtain ⟨γ, hγ⟩ := h.exists_injective_path hab
    exact ⟨γ, range_subset_iff.1 ((Path.range_eq_uIcc_of_injective hγ).trans_subset hF)⟩
