/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Monotone

/-!
# Gaps of closed sets in a linear order

Between two points of a closed set, each point belongs to a closed interval with
endpoints in the set and no data strictly between them. This permits interpolation by chords.
-/

public section

open Set

/-- A point between two data sites is bracketed by consecutive sites, possibly equal. -/
theorem IsClosed.exists_gap_of_mem_Icc {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {s : Set α} {a b x : α}
    (hs : IsClosed s) (ha : a ∈ s) (hb : b ∈ s)
    (hx : x ∈ Icc a b) :
    ∃ l ∈ s, ∃ r ∈ s, a ≤ l ∧ r ≤ b ∧ x ∈ Icc l r ∧ ∀ z ∈ s, z ≤ l ∨ r ≤ z := by
  have hl := (hs.inter isClosed_Iic).isGreatest_csSup ⟨a, ha, hx.1⟩
    (bddAbove_Iic.mono inter_subset_right)
  have hr := (hs.inter isClosed_Ici).isLeast_csInf ⟨b, hb, hx.2⟩
    (bddBelow_Ici.mono inter_subset_right)
  exact ⟨_, hl.1.1, _, hr.1.1, hl.2 ⟨ha, hx.1⟩, hr.2 ⟨hb, hx.2⟩, ⟨hl.1.2, hr.1.2⟩,
    fun z hz ↦ (le_total z x).imp (fun h ↦ hl.2 ⟨hz, h⟩) (fun h ↦ hr.2 ⟨hz, h⟩)⟩
