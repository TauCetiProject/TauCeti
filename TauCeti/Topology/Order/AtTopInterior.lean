/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.OrderClosed

/-!
# Interiors of sets in `atTop` and `atBot`

In a linear order without a greatest element whose upper rays `Ioi a` are open, the open rays form a
basis of `atTop`, so a set belongs to `atTop` exactly when its interior does
(`TauCeti.interior_mem_atTop`), and dually for `atBot` (`TauCeti.interior_mem_atBot`). So a property
which holds for all large `s` holds on a neighbourhood of every large `s`.
-/

public section

open Filter Set

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] {s : Set α}

/-- A set belongs to `atTop` exactly when its interior does. -/
@[simp]
theorem interior_mem_atTop [ClosedIicTopology α] [NoMaxOrder α] :
    interior s ∈ (atTop : Filter α) ↔ s ∈ (atTop : Filter α) := by
  refine ⟨fun h ↦ mem_of_superset h interior_subset, fun h ↦ ?_⟩
  cases isEmpty_or_nonempty α
  · simp [filter_eq_bot_of_isEmpty]
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 h
  exact mem_of_superset (Ioi_mem_atTop a) (interior_maximal (fun b hb ↦ ha b hb.le) isOpen_Ioi)

/-- A set belongs to `atBot` exactly when its interior does. -/
@[simp]
theorem interior_mem_atBot [ClosedIciTopology α] [NoMinOrder α] :
    interior s ∈ (atBot : Filter α) ↔ s ∈ (atBot : Filter α) :=
  interior_mem_atTop (α := αᵒᵈ)

end TauCeti
