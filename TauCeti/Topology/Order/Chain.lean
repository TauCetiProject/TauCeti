/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain
public import Mathlib.Topology.Order.OrderClosed

/-!
# Closure of a chain

In a topological preorder with closed order relation, the closure of a chain is a chain.
This gives a closed carrying set for a measure obtained from a monotone parametrization.
-/

public section

open Set

/-- The closure of a chain is a chain when the order relation is closed. -/
theorem IsChain.closure {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderClosedTopology α] {s : Set α} (hs : IsChain (· ≤ ·) s) :
    IsChain (· ≤ ·) (closure s) := by
  have hclosed : IsClosed {p : α × α | p.1 ≤ p.2 ∨ p.2 ≤ p.1} :=
    isClosed_le_prod.union isClosed_le_prod'
  have hsub : s ×ˢ s ⊆ {p : α × α | p.1 ≤ p.2 ∨ p.2 ≤ p.1} :=
    fun p hp ↦ hs.total hp.1 hp.2
  intro x hx y hy _
  exact closure_minimal hsub hclosed (by simpa only [closure_prod_eq] using mk_mem_prod hx hy)
