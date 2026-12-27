/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Order.Basic

/-!
# Decay along the cofinite filter from bounds on upper sets

Let `u` and `v` be families on an order whose lower sets `Set.Iic a` are finite, with values in a
linear order with the order topology. Suppose `v` is bounded below by `0` and, at each `a`, above
by every upper bound of `u` on the upper set `Set.Ici a`. If `u` tends to `0` along the cofinite
filter, so does `v` (`TauCeti.tendsto_cofinite_nhds_zero_of_forall_ge_le`): outside the finitely
many `a` below some `b` with `u b` not small, all values of `u` above `a` are small.

For instance, for multi-indices `a : ι → ℕ`, if the coefficient of some transform of a function at
`a` is controlled by the coefficients of the function at all multi-indices above `a`, then the
transformed coefficients tend to zero when the original ones do.
-/

public section

open Filter Topology

namespace TauCeti

/-- If a family `v` with values at least `0` is bounded at each `a` by every bound of `u` on the
upper set of `a`, then `v` tends to zero along the cofinite filter when `u` does, on an order
whose lower sets `Set.Iic a` are finite. -/
theorem tendsto_cofinite_nhds_zero_of_forall_ge_le {α β : Type*} [Preorder α]
    [LocallyFiniteOrderBot α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β] [Zero β]
    {u v : α → β} (hv : ∀ a, 0 ≤ v a) (huv : ∀ a C, (∀ b, a ≤ b → u b ≤ C) → v a ≤ C)
    (hu : Tendsto u cofinite (𝓝 0)) :
    Tendsto v cofinite (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc ↦ Eventually.of_forall fun a ↦ hc.trans_le (hv a),
    fun ε hε ↦ ?_⟩
  -- A bound `c < ε` exceeded by only finitely many values of `u`: a value strictly between `0`
  -- and `ε` if there is one, and `0` otherwise.
  obtain ⟨c, hcε, hS⟩ : ∃ c < ε, {b | c < u b}.Finite := by
    by_cases h : ∃ c, 0 < c ∧ c < ε
    · obtain ⟨c, hc, hcε⟩ := h
      exact ⟨c, hcε, (eventually_cofinite.1 (hu.eventually (gt_mem_nhds hc))).subset
        fun b hb ↦ not_lt.2 (le_of_lt hb)⟩
    · push Not at h
      exact ⟨0, hε, (eventually_cofinite.1 (hu.eventually (gt_mem_nhds hε))).subset
        fun b hb ↦ not_lt.2 (h _ hb)⟩
  -- Outside the finitely many `a` below some `b` with `c < u b`, every `u b` above `a` is at most
  -- `c`.
  refine eventually_cofinite.2 <| (hS.biUnion fun b _ ↦ Set.finite_Iic b).subset fun a ha ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_ofPred_eq, exists_prop]
  by_contra hbad
  push Not at hbad
  exact ha ((huv a c fun b hab ↦ not_lt.1 fun hb ↦ hbad b hb hab).trans_lt hcε)

end TauCeti
