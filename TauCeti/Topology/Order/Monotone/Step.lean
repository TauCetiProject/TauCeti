/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Bounds from monotonicity under unit steps

A function on the reals with values in a preorder with an order-closed topology,
decreasing under unit steps on a half-line and converging at infinity, is
bounded below by its limit there. This lets recurrence relations give bounds even without
monotonicity between consecutive steps, for example in estimates for special functions.

The argument is adapted from `nonneg_of_antitone_step_of_tendsto` in
`DLMF/Gamma/Inequalities.lean` of B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).
-/

public section

open Filter Topology

namespace TauCeti

/-- The value at `x` of a function from the reals to a preorder with an order-closed topology,
decreasing under unit steps on `[x, ∞)`, bounds its limit at infinity from above. -/
theorem le_of_add_one_le_of_tendsto {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderClosedTopology α] {f : ℝ → α} {x : ℝ} {l : α}
    (hstep : ∀ y, x ≤ y → f (y + 1) ≤ f y) (hlim : Tendsto f atTop (𝓝 l)) : l ≤ f x := by
  have hanti : Antitone fun k : ℕ => f (x + k) := antitone_nat_of_succ_le fun k => by
    rw [Nat.cast_succ, ← add_assoc]
    exact hstep _ (le_add_of_nonneg_right (Nat.cast_nonneg k))
  simpa using hanti.le_of_tendsto
    (hlim.comp (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)) 0

end TauCeti
