/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Topology.Order.OrderClosed

/-!
# Rounding is locally constant away from the half-integers

`round x` is the integer nearest to `x`. At a point which is not halfway between two integers,
rounding is locally constant (`TauCeti.eventually_round_eq`).
-/

public section

open Filter Set Topology

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
  [TopologicalSpace K] [OrderClosedTopology K]

/-- Rounding is locally constant at a point which is not halfway between two integers. -/
theorem eventually_round_eq {x : K} (hx : |x - round x| < 1 / 2) :
    ∀ᶠ y in 𝓝 x, round y = round x := by
  have hmem : x ∈ Ioo ((round x : K) - 1 / 2) (round x + 1 / 2) := by
    rw [abs_lt] at hx
    constructor <;> linarith
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
  exact round_eq_iff.2 ⟨hy.1.le, hy.2⟩

end TauCeti
