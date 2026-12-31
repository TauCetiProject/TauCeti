/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Positivity

/-!
# Continuity of `(1 + t ^ 2)⁻¹` and `t / (1 + t ^ 2)`

In a linearly ordered field with a compatible topology, such as `ℝ`, the denominator `1 + t ^ 2`
has no zeros, so the functions `(1 + t ^ 2)⁻¹` (`TauCeti.continuous_inv_one_add_sq`) and
`t / (1 + t ^ 2)` (`TauCeti.continuous_div_one_add_sq`) are continuous. The bounds for the second
function are in `TauCeti.Algebra.Order.Field.DivOneAddSq`.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [IsTopologicalSemiring K] [ContinuousInv₀ K]

/-- The function `t ↦ (1 + t ^ 2)⁻¹` is continuous. -/
theorem continuous_inv_one_add_sq : Continuous fun t : K ↦ (1 + t ^ 2)⁻¹ :=
  (continuous_const.add (continuous_pow 2)).inv₀ fun t ↦
    (by positivity : (0 : K) < 1 + t ^ 2).ne'

/-- The function `t ↦ t / (1 + t ^ 2)` is continuous. -/
theorem continuous_div_one_add_sq : Continuous fun t : K ↦ t / (1 + t ^ 2) :=
  continuous_id.div (continuous_const.add (continuous_pow 2)) fun t ↦
    (by positivity : (0 : K) < 1 + t ^ 2).ne'

end TauCeti
