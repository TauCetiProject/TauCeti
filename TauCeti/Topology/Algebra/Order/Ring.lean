/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Order.OrderClosed

/-!
# Strict bounds on affine functions near zero

In a linearly ordered semiring with continuous addition and multiplication and an order-closed
topology, a strict bound on the value `a` at `ε = 0` of an affine function `ε ↦ a + b ε` persists
for all `ε` near `0`.

## Main results

* `TauCeti.tendsto_add_mul_nhds_zero`: `a + b ε` tends to `a` as `ε` tends to `0`.
* `TauCeti.eventually_add_mul_lt`: if `a < c`, then `a + b ε < c` for `ε` near `0`.
* `TauCeti.eventually_lt_add_mul`: if `c < a`, then `c < a + b ε` for `ε` near `0`.

These give the sides of a point on a straight arc in a torus: moving a small distance `ε` off
the arc in a fixed direction changes each linear coordinate affinely in `ε`.
-/

public section

open Filter Topology

namespace TauCeti

variable {R : Type*} [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [ContinuousAdd R]
  [ContinuousMul R]

/-- The affine function `ε ↦ a + b ε` tends to its value `a` at `0`. -/
theorem tendsto_add_mul_nhds_zero (a b : R) :
    Tendsto (fun ε ↦ a + b * ε) (𝓝 0) (𝓝 a) :=
  (continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 a (by simp)

variable [LinearOrder R] [OrderClosedTopology R] {a b c : R}

/-- An affine function `a + b ε` of `ε` that is below `c` at `ε = 0` stays below `c` near `0`. -/
theorem eventually_add_mul_lt (h : a < c) : ∀ᶠ ε in 𝓝 (0 : R), a + b * ε < c :=
  (tendsto_add_mul_nhds_zero a b).eventually_lt_const h

/-- An affine function `a + b ε` of `ε` that is above `c` at `ε = 0` stays above `c` near `0`. -/
theorem eventually_lt_add_mul (h : c < a) : ∀ᶠ ε in 𝓝 (0 : R), c < a + b * ε :=
  (tendsto_add_mul_nhds_zero a b).eventually_const_lt h

end TauCeti
