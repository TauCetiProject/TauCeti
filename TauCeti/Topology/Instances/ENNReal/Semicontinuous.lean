/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Semicontinuity of division in `[0, ∞]`

Division by a constant `d` is continuous on `[0, ∞]` for `d ≠ 0`. For `d = 0` it sends `0` to `0`
and every other number to `∞`, so it is not continuous at `0`, but it is lower semicontinuous
(`ENNReal.lowerSemicontinuous_div_const`).
-/

public section

open Filter
open scoped ENNReal Topology

/-- Division by a constant is lower semicontinuous on `[0, ∞]`, also when the constant is `0`.
Compare Mathlib's `ENNReal.continuous_div_const`, for a nonzero constant. -/
theorem ENNReal.lowerSemicontinuous_div_const (d : ℝ≥0∞) :
    LowerSemicontinuous fun a : ℝ≥0∞ ↦ a / d :=
  lowerSemicontinuous_iff_le_liminf.2 fun a ↦ by
    simpa only [div_eq_mul_inv, Pi.mul_def, id_eq, tendsto_id.liminf_eq, liminf_const] using
      ENNReal.le_liminf_mul (u := id) (v := fun _ ↦ d⁻¹) (f := 𝓝 a)
