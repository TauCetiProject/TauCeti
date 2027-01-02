/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CodingMap
import TauCeti.Analysis.Real.OfDigits

/-!
# The iterated function system of base `b` expansions

For `b > 1` the maps `x ↦ (x + d) / b` of `ℝ`, for the digits `d < b`, put the digit `d` in front of
a base `b` expansion `0.d₀d₁d₂…`. So the value of an expansion as a function of its digits,
Mathlib's `Real.ofDigits`, is the coding map of this iterated function system.

## Main definitions and results

* `TauCeti.digitIFS`: the system of the maps `x ↦ (x + d) / b`.
* `TauCeti.isCodingMap_ofDigits`: `Real.ofDigits` is a coding map for it.
-/

public section

open scoped NNReal

namespace TauCeti

variable {b : ℕ}

/-- The maps `x ↦ (x + d) / b` which put the digit `d` in front of a base `b` expansion. -/
noncomputable def digitIFS (hb : 1 < b) : IFS (Fin b) ℝ where
  toFun d x := (x + (d : ℕ)) / b
  ratio _ := (b : ℝ≥0)⁻¹
  ratio_pos _ := inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb))
  ratio_lt_one _ := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hb)
  lipschitz _ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, add_sub_add_right_eq_sub, abs_div, Nat.abs_cast,
      NNReal.coe_inv, NNReal.coe_natCast, div_eq_inv_mul]

/-- The map of the digit `d` is `x ↦ (x + d) / b`. -/
@[simp]
theorem digitIFS_apply (hb : 1 < b) (d : Fin b) (x : ℝ) : digitIFS hb d x = (x + (d : ℕ)) / b :=
  (rfl)

/-- Every map of the system has the ratio `b⁻¹`. -/
@[simp]
theorem digitIFS_ratio (hb : 1 < b) (d : Fin b) : (digitIFS hb).ratio d = (b : ℝ≥0)⁻¹ :=
  (rfl)

/-- The value of a base `b` expansion is a coding map for `TauCeti.digitIFS`. -/
theorem isCodingMap_ofDigits (hb : 1 < b) : (digitIFS hb).IsCodingMap Real.ofDigits where
  continuous := Real.continuous_ofDigits
  apply_eq d := by
    rw [Real.ofDigits_eq_add_tail d]
    simp [digitIFS]
    ring

end TauCeti
