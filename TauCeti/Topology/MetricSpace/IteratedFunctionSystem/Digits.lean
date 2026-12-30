/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CodingMap

/-!
# The iterated function system of base `b` expansions

For `b > 1` the maps `x ↦ (x + d) / b` of `ℝ`, for the digits `d < b`, put the digit `d` in front of
a base `b` expansion `0.d₀d₁d₂…`. So the value of an expansion as a function of its digits,
Mathlib's `Real.ofDigits`, is the coding map of this iterated function system.

## Main definitions and results

* `TauCeti.digitIFS`: the system of the maps `x ↦ (x + d) / b`.
* `TauCeti.isCodingMap_ofDigits`: `Real.ofDigits` is a coding map for it.
* `TauCeti.isAttractor_digitIFS`: its attractor is `[0, 1]`.
-/

public section

open Set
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
    rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
    simp [Real.ofDigitsTerm]
    ring

/-- The attractor of the maps `x ↦ (x + d) / b`, `d < b`, is `[0, 1]`: every point of `[0, 1]` has a
base `b` expansion. -/
theorem isAttractor_digitIFS (hb : 1 < b) : (digitIFS hb).IsAttractor (Icc 0 1) where
  isCompact := isCompact_Icc
  nonempty := by simp
  iUnion_image_eq := by
    have h : range (Real.ofDigits (b := b)) = Icc 0 1 :=
      Subset.antisymm
        (range_subset_iff.2 fun d ↦ ⟨Real.ofDigits_nonneg d, Real.ofDigits_le_one d⟩)
        (Real.ofDigits_SurjOn hb).subset_range
    rw [← h, (isCodingMap_ofDigits hb).iUnion_image_range]

end TauCeti
