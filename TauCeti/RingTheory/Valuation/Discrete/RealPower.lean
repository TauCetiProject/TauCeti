/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
import Mathlib.Tactic.FieldSimp

/-!
# Real powers of values of a rank-one discrete valuation

A rank-one discrete valuation with values in the nonnegative reals is determined away from its
support by the integer-normalized order and the value of any element of value strictly between
zero and one. The valuation of an element is a real power of that fixed value, with exponent
the ratio of the two integer orders.
-/

public section

open scoped NNReal

namespace Valuation

variable {R : Type*} [Ring R] (w : Valuation R ℝ≥0) [w.IsRankOneDiscrete]

/-- Away from the valuation support, values are recovered from their normalized integer
orders relative to any element whose value is strictly between zero and one. -/
theorem coe_eq_rpow_ord_div_ord {b x : R} (hb : w b ≠ 0) (hb1 : w b < 1)
    (hx : w x ≠ 0) : (w x : ℝ) = (w b : ℝ) ^
      ((ord w.discreteNormalization x : ℝ) / (ord w.discreteNormalization b : ℝ)) := by
  let r : ℝ := ((IsRankOneDiscrete.generator w : ℝ≥0) : ℝ)
  have hn (a : R) (ha : w a ≠ 0) :
      (w a : ℝ) = r ^ (ord w.discreteNormalization a : ℝ) := by
    have hv := (w.ord_discreteNormalization_eq_iff ha).mp rfl
    rw [Real.rpow_intCast]
    have hvR := congrArg (fun y : ℝ≥0 ↦ (y : ℝ)) hv
    simpa only [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, r] using hvR
  have hr : 0 ≤ r := NNReal.coe_nonneg _
  have hpos := (w.ord_discreteNormalization_pos_iff hb).mpr hb1
  rw [hn x hx, hn b hb, ← Real.rpow_mul hr]
  congr 1
  field_simp [Int.cast_ne_zero.mpr hpos.ne']

end Valuation
