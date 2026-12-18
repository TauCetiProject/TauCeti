/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Local constancy of the real sign

Away from the origin the real sign function is locally constant
(`Real.eventually_sign_eq_nhds`): near a negative point it is `-1`, near a positive point `1`.
Quantitatively, every `x` with `|x - y| < |y|` has the sign of `y` (`Real.sign_eq_of_abs_sub_lt`).
Mathlib's `continuousAt_sign_of_ne_zero` is the corresponding fact for `SignType.sign`.
-/

public section

open Set Filter Topology

namespace Real

/-- Away from the origin the real sign function is locally constant. -/
theorem eventually_sign_eq_nhds {x : ℝ} (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, sign y = sign x := by
  rcases hx.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy
    rw [sign_of_neg hy, sign_of_neg h]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    rw [sign_of_pos hy, sign_of_pos h]

/-- A real number `x` with `|x - y| < |y|` has the sign of `y`. -/
theorem sign_eq_of_abs_sub_lt {x y : ℝ} (h : |x - y| < |y|) : sign x = sign y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [abs_of_neg hy] at h
    rw [sign_of_neg hy, sign_of_neg (by linarith [le_abs_self (x - y)])]
  · exact absurd h (by simp)
  · rw [abs_of_pos hy] at h
    rw [sign_of_pos hy, sign_of_pos (by linarith [neg_abs_le (x - y)])]

end Real
