/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.SpecialFunctions.Hat

/-!
# Linear interpolation on the unit interval

For `n : ℕ` and `f : ℕ → ℝ`, `TauCeti.interpolate n f` is the continuous path on `[0, 1]` that
is affine on each interval `[k / n, (k + 1) / n]` and takes the value `f k` at `k / n`, for
`k ≤ n`. It is the sum of the values `f k` weighted by the hat functions `max 0 (1 - |n s - k|)`.

## Main results

* `TauCeti.interpolate_apply_of_mul_eq`: the interpolation takes the value `f k` at the grid
  point `k / n`.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti

/-- The linear interpolation on `[0, 1]` of `f 0, …, f n`, run at speed `n`. -/
def interpolate (n : ℕ) (f : ℕ → ℝ) : C(I, ℝ) where
  toFun s := ∑ k ∈ Finset.range (n + 1), f k * max 0 (1 - |(n : ℝ) * s - k|)
  continuous_toFun := continuous_finsetSum _ fun _ _ ↦ by fun_prop

/-- The values of the interpolation. -/
theorem interpolate_apply (n : ℕ) (f : ℕ → ℝ) (s : I) :
    interpolate n f s = ∑ k ∈ Finset.range (n + 1), f k * max 0 (1 - |(n : ℝ) * s - k|) := (rfl)

/-- The interpolation takes the value `f k` at the grid point `s = k / n`, stated as
`n * s = k` (for `n = 0`, at every `s`, with `k = 0`). -/
theorem interpolate_apply_of_mul_eq {n k : ℕ} (f : ℕ → ℝ) {s : I} (hs : (n : ℝ) * s = k) :
    interpolate n f s = f k := by
  have hk : k ≤ n := by
    have : (k : ℝ) ≤ n := hs ▸ mul_le_of_le_one_right n.cast_nonneg (le_one s)
    exact_mod_cast this
  -- The weights are the hat functions `hatFunction (k - j)`.
  simp only [interpolate_apply, hs, ← hatFunction_def]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have h := hatFunction_intCast_eq_zero (z := (k : ℤ) - j)
      (sub_ne_zero.2 (by exact_mod_cast Ne.symm hjk))
    push_cast at h
    simp [h]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) h

end TauCeti
