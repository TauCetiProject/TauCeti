/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.SpecialFunctions.Hat

/-!
# Linear interpolation on the unit interval

For `n : ℕ` and `f : ℕ → ℝ`, `TauCeti.interpolate n f` is the continuous path on `[0, 1]` that
is affine on each interval `[k / n, (k + 1) / n]` and takes the value `f k` at `k / n`, for
`k ≤ n`. It is the sum of the values `f k` weighted by the hat functions `max 0 (1 - |n s - k|)`.

## Main results

* `TauCeti.interpolate_apply_of_mem_Icc`: the affine formula on each grid interval.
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
    interpolate n f s = ∑ k ∈ Finset.range (n + 1), f k * hatFunction ((n : ℝ) * s - k) := by
  simp only [hatFunction_def]
  rfl

/-- The interpolation takes the value `f k` at the grid point `s = k / n`, stated as
`n * s = k` (for `n = 0`, at every `s`, with `k = 0`). -/
theorem interpolate_apply_of_mul_eq {n k : ℕ} (f : ℕ → ℝ) {s : I} (hs : (n : ℝ) * s = k) :
    interpolate n f s = f k := by
  have hk : k ≤ n := by
    have : (k : ℝ) ≤ n := hs ▸ mul_le_of_le_one_right n.cast_nonneg (le_one s)
    exact_mod_cast this
  -- The weights are the hat functions `hatFunction (k - j)`.
  simp only [interpolate_apply, hs]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have h := hatFunction_intCast_eq_zero (z := (k : ℤ) - j)
      (sub_ne_zero.2 (by exact_mod_cast Ne.symm hjk))
    push_cast at h
    simp [h]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) h

/-- On each grid interval the interpolation is affine between its endpoint values: if
`k ≤ n s ≤ k + 1`, its value at `s` is `f k + (n s - k) (f (k + 1) - f k)`. The case `k = n`, where
`n s = n`, is the value `f n` at the last grid point. -/
theorem interpolate_apply_of_mem_Icc {n k : ℕ} (f : ℕ → ℝ) {s : I}
    (hs : (n : ℝ) * s ∈ Set.Icc (k : ℝ) (k + 1)) :
    interpolate n f s = f k + ((n : ℝ) * s - k) * (f (k + 1) - f k) := by
  have hn : (n : ℝ) * s ≤ n := mul_le_of_le_one_right n.cast_nonneg (le_one s)
  have hkn : k ≤ n := by exact_mod_cast hs.1.trans hn
  obtain rfl | hk := hkn.eq_or_lt
  · -- here `s` is at the last grid point
    have h := hn.antisymm hs.1
    rw [interpolate_apply_of_mul_eq f h, h, sub_self, zero_mul, add_zero]
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact Finset.mem_range.mpr (by omega)
  rw [interpolate_apply, ← Finset.sum_subset hsub]
  · have h0 := sub_nonneg.mpr hs.1
    have h1 : (n : ℝ) * s - k ≤ 1 := sub_le_iff_le_add'.mpr hs.2
    have hk : hatFunction ((n : ℝ) * s - k) = 1 - ((n : ℝ) * s - k) :=
      hatFunction_of_mem_Icc h0 h1
    have hk1 : hatFunction ((n : ℝ) * s - (k + 1)) = (n : ℝ) * s - k := by
      simpa only [sub_sub] using hatFunction_sub_one h0 h1
    rw [Finset.sum_pair (by omega : k ≠ k + 1)]
    push_cast
    rw [hk, hk1]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h := hatFunction_sub_intCast_eq_zero (m := k) (k := j) (u := (n : ℝ) * s)
      (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)
      (by exact_mod_cast hj.1) (by exact_mod_cast hj.2)
    push_cast at h
    simp [h]

end TauCeti
