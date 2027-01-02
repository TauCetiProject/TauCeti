/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.UnitInterval
import Mathlib.Tactic.LinearCombination

/-!
# Ramps on the dyadic intervals

`unitInterval.dyadicRamp m` is `0` up to time `unitInterval.dyadicTime m`, that is `1 - 2⁻ᵐ`, is `1`
from time `dyadicTime (m + 1)` on, and is affine in between. It is `unitInterval.dyadicArcParam`
reflected in both the time and the value, so that the arcs accumulate at time `1`. The ramps
schedule successive isotopies, the `m`-th one running between `dyadicTime m` and
`dyadicTime (m + 1)`, all before time `1`. Extending the result to time `1` needs further control,
such as the local stabilisation in Kister's construction.

## Main definitions

* `unitInterval.dyadicTime`: the times `1 - 2⁻ᵐ`.
* `unitInterval.dyadicRamp`: the `m`-th dyadic ramp.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

public section

namespace unitInterval

/-- The time `1 - 2⁻ᵐ` at which the `m`-th dyadic ramp starts. -/
noncomputable def dyadicTime (m : ℕ) : ℝ := 1 - (2 : ℝ)⁻¹ ^ m

theorem dyadicTime_def (m : ℕ) : dyadicTime m = 1 - (2 : ℝ)⁻¹ ^ m := (rfl)

theorem dyadicTime_nonneg (m : ℕ) : 0 ≤ dyadicTime m := by
  rw [dyadicTime_def, sub_nonneg]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem dyadicTime_le_one (m : ℕ) : dyadicTime m ≤ 1 := by
  rw [dyadicTime_def, sub_le_self_iff]
  positivity

theorem monotone_dyadicTime : Monotone dyadicTime := fun m n h => by
  rw [dyadicTime_def, dyadicTime_def]
  exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) 1

theorem dyadicTime_lt_succ (m : ℕ) : dyadicTime m < dyadicTime (m + 1) := by
  rw [dyadicTime_def, dyadicTime_def, pow_succ]
  linarith [pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) m]

/-- Every time before `1` precedes the start of some ramp. -/
theorem exists_le_dyadicTime {t : ℝ} (ht : t < 1) : ∃ M : ℕ, t ≤ dyadicTime M := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ht) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  exact ⟨M, by rw [dyadicTime_def]; linarith⟩

/-- The ramp which is `0` up to time `dyadicTime m` and `1` from time `dyadicTime (m + 1)` on. -/
noncomputable def dyadicRamp (m : ℕ) (t : I) : I := σ (dyadicArcParam m (σ t))

theorem dyadicRamp_def (m : ℕ) (t : I) : dyadicRamp m t = σ (dyadicArcParam m (σ t)) := (rfl)

@[fun_prop]
theorem continuous_dyadicRamp (m : ℕ) : Continuous (dyadicRamp m) :=
  continuous_symm.comp ((continuous_dyadicArcParam m).comp continuous_symm)

theorem dyadicRamp_eq_zero_iff {m : ℕ} {t : I} : dyadicRamp m t = 0 ↔ (t : ℝ) ≤ dyadicTime m := by
  rw [dyadicRamp_def, symm_eq_zero, dyadicArcParam_eq_one_iff, coe_symm_eq, dyadicTime_def,
    inv_pow, le_sub_comm]

theorem dyadicRamp_eq_one_iff {m : ℕ} {t : I} :
    dyadicRamp m t = 1 ↔ dyadicTime (m + 1) ≤ t := by
  rw [dyadicRamp_def, symm_eq_one, dyadicArcParam_eq_zero_iff, coe_symm_eq, dyadicTime_def,
    inv_pow, sub_le_comm]

/-- Between its two times the ramp is affine. -/
theorem coe_dyadicRamp_of_mem {m : ℕ} {t : I} (h₁ : dyadicTime m ≤ t)
    (h₂ : (t : ℝ) ≤ dyadicTime (m + 1)) :
    (dyadicRamp m t : ℝ) = 2 ^ (m + 1) * (t - dyadicTime m) := by
  have e : (2 : ℝ) ^ (m + 1) * (2 : ℝ)⁻¹ ^ m = 2 := by
    rw [inv_pow, pow_succ']
    exact mul_inv_cancel_right₀ (pow_ne_zero m two_ne_zero) 2
  have e' : (2 : ℝ) ^ (m + 1) * (2 : ℝ)⁻¹ ^ (m + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  rw [dyadicTime_def] at h₁ h₂ ⊢
  have h₃ := mul_le_mul_of_nonneg_left (show (1 : ℝ) - t ≤ (2 : ℝ)⁻¹ ^ m by linarith)
    (pow_nonneg (zero_le_two (α := ℝ)) (m + 1))
  have h₄ := mul_le_mul_of_nonneg_left (show (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 - t by linarith)
    (pow_nonneg (zero_le_two (α := ℝ)) (m + 1))
  have hmem : (2 : ℝ) ^ (m + 1) * (σ t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [coe_symm_eq]
    constructor <;> linarith
  rw [dyadicRamp_def, coe_symm_eq, dyadicArcParam_def, Set.projIcc_of_mem zero_le_one hmem]
  change 1 - ((2 : ℝ) ^ (m + 1) * (σ t : ℝ) - 1) = _
  rw [coe_symm_eq]
  linear_combination -e

/-- At time `0` every ramp vanishes. -/
@[simp]
theorem dyadicRamp_zero (m : ℕ) : dyadicRamp m 0 = 0 :=
  dyadicRamp_eq_zero_iff.mpr (by rw [Set.Icc.coe_zero]; exact dyadicTime_nonneg m)

/-- At time `1` every ramp is complete. -/
@[simp]
theorem dyadicRamp_one (m : ℕ) : dyadicRamp m 1 = 1 :=
  dyadicRamp_eq_one_iff.mpr (by rw [Set.Icc.coe_one]; exact dyadicTime_le_one _)

/-- Later ramps are pointwise smaller. -/
theorem dyadicRamp_succ_le (m : ℕ) (t : I) : dyadicRamp (m + 1) t ≤ dyadicRamp m t := by
  rcases le_total (t : ℝ) (dyadicTime (m + 1)) with h | h
  · rw [dyadicRamp_eq_zero_iff.mpr h]
    exact nonneg'
  · rw [dyadicRamp_eq_one_iff.mpr h]
    exact le_one'

/-- A sequence which changes only at steps where the ramp is nonzero is constant from step `M`
on, for times before the `M`-th ramp starts. -/
theorem eq_of_dyadicRamp_eq_zero {α : Type*} {u : ℕ → α} {t : I} {M k : ℕ}
    (hu : ∀ j, dyadicRamp j t = 0 → u (j + 1) = u j) (h : (t : ℝ) ≤ dyadicTime M) (hk : M ≤ k) :
    u k = u M := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact (hu k (dyadicRamp_eq_zero_iff.mpr (h.trans (monotone_dyadicTime hk)))).trans ih

end unitInterval
