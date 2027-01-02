/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Ramps on the dyadic intervals

`TauCeti.dyadicRamp m` is `0` up to time `1 - 2⁻ᵐ`, is `1` from time `1 - 2⁻⁽ᵐ⁺¹⁾` on, and is
affine in between. Running the `m`-th of a sequence of isotopies along the `m`-th ramp composes
infinitely many of them in the time interval `[0, 1]`.

## Main definitions

* `TauCeti.dyadicRamp`: the `m`-th dyadic ramp.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised from `ℝⁿ` with the supremum norm to finite dimensional real normed spaces.
-/

public section

namespace TauCeti

/-- The ramp which is `0` up to time `1 - 2⁻ᵐ` and `1` from time `1 - 2⁻⁽ᵐ⁺¹⁾` on. -/
noncomputable def dyadicRamp (m : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((t - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1)))

theorem dyadicRamp_def (m : ℕ) (t : ℝ) :
    dyadicRamp m t = max 0 (min 1 ((t - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1))) := (rfl)

theorem dyadicRamp_nonneg (m : ℕ) (t : ℝ) : 0 ≤ dyadicRamp m t := le_max_left _ _

theorem dyadicRamp_le_one (m : ℕ) (t : ℝ) : dyadicRamp m t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem dyadicRamp_eq_zero {m : ℕ} {t : ℝ} (h : t ≤ 1 - (2 : ℝ)⁻¹ ^ m) : dyadicRamp m t = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem dyadicRamp_eq_one {m : ℕ} {t : ℝ} (h : 1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤ t) :
    dyadicRamp m t = 1 := by
  have e : ((1 - (2 : ℝ)⁻¹ ^ (m + 1)) - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1) = 1 := by
    have h2 : (2 : ℝ)⁻¹ ^ (m + 1) * 2 ^ (m + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    have h3 : (2 : ℝ)⁻¹ ^ m = 2 * (2 : ℝ)⁻¹ ^ (m + 1) := by
      rw [pow_succ]
      ring
    rw [h3]
    linear_combination h2
  have h1 : 1 ≤ (t - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1) := by
    rw [← e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [dyadicRamp_def, min_eq_left h1, max_eq_right zero_le_one]

/-- At time `0` every ramp vanishes. -/
@[simp]
theorem dyadicRamp_zero (m : ℕ) : dyadicRamp m 0 = 0 :=
  dyadicRamp_eq_zero (by
    have : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith)

theorem continuous_dyadicRamp (m : ℕ) : Continuous (dyadicRamp m) := by
  simp only [funext (dyadicRamp_def m)]
  exact continuous_const.max (continuous_const.min
    ((continuous_id.sub continuous_const).mul continuous_const))

/-- Later ramps are pointwise smaller. -/
theorem dyadicRamp_succ_le (m : ℕ) (t : ℝ) : dyadicRamp (m + 1) t ≤ dyadicRamp m t := by
  rcases le_total t (1 - (2 : ℝ)⁻¹ ^ (m + 1)) with h | h
  · rw [dyadicRamp_eq_zero h]
    exact dyadicRamp_nonneg _ _
  · rw [dyadicRamp_eq_one h]
    exact dyadicRamp_le_one _ _

/-- A sequence which changes only at steps where the ramp is nonzero is constant from step `M`
on, for times before the `M`-th ramp starts. -/
theorem eq_of_dyadicRamp_eq_zero {α : Type*} {u : ℕ → α} {t : ℝ} {M k : ℕ}
    (hu : ∀ j, dyadicRamp j t = 0 → u (j + 1) = u j) (h : t ≤ 1 - (2 : ℝ)⁻¹ ^ M) (hk : M ≤ k) :
    u k = u M := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine (hu k (dyadicRamp_eq_zero (h.trans ?_))).trans ih
    have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith

/-- Every time before `1` precedes the start of some ramp. -/
theorem exists_le_one_sub_inv_two_pow {t : ℝ} (ht : t < 1) :
    ∃ M : ℕ, t ≤ 1 - (2 : ℝ)⁻¹ ^ M := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ht) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  exact ⟨M, by linarith⟩

end TauCeti
