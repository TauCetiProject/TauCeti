/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Algebra.Order.Group.Lattice

/-!
# The Huber score

The Huber score `ψₖ(x) = max (-k) (min k x)` is the identity clipped to `[-k, k]`, the score of
Huber's location M-estimator (van der Vaart, *Asymptotic Statistics*, Examples 5.4 and 5.28).

## Main definitions

* `TauCeti.huberScore k x`: the Huber score `max (-k) (min k x)`.

## Main results

* `TauCeti.abs_huberScore_le`: for `k ≥ 0`, `|ψₖ(x)| ≤ k`.
* `TauCeti.sub_huberScore_mul_huberScore_sub_nonneg`: for `|y| ≤ k`,
  `(y - ψₖ(x)) (ψₖ(x) - x) ≥ 0`, the variational inequality of `ψₖ(x)` as the nearest point of
  `[-k, k]` to `x`.

The definition and its basic bounds are adapted from the project `lean-CKSD`
(`https://github.com/bjbraams/lean-CKSD`), files `CKSD/Asymptotics/Basic.lean` and
`CKSD/Asymptotics/Robustness.lean`.
-/

public section

namespace TauCeti

/-- The **Huber score** `ψₖ(x) = max (-k) (min k x)`: the identity clipped to `[-k, k]` when
`k ≥ 0`. For `k < 0` it is the constant `-k`. -/
noncomputable def huberScore (k x : ℝ) : ℝ := max (-k) (min k x)

/-- The defining formula of the Huber score. -/
theorem huberScore_def (k x : ℝ) : huberScore k x = max (-k) (min k x) := (rfl)

/-- The Huber score is the identity on `[-k, k]`. -/
theorem huberScore_of_abs_le {k x : ℝ} (h : |x| ≤ k) : huberScore k x = x := by
  rw [huberScore_def]
  exact sup_neg_inf_eq_self_of_abs_le h

/-- The Huber score is `-k` at and below `-k`. -/
theorem huberScore_of_le_neg {k x : ℝ} (h : x ≤ -k) : huberScore k x = -k :=
  max_eq_left (min_le_of_right_le h)

/-- For `k ≥ 0`, the Huber score is `k` at and above `k`. -/
theorem huberScore_of_ge {k x : ℝ} (hk : 0 ≤ k) (h : k ≤ x) : huberScore k x = k := by
  rw [huberScore_def, min_eq_left h, max_eq_right (by linarith)]

/-- The Huber score is bounded by the clipping constant. -/
theorem abs_huberScore_le {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : |huberScore k x| ≤ k :=
  (abs_sup_inf_le k x).trans_eq (abs_of_nonneg hk)

/-- The Huber score is continuous. -/
@[fun_prop]
theorem continuous_huberScore (k : ℝ) : Continuous (huberScore k) := by
  unfold huberScore
  fun_prop

/-- The Huber score is measurable. -/
@[fun_prop]
theorem measurable_huberScore (k : ℝ) : Measurable (huberScore k) :=
  (continuous_huberScore k).measurable

/-- The variational inequality of the clipping: for every `y` with `|y| ≤ k`,
`(y - ψₖ(x)) (ψₖ(x) - x) ≥ 0`, that is, `ψₖ(x)` is the nearest point of `[-k, k]` to `x`. -/
theorem sub_huberScore_mul_huberScore_sub_nonneg {k y : ℝ} (hy : |y| ≤ k) (x : ℝ) :
    0 ≤ (y - huberScore k x) * (huberScore k x - x) := by
  have hk : 0 ≤ k := (abs_nonneg y).trans hy
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
  rcases le_total x (-k) with h | h
  · rw [huberScore_of_le_neg h]
    exact mul_nonneg (by linarith) (by linarith)
  rcases le_total x k with h' | h'
  · rw [huberScore_of_abs_le (abs_le.2 ⟨h, h'⟩)]
    simp
  · rw [huberScore_of_ge hk h']
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

end TauCeti
