/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Algebra.Order.Group.MinMax

/-!
# The Huber score

The Huber score `ψₖ(x) = max (-k) (min k x)` is the identity clipped to `[-k, k]`, the score of
Huber's location M-estimator (van der Vaart, *Asymptotic Statistics*, Examples 5.4 and 5.28).

## Main definitions

* `TauCeti.huberScore k x`: the Huber score `max (-k) (min k x)`.

## Main results

* `TauCeti.abs_huberScore_le`: for `k ≥ 0`, `|ψₖ(x)| ≤ k`.
* `TauCeti.lipschitzWith_huberScore`: `ψₖ` is 1-Lipschitz.
* `TauCeti.hasDerivAt_huberScore_of_abs_lt`, `TauCeti.hasDerivAt_huberScore_of_lt_abs`,
  `TauCeti.deriv_huberScore`, and `TauCeti.deriv_huberScore_ae`: `ψₖ` has derivative `1` on
  `(-k, k)` and `0` outside `[-k, k]`, so its derivative agrees with `(Ioo (-k) k).indicator 1`
  away from `±k` and almost everywhere under any measure giving zero mass to singletons.
* `TauCeti.sub_huberScore_mul_huberScore_sub_nonneg`: for `|y| ≤ k`,
  `(y - ψₖ(x)) (ψₖ(x) - x) ≥ 0`, the variational inequality of `ψₖ(x)` as the nearest point of
  `[-k, k]` to `x`.

The definition and its basic bounds are adapted from the project `lean-CKSD`
(`https://github.com/bjbraams/lean-CKSD`), files `CKSD/Asymptotics/Basic.lean` and
`CKSD/Asymptotics/Robustness.lean`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The **Huber score** `ψₖ(x) = max (-k) (min k x)`: the identity clipped to `[-k, k]` when
`k ≥ 0`. For `k < 0` it is the constant `-k`. -/
noncomputable def huberScore (k x : ℝ) : ℝ := max (-k) (min k x)

/-- The defining formula of the Huber score. -/
theorem huberScore_def (k x : ℝ) : huberScore k x = max (-k) (min k x) := (rfl)

/-- The Huber score is the identity on `[-k, k]`. -/
theorem huberScore_of_abs_le {k x : ℝ} (h : |x| ≤ k) : huberScore k x = x := by
  rw [huberScore_def]
  exact max_neg_min_eq_self_of_abs_le h

/-- The Huber score is `-k` at and below `-k`. -/
theorem huberScore_of_le_neg {k x : ℝ} (h : x ≤ -k) : huberScore k x = -k :=
  max_eq_left (min_le_of_right_le h)

/-- For `k ≥ 0`, the Huber score is `k` at and above `k`. -/
theorem huberScore_of_ge {k x : ℝ} (hk : 0 ≤ k) (h : k ≤ x) : huberScore k x = k := by
  rw [huberScore_def, min_eq_left h, max_eq_right (by linarith)]

/-- The Huber score is bounded by the clipping constant. -/
theorem abs_huberScore_le {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : |huberScore k x| ≤ k :=
  (abs_max_min_le k x).trans_eq (abs_of_nonneg hk)

/-- The Huber score is continuous. -/
@[fun_prop]
theorem continuous_huberScore (k : ℝ) : Continuous (huberScore k) := by
  unfold huberScore
  fun_prop

/-- The Huber score is measurable. -/
@[fun_prop]
theorem measurable_huberScore (k : ℝ) : Measurable (huberScore k) :=
  (continuous_huberScore k).measurable

/-- The Huber score is 1-Lipschitz. -/
theorem lipschitzWith_huberScore (k : ℝ) : LipschitzWith 1 (huberScore k) := by
  have h : huberScore k = fun x ↦ max (-k) (min k (id x)) := funext (huberScore_def k)
  rw [h]
  simpa using (LipschitzWith.const (-k)).max ((LipschitzWith.const k).min .id)

/-- On `(-k, k)`, the Huber score has derivative `1`. -/
theorem hasDerivAt_huberScore_of_abs_lt {k x : ℝ} (hx : |x| < k) :
    HasDerivAt (huberScore k) 1 x :=
  (hasDerivAt_id x).congr_of_eventuallyEq <|
    Filter.eventually_of_mem (Ioo_mem_nhds (abs_lt.1 hx).1 (abs_lt.1 hx).2) fun _ hy ↦
      huberScore_of_abs_le (abs_le.2 ⟨hy.1.le, hy.2.le⟩)

/-- Outside `[-k, k]`, the Huber score has derivative `0`. -/
theorem hasDerivAt_huberScore_of_lt_abs {k x : ℝ} (hx : k < |x|) :
    HasDerivAt (huberScore k) 0 x := by
  rcases lt_or_ge k 0 with hk | hk
  · have hconst : huberScore k = fun _ ↦ -k := funext fun y ↦ by
      rw [huberScore_def, max_eq_left ((min_le_left k y).trans (by linarith))]
    rw [hconst]
    exact hasDerivAt_const x (-k)
  · rcases lt_abs.1 hx with hgt | hlt
    · exact (hasDerivAt_const x k).congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hy ↦ huberScore_of_ge hk hy.le
    · exact (hasDerivAt_const x (-k)).congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Iio_mem_nhds (by linarith : x < -k)) fun _ hy ↦
          huberScore_of_le_neg hy.le

/-- Away from `±k`, the derivative of the Huber score equals the indicator of `(-k, k)`. -/
theorem deriv_huberScore {k x : ℝ} (hx : |x| ≠ k) :
    deriv (huberScore k) x = (Ioo (-k) k).indicator 1 x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [indicator_of_mem (abs_lt.1 hlt), Pi.one_apply]
    exact (hasDerivAt_huberScore_of_abs_lt hlt).deriv
  · rw [indicator_of_notMem fun h ↦ hgt.not_gt (abs_lt.2 h)]
    exact (hasDerivAt_huberScore_of_lt_abs hgt).deriv

/-- For any measure `μ` on `ℝ` giving zero mass to singletons, the derivative of the Huber score
agrees `μ`-almost everywhere with the indicator of `(-k, k)`. -/
theorem deriv_huberScore_ae (k : ℝ) (μ : Measure ℝ) [NullSingletonClass μ] :
    deriv (huberScore k) =ᵐ[μ] (Ioo (-k) k).indicator 1 := by
  filter_upwards [μ.ae_ne (-k), μ.ae_ne k] with x h1 h2
  exact deriv_huberScore fun h ↦ by
    rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl <;> contradiction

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
