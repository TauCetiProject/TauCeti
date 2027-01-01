/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Analysis.Normed.MulAction
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Real thickened indicators

A thickened indicator, read as a real function, is `δ⁻¹`-Lipschitz with values in `[0, 1]`, so it
serves as a Lipschitz cutoff equal to one on a set and vanishing off its `δ`-neighbourhood; in a
pseudometric space it moves by at most `dist x y / δ`. In a seminormed group, multiplying a
function by it keeps translation increments under control, up to `‖h‖ / δ` times the function.
Multiplying it by its radius gives a `1`-Lipschitz real function whose norm is bounded by that
radius. These functions let bounded Lipschitz test functions determine finite Borel measures by
approximation of closed-set indicators: as real functions, the thickened indicators of a closed set
converge pointwise to its indicator when their radii tend to zero
(`TauCeti.tendsto_coe_thickenedIndicator`).

In a proper space, the thickened indicator of a compact set `K` at radius `η` is an
`η⁻¹`-Lipschitz cutoff for `K`: equal to one on `K`, with values in `[0, 1]` and compact support
in the closed `η`-neighbourhood of `K` (`IsCompact.exists_lipschitzWith_cutoff`).
-/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {X : Type*} [PseudoEMetricSpace X] {δ : ℝ}

/-- A thickened indicator of radius `δ` is `δ⁻¹`-Lipschitz as a real function. -/
theorem lipschitzWith_coe_thickenedIndicator (hδ : 0 < δ) (F : Set X) :
    LipschitzWith δ.toNNReal⁻¹ fun x ↦ (thickenedIndicator hδ F x : ℝ) := by
  have h := NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hδ F)
  rw [one_mul] at h
  exact h

/-- A thickened indicator has norm at most one as a real function. -/
theorem norm_coe_thickenedIndicator_le (hδ : 0 < δ) (F : Set X) (x : X) :
    ‖(thickenedIndicator hδ F x : ℝ)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact_mod_cast thickenedIndicator_le_one hδ F x

/-- A thickened indicator has extended norm at most one as a real function. -/
theorem enorm_coe_thickenedIndicator_le (hδ : 0 < δ) (F : Set X) (x : X) :
    ‖(thickenedIndicator hδ F x : ℝ)‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  exact norm_coe_thickenedIndicator_le hδ F x

/-- A thickened indicator is one on its set, as a real function. -/
theorem coe_thickenedIndicator_eq_one (hδ : 0 < δ) (F : Set X) {x : X} (hx : x ∈ F) :
    (thickenedIndicator hδ F x : ℝ) = 1 := by
  rw [thickenedIndicator_one hδ F hx, NNReal.coe_one]

/-- A thickened indicator vanishes off the `δ`-thickening of its set, as a real function. -/
theorem coe_thickenedIndicator_eq_zero (hδ : 0 < δ) (F : Set X) {x : X}
    (hx : x ∉ Metric.thickening δ F) : (thickenedIndicator hδ F x : ℝ) = 0 := by
  rw [thickenedIndicator_zero hδ F hx, NNReal.coe_zero]

/-- The thickened indicator of radius `δ` of a real interval `[a, b]` vanishes outside
`[a - δ, b + δ]`, as a real function. -/
theorem coe_thickenedIndicator_Icc_eq_zero {a b x : ℝ} (hδ : 0 < δ)
    (hx : x ∉ Set.Icc (a - δ) (b + δ)) : (thickenedIndicator hδ (Set.Icc a b) x : ℝ) = 0 := by
  refine coe_thickenedIndicator_eq_zero hδ _ ?_
  rcases le_or_gt a b with hab | hab
  · rw [Real.thickening_Icc hδ hab]
    exact fun h ↦ hx (Set.Ioo_subset_Icc_self h)
  · simp [Set.Icc_eq_empty_of_lt hab]

/-- As real functions, the thickened indicators of a closed set converge pointwise to its indicator
when their radii tend to zero. -/
theorem tendsto_coe_thickenedIndicator {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0)) {F : Set X} (hF : IsClosed F) (x : X) :
    Tendsto (fun n ↦ (thickenedIndicator (hδ n) F x : ℝ)) atTop (𝓝 (F.indicator 1 x)) := by
  have h := tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ hδ0 F) x
  rw [hF.closure_eq] at h
  have hx : ((F.indicator (fun _ ↦ 1) x : NNReal) : ℝ) = F.indicator 1 x := by
    by_cases hx : x ∈ F <;> simp [hx]
  rw [← hx]
  exact (NNReal.continuous_coe.tendsto _).comp h

/-- A thickened indicator multiplied by its radius is `1`-Lipschitz as a real function. -/
theorem lipschitzWith_one_mul_thickenedIndicator (hδ : 0 < δ) (F : Set X) :
    LipschitzWith 1 fun x ↦ δ * (thickenedIndicator hδ F x : ℝ) := by
  have h := (lipschitzWith_smul (β := ℝ) δ).comp (lipschitzWith_coe_thickenedIndicator hδ F)
  have hnorm : ‖δ‖₊ = δ.toNNReal := by
    apply NNReal.coe_injective
    simp [Real.norm_of_nonneg hδ.le, hδ.le]
  refine h.weaken (le_of_eq ?_)
  simp only [hnorm, mul_inv_cancel₀ (Real.toNNReal_pos.mpr hδ).ne']

/-- The norm of a thickened indicator multiplied by its radius is bounded by that radius. -/
theorem norm_mul_thickenedIndicator_le (hδ : 0 < δ) (F : Set X) (x : X) :
    ‖δ * (thickenedIndicator hδ F x : ℝ)‖ ≤ δ := by
  rw [norm_mul, Real.norm_of_nonneg hδ.le]
  exact mul_le_of_le_one_right hδ.le (norm_coe_thickenedIndicator_le hδ F x)

/-- A thickened indicator of radius `δ` moves by at most `dist x y / δ` as a real function. -/
theorem dist_coe_thickenedIndicator_le {Y : Type*} [PseudoMetricSpace Y] (hδ : 0 < δ)
    (F : Set Y) (x y : Y) :
    dist (thickenedIndicator hδ F x : ℝ) (thickenedIndicator hδ F y) ≤ dist x y / δ := by
  have h := (lipschitzWith_coe_thickenedIndicator hδ F).dist_le_mul x y
  rwa [NNReal.coe_inv, Real.coe_toNNReal _ hδ.le, ← div_eq_inv_mul] at h

/-- **Translation increments of a cut-off function.** For the thickened indicator `χ` of radius
`δ` about `K`, read as a real function, and a translation `h` with `‖h‖ < δ`, the increment
`χ (x + h) f (x + h) - χ x f x` is at most the increment of `f`, counted only on the
`2 δ`-thickening of `K`, plus `‖h‖ / δ` times `|f x|`. -/
theorem enorm_coe_thickenedIndicator_mul_comp_add_sub_le {E : Type*} [SeminormedAddCommGroup E]
    (hδ : 0 < δ) (K : Set E) (f : E → ℝ) {h : E} (hh : ‖h‖ < δ) (x : E) :
    ‖(thickenedIndicator hδ K (x + h) : ℝ) * f (x + h) -
        (thickenedIndicator hδ K x : ℝ) * f x‖ₑ ≤
      (Metric.thickening (2 * δ) K).indicator (fun x ↦ ‖f (x + h) - f x‖ₑ) x +
        ENNReal.ofReal (‖h‖ / δ) * ‖f x‖ₑ := by
  set χ : E → ℝ := fun x ↦ (thickenedIndicator hδ K x : ℝ)
  have hsplit : χ (x + h) * f (x + h) - χ x * f x =
      χ (x + h) * (f (x + h) - f x) + (χ (x + h) - χ x) * f x := by ring
  rw [hsplit]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hx : x ∈ Metric.thickening (2 * δ) K
    · rw [Set.indicator_of_mem hx, eNorm_mul]
      calc ‖χ (x + h)‖ₑ * ‖f (x + h) - f x‖ₑ ≤ 1 * ‖f (x + h) - f x‖ₑ := by
            gcongr
            exact enorm_coe_thickenedIndicator_le hδ K _
        _ = ‖f (x + h) - f x‖ₑ := one_mul _
    · -- `χ (x + h) ≠ 0` would put `x + h` in `thickening δ K`, hence `x` in `thickening (2 δ) K`.
      have hxh : x + h ∉ Metric.thickening δ K := fun hxh ↦ hx <| two_mul δ ▸
        Metric.thickening_thickening_subset δ δ K (Metric.ball_subset_thickening hxh δ (by
          rwa [Metric.mem_ball, dist_eq_norm, sub_add_cancel_left, norm_neg]))
      have hχ : χ (x + h) = 0 := coe_thickenedIndicator_eq_zero hδ K hxh
      simp [hχ]
  · rw [eNorm_mul, ← ofReal_norm]
    gcongr
    have := dist_coe_thickenedIndicator_le hδ K (x + h) x
    rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this

end TauCeti

open Metric Set in
/-- **A Lipschitz cutoff for a compact set**: an `η⁻¹`-Lipschitz function equal to one on `K`,
with values in `[0, 1]`, compactly supported in the closed `η`-neighbourhood of `K`. -/
theorem IsCompact.exists_lipschitzWith_cutoff {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {K : Set X} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ χ : X → ℝ, LipschitzWith η.toNNReal⁻¹ χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, χ x = 1) ∧ tsupport χ ⊆ cthickening η K := by
  -- The cutoff is the thickened indicator of `K` at radius `η`.
  set χ : X → ℝ := fun x ↦ (thickenedIndicator hη K x : ℝ)
  have hK₀ : tsupport χ ⊆ cthickening η K := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
    by_contra hxK
    exact hx (TauCeti.coe_thickenedIndicator_eq_zero hη K fun h ↦ hxK
      (thickening_subset_cthickening η K h))
  refine ⟨χ, TauCeti.lipschitzWith_coe_thickenedIndicator hη K,
    (hK.cthickening (r := η)).of_isClosed_subset (isClosed_tsupport χ) hK₀,
    fun x ↦ ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one hη K x⟩,
    fun x hx ↦ TauCeti.coe_thickenedIndicator_eq_one hη K hx, hK₀⟩
