/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Analysis.Normed.MulAction

/-!
# Rescaled thickened indicators

Multiplying a thickened indicator by its radius gives a `1`-Lipschitz real function whose norm
is bounded by that radius. These functions let bounded Lipschitz test functions determine finite
Borel measures by approximation of closed-set indicators.

In a proper space, the thickened indicator of a compact set `K` at radius `η` is an
`η⁻¹`-Lipschitz cutoff for `K`: equal to one on `K`, with values in `[0, 1]` and compact support
in the closed `η`-neighbourhood of `K` (`IsCompact.exists_lipschitzWith_cutoff`).
-/

public section

namespace TauCeti

variable {X : Type*} [PseudoEMetricSpace X] {δ : ℝ}

/-- A thickened indicator multiplied by its radius is `1`-Lipschitz as a real function. -/
theorem lipschitzWith_one_mul_thickenedIndicator (hδ : 0 < δ) (F : Set X) :
    LipschitzWith 1 fun x ↦ δ * (thickenedIndicator hδ F x : ℝ) := by
  have h := (lipschitzWith_smul (β := ℝ) δ).comp
    (NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hδ F))
  have hnorm : ‖δ‖₊ = δ.toNNReal := by
    apply NNReal.coe_injective
    simp [Real.norm_of_nonneg hδ.le, hδ.le]
  refine h.weaken (le_of_eq ?_)
  simp only [hnorm, one_mul, mul_inv_cancel₀ (Real.toNNReal_pos.mpr hδ).ne']

/-- The norm of a thickened indicator multiplied by its radius is bounded by that radius. -/
theorem norm_mul_thickenedIndicator_le (hδ : 0 < δ) (F : Set X) (x : X) :
    ‖δ * (thickenedIndicator hδ F x : ℝ)‖ ≤ δ := by
  rw [norm_mul, Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact mul_le_of_le_one_right hδ.le (by exact_mod_cast thickenedIndicator_le_one hδ F x)

end TauCeti

open Metric Set in
/-- **A Lipschitz cutoff for a compact set**: an `η⁻¹`-Lipschitz function equal to one on `K`,
with values in `[0, 1]`, compactly supported in the closed `η`-neighbourhood of `K`. -/
theorem IsCompact.exists_lipschitzWith_cutoff {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {K : Set X} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ χ : X → ℝ, LipschitzWith η.toNNReal⁻¹ χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, χ x = 1) ∧ tsupport χ ⊆ cthickening η K := by
  -- The cutoff is the thickened indicator of `K` at radius `η`.
  set χ : X → ℝ := fun x ↦ (thickenedIndicator hη K x : ℝ) with hχ_def
  have hK₀ : tsupport χ ⊆ cthickening η K := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
    by_contra hxK
    refine hx ?_
    simp only [hχ_def, thickenedIndicator_zero hη K fun h ↦ hxK
      (thickening_subset_cthickening η K h), NNReal.coe_zero]
  refine ⟨χ, LipschitzWith.of_dist_le_mul fun x y ↦ ?_,
    (hK.cthickening (r := η)).of_isClosed_subset (isClosed_tsupport χ) hK₀,
    fun x ↦ ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one hη K x⟩,
    fun x hx ↦ ?_, hK₀⟩
  · have h := (lipschitzWith_thickenedIndicator hη K).dist_le_mul x y
    rwa [NNReal.dist_eq] at h
  · simp only [hχ_def, thickenedIndicator_one hη K hx, NNReal.coe_one]
