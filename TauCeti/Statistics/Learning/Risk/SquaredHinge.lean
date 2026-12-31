/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.Hinge

/-!
# Calibration of the squared hinge loss

At label probability `η`, the score `2η - 1` minimizes the conditional squared hinge risk.
The gap from the score zero is exactly `(2η - 1)²`, giving the calibration identity for
exponent two and constant one half.
-/

public section

namespace TauCeti

open Set

variable {η : ℝ}

/-- At the score `2η - 1` both hinges are on their linear pieces. -/
theorem condSurrogateRisk_hingeLoss_sq_optimal (hη : η ∈ Icc (0 : ℝ) 1) :
    condSurrogateRisk (fun t ↦ hingeLoss t ^ 2) η (2 * η - 1) = 4 * η * (1 - η) := by
  obtain ⟨h0, h1⟩ := hη
  simp only [condSurrogateRisk_def, hingeLoss_def, max_eq_right (by linarith :
    0 ≤ 1 + -(2 * η - 1)), max_eq_right (by linarith : 0 ≤ 1 + (2 * η - 1))]
  ring

/-- The exact minimum conditional squared hinge risk, including deterministic labels. -/
theorem iInf_condSurrogateRisk_hingeLoss_sq (hη : η ∈ Icc (0 : ℝ) 1) :
    (⨅ u, condSurrogateRisk (fun t ↦ hingeLoss t ^ 2) η u) = 4 * η * (1 - η) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨2 * η - 1, condSurrogateRisk_hingeLoss_sq_optimal hη⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hsum : 2 ≤ hingeLoss (-u) + hingeLoss u := by
    rw [hingeLoss_def, hingeLoss_def]
    linarith [le_max_right (0 : ℝ) (1 + -u), le_max_right (0 : ℝ) (1 + u)]
  calc
    4 * η * (1 - η) = η * (1 - η) * 2 ^ 2 := by ring
    _ ≤ η * (1 - η) * (hingeLoss (-u) + hingeLoss u) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hsum 2)
        (mul_nonneg hη.1 (sub_nonneg.mpr hη.2))
    _ ≤ condSurrogateRisk (fun t ↦ hingeLoss t ^ 2) η u := by
      rw [condSurrogateRisk_def]
      linarith only [sq_nonneg (η * hingeLoss (-u) - (1 - η) * hingeLoss u)]

/-- The squared hinge calibration inequality with exponent two and constant one half
holds with equality at every label probability. -/
theorem sq_abs_sub_half_eq_condSurrogateRisk_hingeLoss_sq_gap (hη : η ∈ Icc (0 : ℝ) 1) :
    |η - 1 / 2| ^ 2 = (1 / 2 : ℝ) ^ 2 *
      (condSurrogateRisk (fun t ↦ hingeLoss t ^ 2) η 0 -
        ⨅ u, condSurrogateRisk (fun t ↦ hingeLoss t ^ 2) η u) := by
  rw [sq_abs, condSurrogateRisk_apply_zero, iInf_condSurrogateRisk_hingeLoss_sq hη]
  norm_num [hingeLoss_def]
  ring

end TauCeti
