/-
Copyright (c) 2026 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Topology.MetricSpace.RayCutTime

/-!
# The inward radial cut radius of a normed sphere

An inward unit radial ray from a positive-radius sphere minimizes distance to that sphere
through its center, and ceases to minimize immediately afterwards. Its cut time
`TauCeti.rayCutTime`, with time domain the times spent in the closed ball and any cap beyond the
center, is exactly the sphere radius. This is a check of the cut time on a model example.
-/

public section
open Set Metric
noncomputable section
namespace TauCeti
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- The cut time of an inward unit radial sphere ray, with time domain the times spent in the
closed ball, is its sphere radius, provided the cap reaches the center. -/
theorem rayCutTime_sphere_inward {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R)
    {v : F} (hv : ‖v‖ = 1) :
    rayCutTime (fun t ↦ (ρ - t) • v) (sphere (0 : F) ρ)
      ((fun t ↦ (ρ - t) • v) ⁻¹' closedBall 0 ρ) R = ρ := by
  have hposmem : ρ • v ∈ sphere (0 : F) ρ := by
    simp only [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, hv, mul_one,
      abs_of_pos hρ]
  have hnegmem : (-ρ) • v ∈ sphere (0 : F) ρ := by
    simp only [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, hv, mul_one,
      abs_neg, abs_of_pos hρ]
  have hzero : infDist (0 : F) (sphere (0 : F) ρ) = ρ := by
    apply le_antisymm
    · calc
        _ ≤ dist (0 : F) (ρ • v) := infDist_le_dist_of_mem hposmem
        _ = ρ := by simpa only [mem_sphere, dist_comm] using hposmem
    · apply (le_infDist ⟨ρ • v, hposmem⟩).mpr
      intro y hy
      exact le_of_eq (by simpa only [mem_sphere, dist_comm] using hy.symm)
  have hshort (t : ℝ) (ht : ρ < t) :
      infDist ((ρ - t) • v) (sphere (0 : F) ρ) < t := by
    calc
      _ ≤ dist ((ρ - t) • v) ((-ρ) • v) := infDist_le_dist_of_mem hnegmem
      _ = |2 * ρ - t| := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one]
        congr 1
        ring
      _ < t := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hne : (sphere (0 : F) ρ).Nonempty := ⟨ρ • v, hposmem⟩
  have hmem : ρ ∈ rayMinimizingTimes (fun t ↦ (ρ - t) • v) (sphere (0 : F) ρ)
      ((fun t ↦ (ρ - t) • v) ⁻¹' closedBall 0 ρ) R := by
    refine (mem_rayMinimizingTimes_iff_infDist hne).mpr ⟨⟨hρ.le, hR⟩, ?_, ?_⟩
    · intro u hu
      simp only [mem_preimage, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, hv,
        mul_one, abs_of_nonneg (sub_nonneg.mpr hu.2)]
      linarith [hu.1]
    · simpa only [sub_self, zero_smul] using hzero
  have hbound : ∀ t ∈ rayMinimizingTimes (fun t ↦ (ρ - t) • v) (sphere (0 : F) ρ)
      ((fun t ↦ (ρ - t) • v) ⁻¹' closedBall 0 ρ) R, t ≤ ρ := by
    intro t ht
    by_contra! hlt
    have hh := hshort t hlt
    rw [((mem_rayMinimizingTimes_iff_infDist hne).mp ht).2.2] at hh
    exact lt_irrefl _ hh
  rw [rayCutTime_def]
  exact le_antisymm (csSup_le ⟨ρ, hmem⟩ hbound) (le_csSup ⟨ρ, hbound⟩ hmem)
end TauCeti
