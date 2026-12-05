/-
Copyright (c) 2026 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Topology.MetricSpace.RayCutTime

/-!
# The inward radial cut radius of a normed sphere

An inward unit radial ray from a positive-radius sphere minimizes distance to that sphere
through its center, and ceases to minimize immediately afterwards. Its cut time
`TauCeti.rayCutTime`, with any time domain containing the times up to the center and any cap
beyond the center, is exactly the sphere radius. In particular, the time domain can be the
times spent in the closed ball. This is a check of the cut time on a model example.
-/

public section
open Set Metric
noncomputable section
namespace TauCeti
variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
/-- The cut time of an inward unit radial sphere ray is its sphere radius, provided the cap
reaches the center and the time domain contains all times up to the center. -/
theorem rayCutTime_sphere_inward {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R)
    {c v : F} (hv : ‖v‖ = 1) {T : Set ℝ} (hT : Icc 0 ρ ⊆ T) :
    rayCutTime (fun t ↦ c + (ρ - t) • v) (sphere c ρ) T R = ρ := by
  have hposmem : c + ρ • v ∈ sphere c ρ := by
    simp [norm_smul, hv, abs_of_pos hρ]
  have hnegmem : c + (-ρ) • v ∈ sphere c ρ := by
    simp [norm_smul, hv, abs_of_pos hρ]
  have hne : (sphere c ρ).Nonempty := ⟨c + ρ • v, hposmem⟩
  have hshort (t : ℝ) (ht : ρ < t) :
      infDist (c + (ρ - t) • v) (sphere c ρ) < t := by
    calc
      _ ≤ dist (c + (ρ - t) • v) (c + (-ρ) • v) := infDist_le_dist_of_mem hnegmem
      _ = |2 * ρ - t| := by
        rw [dist_add_left, dist_eq_norm, ← sub_smul]
        simp [norm_smul, hv]
        congr 1
        ring
      _ < t := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmem : ρ ∈ rayMinimizingTimes (fun t ↦ c + (ρ - t) • v) (sphere c ρ) T R := by
    refine (mem_rayMinimizingTimes_iff_infDist hne).mpr ⟨⟨hρ.le, hR⟩, hT, ?_⟩
    simpa using infDist_center_sphere hne
  have hbound : ∀ t ∈ rayMinimizingTimes (fun t ↦ c + (ρ - t) • v) (sphere c ρ) T R,
      t ≤ ρ := by
    intro t ht
    by_contra! hlt
    have hh := hshort t hlt
    rw [((mem_rayMinimizingTimes_iff_infDist hne).mp ht).2.2] at hh
    exact lt_irrefl _ hh
  refine le_antisymm ?_ (le_rayCutTime hmem)
  rw [rayCutTime_def]
  exact csSup_le ⟨ρ, hmem⟩ hbound
end TauCeti
