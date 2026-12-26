/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicPacking.PuncturedAngles
public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicComparison.DistanceAscent

/-!
# Positive punctured radii for distance ascent

Finite comparison-angle packing supplies nearly opposite directions near
every center. Hyperbolic chord comparison turns these directions into
arbitrarily short distance-ascent increments.

Reference: Petrunin (2009), Section 3.4, author manuscript p. 6.
-/

public noncomputable section

namespace TauCeti

/-- A finite angular net gives uniformly strict local distance ascent on a punctured
neighborhood. -/
theorem exists_pos_punctured_distance_ascent
    {X : Type*} [MetricSpace X] [IsGeodesicSpace X]
    (hX : HasHyperbolicFourPointComparison X)
    (hpacking : ∀ α : ℝ, 0 < α → ∃ N : ℕ, HyperbolicAnglePackingBound X α N)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (p : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : X, 0 < dist p y → dist p y < r →
      ∀ s : ℝ, 0 < s → ∃ z : X,
        dist y z < s ∧ c * dist y z < dist p z - dist p y := by
  let α := Real.arccos ((c + 1) / 2) / 2
  have hα : 0 < α := half_pos (Real.arccos_pos.mpr (by linarith))
  have hαpi : α < Real.pi / 2 := by
    exact div_lt_div_of_pos_right (Real.arccos_lt_pi.mpr (by linarith)) (by norm_num)
  have hcos : Real.cos (2 * α) = (c + 1) / 2 := by
    dsimp [α]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.cos_arccos (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := hpacking α hα
  obtain ⟨r, hr, hnear⟩ := hN.exists_pos_near_opposite hα hαpi p
  refine ⟨r, hr, ?_⟩
  intro y hpy hyr
  obtain ⟨q, hqy, hangle⟩ := hnear y hpy hyr
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment y q
  apply hX.exists_local_distance_ascent_of_hyperbolicComparisonAngle (dist_pos.mp hpy) hqy
    hγ hc0
  have hcoslt := Real.cos_lt_cos_of_nonneg_of_le_pi
    (by linarith : 0 ≤ Real.pi - 2 * α)
    (hyperbolicComparisonAngle_le_pi (dist y p) (dist y q) (dist p q)) hangle
  rw [Real.cos_pi_sub, hcos] at hcoslt
  linarith

end TauCeti
