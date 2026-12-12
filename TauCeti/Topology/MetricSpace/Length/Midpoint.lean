/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Length

/-!
# Geodesic segments through a midpoint

A point `m` with `d(x, m) = d(m, y) = d(x, y) / 2` is a midpoint of `x` and `y`. Running a geodesic
segment from `x` to `m` and then one from `m` to `y`, each at double speed, gives a geodesic segment
from `x` to `y`. So in a geodesic space every midpoint of two points is the point at time `1 / 2` of
a geodesic segment joining them, even when, as in a circle, the two points have several midpoints.
This is how a condition on all geodesic segments, such as the comparison inequality of a CAT(0)
space, reaches every midpoint.

## Main statements

* `TauCeti.IsGeodesicSegment.trans`: two geodesic segments meeting at a midpoint concatenate to a
  geodesic segment.
* `TauCeti.IsGeodesicSpace.exists_isGeodesicSegment_apply_half_eq`: in a geodesic space every
  midpoint of `x` and `y` is the point at time `1 / 2` of a geodesic segment from `x` to `y`.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {α β : ℝ → X} {x y m : X}

/-- **Concatenation of geodesic segments at a midpoint.** If `m` is a midpoint of `x` and `y`,
running a geodesic segment `α` from `x` to `m` and then a geodesic segment `β` from `m` to `y`, each
at double speed as in `Path.trans`, gives a geodesic segment from `x` to `y`. -/
theorem IsGeodesicSegment.trans (hα : IsGeodesicSegment α x m) (hβ : IsGeodesicSegment β m y)
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) :
    IsGeodesicSegment (fun t => if t ≤ 1 / 2 then α (2 * t) else β (2 * t - 1)) x y := by
  refine isGeodesicSegment_of_dist_le (by simp [hα.source]) (by norm_num [hβ.target]) ?_
  intro s hs t ht hst
  by_cases hs2 : s ≤ 1 / 2 <;> by_cases ht2 : t ≤ 1 / 2
  · -- Both times lie in the first half, which is `α` at double speed.
    simp only [hs2, ht2, ↓reduceIte]
    rw [hα.dist_eq _ ⟨by linarith [hs.1], by linarith⟩ _ ⟨by linarith [ht.1], by linarith⟩, hx,
      abs_of_nonpos (by linarith)]
    linarith
  · -- The times lie on either side of `1 / 2`: pass through `m`.
    simp only [hs2, ht2, ↓reduceIte]
    have h1 := hα.dist_apply_target (t := 2 * s) ⟨by linarith [hs.1], by linarith⟩
    have h2 := hβ.dist_source_apply (t := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
    rw [hx] at h1
    rw [hy] at h2
    linarith [dist_triangle (α (2 * s)) m (β (2 * t - 1))]
  · exact absurd (hst.trans ht2) hs2
  · -- Both times lie in the second half, which is `β` at double speed.
    simp only [hs2, ht2, ↓reduceIte]
    rw [hβ.dist_eq _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩, hy,
      abs_of_nonpos (by linarith)]
    linarith

/-- In a geodesic space every midpoint `m` of `x` and `y`, a point with
`d(x, m) = d(m, y) = d(x, y) / 2`, is the point at time `1 / 2` of a geodesic segment from `x` to
`y`. -/
theorem IsGeodesicSpace.exists_isGeodesicSegment_apply_half_eq [IsGeodesicSpace X]
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ x y ∧ γ (1 / 2) = m := by
  obtain ⟨α, hα⟩ := IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨β, hβ⟩ := IsGeodesicSpace.exists_isGeodesicSegment m y
  exact ⟨_, hα.trans hβ hx hy, by norm_num [hα.target]⟩

end TauCeti
