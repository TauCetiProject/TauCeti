/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Tactic.Linarith

/-!
# Quasi-geodesic constants of a geodesic segment

A segment on the unit interval runs at speed equal to the distance between its endpoints.
The endpoints detect both extremal errors in the quasi-isometric embedding inequalities.
For example, a segment of length two admits constants `(2, 0)` but not `(1, 0)`.
-/

public section

namespace TauCeti.IsGeodesicSegment

open Metric Set

/-- A geodesic segment with its original parametrization is an `(L, C)`-quasi-geodesic
exactly when the constants are admissible and both distance bounds hold at the endpoints.
This includes segments of zero length, which require additive error at least `L⁻¹`. -/
theorem quasiIsometricEmbeddingWith_iff {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {x y : X} (h : IsGeodesicSegment γ x y) {L C : ℝ} :
    QuasiIsometricEmbeddingWith L C (fun t : Icc (0 : ℝ) 1 => γ t) ↔
      1 ≤ L ∧ 0 ≤ C ∧ L⁻¹ - C ≤ dist x y ∧ dist x y ≤ L + C := by
  constructor
  · intro H
    refine ⟨H.one_le, H.nonneg, ?_⟩
    let a : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let b : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    simpa [a, b, Subtype.dist_eq, Real.dist_eq, h.source, h.target] using
      And.intro (H.le_dist a b) (H.dist_le a b)
  · rintro ⟨hL, hC, hlo, hhi⟩
    have bounds (s t : Icc (0 : ℝ) 1) :
        dist (γ s) (γ t) ≤ L * dist s t + C ∧
        L⁻¹ * dist s t - C ≤ dist (γ s) (γ t) := by
      have hd : dist s t ≤ 1 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        constructor <;> linarith [s.property.1, s.property.2, t.property.1, t.property.2]
      have he : dist (γ s) (γ t) = dist s t * dist x y := by
        rw [h.dist_eq _ s.property _ t.property, Subtype.dist_eq, Real.dist_eq]
      rw [he]
      have hc := mul_le_mul_of_nonneg_left hd hC
      constructor
      · linarith [mul_le_mul_of_nonneg_left hhi (dist_nonneg (x := s) (y := t))]
      · linarith [mul_le_mul_of_nonneg_left hlo (dist_nonneg (x := s) (y := t))]
    exact ⟨⟨hL, hC, fun s t => (bounds s t).1⟩, fun s t => (bounds s t).2⟩

end TauCeti.IsGeodesicSegment
