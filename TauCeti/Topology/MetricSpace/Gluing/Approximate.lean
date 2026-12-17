/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Gluing

/-!
# Gluing paired metric points at a prescribed positive distance

A pair of maps whose distance discrepancies are at most twice the prescribed distance gives
isometric copies of both spaces in their disjoint union. Every matched pair lies exactly the
prescribed distance apart.
-/

public section

namespace TauCeti

/-- Given a nonempty family of pairs `(L i, R i)` and `0 < r`, suppose the distances between
any two left points and the corresponding right points differ by at most `2 * r`. Then there is a
metric on `A ⊕ B` for which both inclusions are isometries and each matched pair is exactly `r`
apart. -/
theorem exists_metricSpace_sum_dist_eq_of_abs_dist_sub_dist_le {A B I : Type*}
    [MetricSpace A] [MetricSpace B] [Nonempty I] (L : I → A) (R : I → B) {r : ℝ} (hr : 0 < r)
    (h : ∀ i j, |dist (L i) (L j) - dist (R i) (R j)| ≤ 2 * r) :
    ∃ m : MetricSpace (A ⊕ B), letI := m
      Isometry (Sum.inl : A → A ⊕ B) ∧ Isometry (Sum.inr : B → A ⊕ B) ∧
        ∀ i, dist (Sum.inl (L i) : A ⊕ B) (Sum.inr (R i)) = r := by
  let m : MetricSpace (A ⊕ B) := Metric.glueMetricApprox L R r hr h
  -- In this metric, glueDist restricts definitionally to dist on each summand.
  exact ⟨m, Isometry.of_dist_eq fun _ _ ↦ rfl, Isometry.of_dist_eq fun _ _ ↦ rfl,
    Metric.glueDist_glued_points L R r⟩

end TauCeti
