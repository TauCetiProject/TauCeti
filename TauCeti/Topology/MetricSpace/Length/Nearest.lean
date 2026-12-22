/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Length.Proper
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Metric minimizers to closed sets

A proper length space admits a distance-minimizing metric segment from a nearest point of
a nonempty closed set. If the target lies outside the set, the segment leaves it immediately
and never meets it again before reaching the target.

For any given geodesic segment from a nearest point of a set in a pseudometric space,
the distance to the set is affine along the segment. If the endpoints have positive distance,
the segment avoids the set at every positive parameter in `(0, 1]`.
-/

public noncomputable section

open Set Metric
open scoped Topology

namespace TauCeti

/-- Along a geodesic segment from a nearest point `p ∈ S` to `q`, the distance to `S`
is affine: `infDist (γ t) S = t * dist p q` for `t ∈ [0, 1]`. -/
theorem IsGeodesicSegment.infDist_apply_eq {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {p q : X} (hγ : IsGeodesicSegment γ p q) {S : Set X}
    (hp : p ∈ S) (hmin : dist p q = infDist q S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : infDist (γ t) S = t * dist p q := by
  apply le_antisymm
  · exact (infDist_le_dist_of_mem hp).trans_eq
      ((dist_comm _ _).trans (hγ.dist_source_apply ht))
  · have hi := infDist_le_infDist_add_dist (x := q) (y := γ t) (s := S)
    rw [← hmin, dist_comm q (γ t), hγ.dist_apply_target ht] at hi
    nlinarith

/-- A nonconstant segment from a nearest point of a set avoids the set at positive times. -/
theorem IsGeodesicSegment.apply_notMem {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {p q : X} (hγ : IsGeodesicSegment γ p q) {S : Set X}
    (hp : p ∈ S) (hmin : dist p q = infDist q S) (hd : 0 < dist p q)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : γ t ∉ S := by
  intro h
  have hi := hγ.infDist_apply_eq hp hmin ⟨ht.1.le, ht.2⟩
  rw [infDist_zero_of_mem h] at hi
  exact (mul_pos ht.1 hd).ne' hi.symm

variable {X : Type*} [MetricSpace X] [ProperSpace X] [IsLengthSpace X]

/-- A nonempty closed set in a proper length space has a genuine nearest-point metric segment that
avoids the set at every positive time when its target lies outside the set. -/
theorem exists_isGeodesicSegment_infDist_of_isClosed {S : Set X} (hS : IsClosed S)
    (hne : S.Nonempty) {q : X} (hq : q ∉ S) :
    ∃ p ∈ S, ∃ γ : ℝ → X, IsGeodesicSegment γ p q ∧
      dist p q = infDist q S ∧ ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ S := by
  let : IsGeodesicSpace X := isGeodesicSpace_of_properSpace
  obtain ⟨p, hp, hmin⟩ := hS.exists_infDist_eq_dist hne q
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p q
  have hmin' : dist p q = infDist q S := (dist_comm p q).trans hmin.symm
  refine ⟨p, hp, γ, hγ, hmin', ?_⟩
  intro t ht
  have hd : 0 < dist p q := dist_pos.mpr fun heq ↦ hq (heq ▸ hp)
  exact hγ.apply_notMem hp hmin' hd ht

end TauCeti
