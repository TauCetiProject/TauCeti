/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Annulus
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Topology.MetricSpace.Length.Dyadic

/-!
# Geodesic segments in the asymptotic cone

Every pair of points of a proper asymptotic cone is joined by a geodesic segment when the source
is a length space with uniform relative ray coverage. Approximate midpoints transfer from the
source, and a compact ball chosen for each endpoint pair contains an exact midpoint.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2 and Lemma 41.4.
* `asymptoticCone_exists_distance_split` and `exists_asymptoticCone_metric_segment`
  from `Geodesics.lean` in the Poincaré formalization.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

/-- For a length-space source with uniform relative ray coverage, any two cone points
`x` and `y` and any `ε > 0` admit a point `z` for which both `dist x z` and `dist z y`
are less than `dist x y / 2 + ε`. -/
theorem exists_approximate_asymptoticCone_midpoint
    [IsLengthSpace X] (hcoverage : HasAsymptoticRayCoverage p)
    (x y : AsymptoticCone p hc) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, dist x z < dist x y / 2 + ε ∧ dist z y < dist x y / 2 + ε := by
  obtain ⟨⟨r, γ⟩, rfl⟩ := surjective_asymptoticConeRayProjection hc x
  obtain ⟨⟨s, η⟩, rfl⟩ := surjective_asymptoticConeRayProjection hc y
  let x := asymptoticConeRayProjection hc (r, γ)
  let y := asymptoticConeRayProjection hc (s, η)
  let R := (r : ℝ) + dist x y + 1
  let δ := min (ε / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  obtain ⟨U, hU, hcov⟩ := exists_largeScale_annulusConeRelation hc hcoverage
    (a := 0) (b := R) (Or.inr ⟨γ⟩) hδ
  have hxy : dist x y < dist x y + δ := lt_add_of_pos_right _ hδ
  have hlimit : Tendsto (fun L : ℝ ↦ dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L)
      atTop (𝓝 (dist x y)) := by
    simpa only [x, y, asymptoticConeRayProjection_def] using
      tendsto_dist_asymptoticConeProjection hc γ η r s
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (hlimit.eventually_lt_const hxy)
  let L := max U T
  have hUL : U ≤ L := le_max_left _ _
  have hL := hU.trans_le hUL
  let a := rayExtension γ (r * L)
  let b := rayExtension η (s * L)
  have hab : dist a b / L < dist x y + δ := hT L (le_max_right U T)
  have hhalf : 0 ≤ dist a b / 2 := by positivity
  have hlt : dist b a < dist a b / 2 + (dist a b / 2 + δ * L) := by
    rw [dist_comm b a]
    linarith only [mul_pos hδ hL]
  obtain ⟨c, hac, hcb⟩ := IsLengthSpace.exists_mem_closedBall_dist_lt hhalf
    (add_pos_of_nonneg_of_pos hhalf (mul_pos hδ hL)) hlt
  have hac' : dist a c / L ≤ dist a b / L / 2 := by
    simpa only [div_right_comm, dist_comm a c] using
      div_le_div_of_nonneg_right (mem_closedBall.mp hac) hL.le
  have hcb' : dist c b / L ≤ dist a b / L / 2 + δ := by
    simpa only [add_div, div_right_comm, mul_div_cancel_right₀ _ hL.ne'] using
      div_le_div_of_nonneg_right hcb.le hL.le
  have hpc : dist p c / L ≤ R := by
    have h := div_le_div_of_nonneg_right (dist_triangle p a c) hL.le
    rw [add_div, dist_rayExtension_base_mul_div γ r hL] at h
    dsimp only [R]
    linarith [dist_nonneg (x := x) (y := y), min_le_right (ε / 4) (1 : ℝ)]
  let c' : RescaledClosedAnnulus p L hL 0 R :=
    ⟨c, mem_rescaledClosedAnnulus.mpr ⟨div_nonneg dist_nonneg hL.le, hpc⟩⟩
  obtain ⟨z, hz⟩ := hcov L hUL c'
  have hxc : dist x z.val ≤ dist a c / L + δ + δ :=
    dist_le_of_annulusConeRelation hc hL (annulusConeRelation_rayExtension hc hL hδ r γ) hz
  have hcy : dist z.val y ≤ dist c b / L + δ + δ :=
    dist_le_of_annulusConeRelation hc hL hz (annulusConeRelation_rayExtension hc hL hδ s η)
  have hδle : δ ≤ ε / 4 := min_le_left _ _
  have hleft : dist x z.val < dist x y / 2 + ε := by linarith only [hxc, hac', hab, hδle, hε]
  have hright : dist z.val y < dist x y / 2 + ε := by linarith only [hcy, hcb', hab, hδle, hε]
  exact ⟨z.val, hleft, hright⟩

/-- A proper asymptotic cone of a length space has geodesic segments if rays approximate
distant points with uniformly sublinear error. -/
theorem isGeodesicSpace_asymptoticCone [IsLengthSpace X]
    (hc : RayComparison p) [ProperSpace (AsymptoticCone p hc)]
    (hcoverage : HasAsymptoticRayCoverage p) :
    IsGeodesicSpace (AsymptoticCone p hc) := by
  apply IsGeodesicSpace.of_exists_midpoint
  intro x y
  have hK := isCompact_closedBall x (dist x y / 2 + 1)
  obtain ⟨z, _, hxz, hzy⟩ := hK.exists_midpoint_of_approximation (x := x) (y := y) (by
      intro ε hε
      obtain ⟨z, hxz, hzy⟩ :=
        exists_approximate_asymptoticCone_midpoint hcoverage x y (lt_min hε zero_lt_one)
      have hε' : min ε 1 ≤ ε := min_le_left _ _
      refine ⟨z, mem_closedBall.mpr ?_, by linarith, by linarith⟩
      rw [dist_comm]
      linarith [min_le_right ε (1 : ℝ)])
  exact ⟨z, hxz, hzy⟩

end TauCeti
