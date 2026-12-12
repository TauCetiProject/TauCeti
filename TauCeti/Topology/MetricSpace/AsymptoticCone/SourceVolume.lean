/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Measure
public import TauCeti.Topology.MetricSpace.AsymptoticCone.UniformDistance
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Hausdorff volume of the asymptotic cone

At a positive scale `L`, source points reached by minimizing rays project to the
asymptotic cone with Lipschitz constant `1 / L`. The points in the source ball of
radius `r * L` map onto the cone points of radius less than `r`. This bounds the
Euclidean Hausdorff measure of the cone ball by the normalized source-ball measure.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2, Case 2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X}

/-- Source points reached at nonnegative radii on based rays at scale `L`. -/
def asymptoticConeSourceRayRange (p : X) (L : ℝ) : Set X :=
  range (fun a : ℝ≥0 × basedMinimizingRays p ↦ rayExtension a.2 (a.1 * L))

/-- A source point lies in the ray range exactly when a radius and a based ray represent it. -/
@[simp]
theorem mem_asymptoticConeSourceRayRange_iff {L : ℝ} {x : X} :
    x ∈ asymptoticConeSourceRayRange p L ↔
      ∃ a : ℝ≥0 × basedMinimizingRays p, rayExtension a.2 (a.1 * L) = x :=
  Iff.rfl

/-- Evaluating a based ray at a rescaled nonnegative radius gives a source ray point. -/
theorem rayExtension_mem_asymptoticConeSourceRayRange (L : ℝ)
    (a : ℝ≥0 × basedMinimizingRays p) :
    rayExtension a.2 (a.1 * L) ∈ asymptoticConeSourceRayRange p L :=
  mem_asymptoticConeSourceRayRange_iff.mpr ⟨a, rfl⟩

/-- Send a source point on a ray to the corresponding cone point. At positive scale,
the finite-scale distance comparison makes this independent of the representative. -/
noncomputable def asymptoticConeSourceRayProjection (hcomparison : RayComparison p)
    (L : ℝ) (x : asymptoticConeSourceRayRange p L) : AsymptoticCone p hcomparison :=
  asymptoticConeRayProjection hcomparison
    (Set.rangeSplitting (fun a : ℝ≥0 × basedMinimizingRays p ↦ rayExtension a.2 (a.1 * L)) x)

/-- The source projection agrees with the native projection of every ray representative. -/
@[simp]
theorem asymptoticConeSourceRayProjection_apply (hcomparison : RayComparison p)
    {L : ℝ} (hL : 0 < L) (a : ℝ≥0 × basedMinimizingRays p) :
    asymptoticConeSourceRayProjection hcomparison L
        ⟨rayExtension a.2 (a.1 * L), rayExtension_mem_asymptoticConeSourceRayRange L a⟩ =
      asymptoticConeRayProjection hcomparison a := by
  let f (b : ℝ≥0 × basedMinimizingRays p) := rayExtension b.2 (b.1 * L)
  let x : Set.range f := ⟨f a, rayExtension_mem_asymptoticConeSourceRayRange L a⟩
  let b := Set.rangeSplitting f x
  have hb : rayExtension b.2 (b.1 * L) = rayExtension a.2 (a.1 * L) :=
    Set.apply_rangeSplitting f x
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  have hdist := dist_asymptoticConeRayProjection_le hcomparison b.2 a.2 b.1 a.1 hL
  rw [hb, dist_self, zero_div] at hdist
  exact hdist

/-- The source projection contracts distances measured in units of the scale. -/
theorem lipschitzWith_asymptoticConeSourceRayProjection (hcomparison : RayComparison p)
    {L : ℝ} (hL : 0 < L) :
    LipschitzWith L.toNNReal⁻¹ (asymptoticConeSourceRayProjection hcomparison L) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨a, rfl⟩ := mem_asymptoticConeSourceRayRange_iff.mp hx
  obtain ⟨b, rfl⟩ := mem_asymptoticConeSourceRayRange_iff.mp hy
  rw [asymptoticConeSourceRayProjection_apply hcomparison hL,
    asymptoticConeSourceRayProjection_apply hcomparison hL,
    NNReal.coe_inv, Real.coe_toNNReal _ hL.le]
  simpa only [Subtype.dist_eq, inv_mul_eq_div] using
    dist_asymptoticConeRayProjection_le hcomparison a.2 b.2 a.1 b.1 hL

/-- Source ray points in a ball project onto the corresponding radial cone ball. -/
theorem image_asymptoticConeSourceRayProjection_ball (hcomparison : RayComparison p)
    {L : ℝ} (hL : 0 < L) (r : ℝ≥0) :
    asymptoticConeSourceRayProjection hcomparison L ''
        (Subtype.val ⁻¹' Metric.ball p ((r : ℝ) * L)) =
      {z | asymptoticConeRadius hcomparison z < r} := by
  have hdist (s : ℝ≥0) (γ : basedMinimizingRays p) :
      dist (rayExtension γ (s * L)) p = s * L := by
    rw [dist_comm, dist_rayExtension_base γ (mul_nonneg s.coe_nonneg hL.le)]
  ext z
  constructor
  · rintro ⟨⟨x, hmem⟩, hx, rfl⟩
    obtain ⟨a, rfl⟩ := mem_asymptoticConeSourceRayRange_iff.mp hmem
    rw [mem_ofPred_eq, asymptoticConeSourceRayProjection_apply hcomparison hL,
      asymptoticConeRadius_rayProjection]
    have hx' : (a.1 : ℝ) * L < (r : ℝ) * L := by
      simpa only [mem_preimage, Metric.mem_ball, hdist] using hx
    exact_mod_cast lt_of_mul_lt_mul_right hx' hL.le
  · intro hz
    obtain ⟨a, rfl⟩ := surjective_asymptoticConeProjection hcomparison z
    obtain ⟨γ, hγ⟩ := surjective_asymptoticLinkProjection hcomparison a.2
    refine ⟨⟨rayExtension γ (a.1 * L),
      rayExtension_mem_asymptoticConeSourceRayRange L (a.1, γ)⟩, ?_, ?_⟩
    · rw [mem_preimage, Metric.mem_ball, hdist]
      rw [mem_ofPred_eq, asymptoticConeRadius_projection] at hz
      have ha : (a.1 : ℝ) < (r : ℝ) := by exact_mod_cast hz
      exact mul_lt_mul_of_pos_right ha hL
    · rw [asymptoticConeSourceRayProjection_apply hcomparison hL (a.1, γ)]
      simp only [asymptoticConeRayProjection_def, hγ, Prod.mk.eta]

/-- The `n`-dimensional Euclidean Hausdorff measure of the cone ball of radius `r` is
at most `L⁻ⁿ` times that of the source ball centered at `p` with radius `r * L`. -/
theorem euclideanHausdorffMeasure_asymptoticCone_radial_ball_le
    [MeasurableSpace X] [BorelSpace X] (hcomparison : RayComparison p)
    (n : ℕ) {L : ℝ} (hL : 0 < L) (r : ℝ≥0) :
    Measure.euclideanHausdorffMeasure n {z | asymptoticConeRadius hcomparison z < r} ≤
      (ENNReal.ofReal L)⁻¹ ^ n *
        Measure.euclideanHausdorffMeasure n (Metric.ball p ((r : ℝ) * L)) := by
  let s : Set (asymptoticConeSourceRayRange p L) :=
    Subtype.val ⁻¹' Metric.ball p ((r : ℝ) * L)
  rw [← image_asymptoticConeSourceRayProjection_ball hcomparison hL r]
  calc
    _ ≤ ((L.toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n s :=
      (lipschitzWith_asymptoticConeSourceRayProjection hcomparison hL).lipschitzOnWith
        |>.euclideanHausdorffMeasure_image_le n
    _ ≤ (ENNReal.ofReal L)⁻¹ ^ n *
        Measure.euclideanHausdorffMeasure n (Metric.ball p ((r : ℝ) * L)) := by
      rw [ENNReal.coe_inv (by positivity : L.toNNReal ≠ 0), ENNReal.ofReal,
        ← isometry_subtypeVal.euclideanHausdorffMeasure_image]
      gcongr
      exact image_preimage_subset _ _

end TauCeti
