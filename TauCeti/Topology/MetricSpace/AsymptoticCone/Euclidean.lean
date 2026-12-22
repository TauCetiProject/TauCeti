/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Measure
import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.InnerProductSpace.Sphere.Chord

/-!
# A Euclidean cone from a chordally round link

A chord-distance isometry from the asymptotic link to the unit sphere of a real inner product
space extends radially to an isometry of the cone. When the space is nontrivial, the extension is
surjective and identifies radial cone balls with balls about the origin, preserving Hausdorff
measure.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace TauCeti

variable {X E : Type*} [MetricSpace X] {p : X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chordally identified unit directions give a map on the cone
separation quotient, including its collapsed radius-zero slice. -/
def asymptoticConeEuclideanMap (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1) :
    AsymptoticCone p hcomparison → E :=
  asymptoticConeLift hcomparison
    (fun a => (a.1 : ℝ) • (e a.2 : E)) (fun a b hab => by
      apply dist_eq_zero.mp
      rwa [dist_smul_smul_of_mem_sphere, e.dist_eq, ← conePairDistance_def hcomparison a b])

/-- The Euclidean image of a representative is its direction scaled by its radius. -/
@[simp] theorem asymptoticConeEuclideanMap_projection (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1)
    (a : ℝ≥0 × AsymptoticLink p hcomparison) :
    asymptoticConeEuclideanMap hcomparison e (asymptoticConeProjection hcomparison a) =
      (a.1 : ℝ) • (e a.2 : E) := by
  rw [asymptoticConeEuclideanMap, asymptoticConeLift_projection]

/-- Radial extension preserves the cone metric on the separation quotient. -/
theorem isometry_asymptoticConeEuclideanMap (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1) :
    Isometry (asymptoticConeEuclideanMap hcomparison e) := by
  apply Isometry.of_dist_eq
  intro a b
  obtain ⟨a, rfl⟩ := surjective_asymptoticConeProjection hcomparison a
  obtain ⟨b, rfl⟩ := surjective_asymptoticConeProjection hcomparison b
  rw [asymptoticConeEuclideanMap_projection, asymptoticConeEuclideanMap_projection,
    dist_smul_smul_of_mem_sphere, e.dist_eq, dist_asymptoticConeProjection]

/-- Euclidean distance from the origin equals the cone radius. -/
@[simp] theorem norm_asymptoticConeEuclideanMap (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1)
    (z : AsymptoticCone p hcomparison) :
    ‖asymptoticConeEuclideanMap hcomparison e z‖ = asymptoticConeRadius hcomparison z := by
  obtain ⟨a, rfl⟩ := surjective_asymptoticConeProjection hcomparison z
  simp only [asymptoticConeEuclideanMap_projection, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg a.1.coe_nonneg, norm_eq_of_mem_sphere (e a.2), mul_one,
    asymptoticConeRadius_projection]

variable [Nontrivial E]

/-- Every vector has a cone representative, including the origin. -/
theorem surjective_asymptoticConeEuclideanMap (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1) :
    Function.Surjective (asymptoticConeEuclideanMap hcomparison e) := by
  intro x
  by_cases hx : x = 0
  · obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr (by norm_num)
    refine ⟨asymptoticConeProjection hcomparison (0, e.symm ⟨u, hu⟩), ?_⟩
    simp [hx]
  · let u : Metric.sphere (0 : E) 1 :=
      ⟨NormedSpace.normalize x, by
        simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hx⟩
    refine ⟨asymptoticConeProjection hcomparison (‖x‖₊, e.symm u), ?_⟩
    rw [asymptoticConeEuclideanMap_projection, e.apply_symm_apply]
    exact NormedSpace.norm_smul_normalize x

/-- A chordally round asymptotic link produces a Euclidean isometry of the
metric cone. Nontriviality ensures the sphere supplies a vertex representative. -/
def asymptoticConeEuclideanIsometry (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1) :
    AsymptoticCone p hcomparison ≃ᵢ E where
  toEquiv := Equiv.ofBijective (asymptoticConeEuclideanMap hcomparison e)
    ⟨(isometry_asymptoticConeEuclideanMap hcomparison e).injective,
      surjective_asymptoticConeEuclideanMap hcomparison e⟩
  isometry_toFun := isometry_asymptoticConeEuclideanMap hcomparison e

/-- The constructed isometry acts by the radial extension map. -/
@[simp] theorem asymptoticConeEuclideanIsometry_apply (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1)
    (z : AsymptoticCone p hcomparison) :
    asymptoticConeEuclideanIsometry hcomparison e z =
      asymptoticConeEuclideanMap hcomparison e z := (rfl)

/-- Radial cone balls map exactly to balls about the origin under the constructed isometry. -/
theorem image_asymptoticCone_radial_ball (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1)
    (R : ℝ) :
    asymptoticConeEuclideanIsometry hcomparison e ''
      {z | (asymptoticConeRadius hcomparison z : ℝ) < R} =
        Metric.ball (0 : E) R := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      asymptoticConeEuclideanIsometry_apply, norm_asymptoticConeEuclideanMap] using hz
  · intro hx
    obtain ⟨z, rfl⟩ := (asymptoticConeEuclideanIsometry hcomparison e).surjective x
    refine ⟨z, ?_, rfl⟩
    simpa only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      asymptoticConeEuclideanIsometry_apply, norm_asymptoticConeEuclideanMap] using hx

/-- Chordal roundness identifies the Hausdorff measure of every radial ball with that of a
Euclidean ball of the same radius. -/
theorem hausdorffMeasure_asymptoticCone_radial_ball
    [MeasurableSpace E] [BorelSpace E] (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1)
    (d R : ℝ) :
    μH[d] {z : AsymptoticCone p hcomparison | (asymptoticConeRadius hcomparison z : ℝ) < R} =
      μH[d] (Metric.ball (0 : E) R) := by
  rw [← (asymptoticConeEuclideanIsometry hcomparison e).hausdorffMeasure_image d,
    image_asymptoticCone_radial_ball hcomparison e R]

end TauCeti
