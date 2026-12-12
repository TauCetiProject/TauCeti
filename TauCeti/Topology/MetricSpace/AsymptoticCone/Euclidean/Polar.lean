/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Euclidean
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Topology
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.InnerProductSpace.Sphere.Chord

/-!
# Euclidean identification in polar coordinates

The positive cone has radius and angle coordinates. For a chordally round link, the radial
Euclidean map reconstructs the vector from these coordinates. Under this identification,
normalization to the cone's unit slice agrees with Euclidean normalization.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open scoped NNReal

namespace TauCeti

variable {X E : Type*} [MetricSpace X] {p : X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the positive cone, the radial map scales the Euclidean angle by the cone radius. -/
theorem asymptoticConeEuclideanMap_radius_angle (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1)
    (z : AsymptoticConePositive p hcomparison) :
    asymptoticConeEuclideanMap hcomparison e z.val =
      (asymptoticConeRadius hcomparison z.val : ℝ) •
        (e (asymptoticConeAngle hcomparison z) : E) := by
  have hz := congrArg Subtype.val (asymptoticConePositiveProjection_radius_angle hcomparison z)
  simpa only [asymptoticConePositiveProjection_val, asymptoticConeEuclideanMap_projection] using
    (congrArg (asymptoticConeEuclideanMap hcomparison e) hz).symm

/-- The radial Euclidean map sends cone normalization to normalization of the vector. -/
theorem asymptoticConeEuclideanMap_normalize (hcomparison : RayComparison p)
    (e : AsymptoticLink p hcomparison ≃ᵢ Metric.sphere (0 : E) 1)
    (z : AsymptoticConePositive p hcomparison) :
    asymptoticConeEuclideanMap hcomparison e (asymptoticConeNormalize hcomparison z).val =
      NormedSpace.normalize (asymptoticConeEuclideanMap hcomparison e z.val) := by
  have hunit := congrArg (asymptoticConeNormalize hcomparison)
    (asymptoticConePositiveProjection_radius_angle hcomparison z)
  rw [asymptoticConeNormalize_projection] at hunit
  have hr : 0 < (asymptoticConeRadius hcomparison z.val : ℝ) := by exact_mod_cast z.property
  rw [← hunit, asymptoticConeUnitProjection_val, asymptoticConeEuclideanMap_projection,
    NNReal.coe_one, one_smul, asymptoticConeEuclideanMap_radius_angle,
    NormedSpace.normalize_smul_of_pos hr,
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere (e _))]

end TauCeti
