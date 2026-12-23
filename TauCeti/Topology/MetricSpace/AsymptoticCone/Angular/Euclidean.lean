/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Angular comparison with a Euclidean sphere

A chord-preserving identification of the cone unit slice with the Euclidean sphere
identifies their angles.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

/-- Angles on the cone unit slice and the Euclidean sphere agree exactly when their chords
have the same length. -/
theorem asymptoticConeUnitAngle_eq_angle_iff_dist_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : AsymptoticConeUnitSlice p hc}
    {u v : Metric.sphere (0 : E) 1} :
    asymptoticConeUnitAngle x y = InnerProductGeometry.angle (u : E) (v : E) ↔
      dist u v = dist x y := by
  have hx : ‖(u : E)‖ = 1 := by simp
  have hy : ‖(v : E)‖ = 1 := by simp
  have hcos : Real.cos (InnerProductGeometry.angle (u : E) (v : E)) = 1 - dist u v ^ 2 / 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hx, hy,
      ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hx hy]
    ring
  constructor
  · intro h
    have heq := congrArg Real.cos h
    rw [cos_asymptoticConeUnitAngle, hcos] at heq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [heq])
  · intro h
    exact Real.injOn_cos
      ⟨asymptoticConeUnitAngle_nonneg x y, asymptoticConeUnitAngle_le_pi x y⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      (by rw [cos_asymptoticConeUnitAngle, hcos, h])


end TauCeti
