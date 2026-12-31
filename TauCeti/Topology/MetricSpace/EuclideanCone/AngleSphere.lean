/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Angle.Unoriented.AngleSphere
public import TauCeti.Topology.MetricSpace.EuclideanCone.Basic

/-!
# The Euclidean cone over the unit sphere

A real inner product space `V` is the Euclidean cone over its unit sphere with the angle metric:
`[r, u] ↦ r • u` is an isometry of `C(S(V))` onto `V`. This is polar coordinates together with the
law of cosines, and it is the reason for the cosine in the cone distance. The angle metric matters:
over the unit sphere of `V ≠ 0` with its chordal metric, `[r, u] ↦ r • u` is not an isometry
(`TauCeti.Examples.EuclideanCone.not_isometry_chordal`).

## Main definitions

* `TauCeti.AngleSphere.euclideanConeIsometryEquiv`: the isometry `C(S(V)) ≃ᵢ V`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in Mathematics
  33, AMS, 2001, Section 3.6.
-/

public section

noncomputable section

open Metric Real

namespace TauCeti

namespace AngleSphere

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The map `[r, u] ↦ r • u` from the cone over the unit sphere, with the vertex going to `0`. -/
private def coneToSpace : EuclideanCone (AngleSphere V) → V :=
  EuclideanCone.lift 0 fun r u ↦ r • (u.val : V)

private theorem isometry_coneToSpace : Isometry (coneToSpace V) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  cases x with
  | vertex =>
    cases y with
    | vertex => simp [coneToSpace]
    | mk s v hs => simp [coneToSpace, hs, hs.le, norm_smul, abs_of_pos]
  | mk r u hr =>
    cases y with
    | vertex => simp [coneToSpace, hr, hr.le, norm_smul, abs_of_pos]
    | mk s v hs =>
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanCone.dist_mk_mk_sq hr.le hs.le,
        min_eq_right (dist_le_pi u v), cos_dist, coneToSpace, EuclideanCone.lift_mk _ _ hr,
        EuclideanCone.lift_mk _ _ hs]
      simp only [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere,
        real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs]
      ring

private theorem surjective_coneToSpace : Function.Surjective (coneToSpace V) := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨.vertex, EuclideanCone.lift_vertex _ _⟩
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    refine ⟨.mk ‖x‖ ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx']⟩, ?_⟩
    rw [coneToSpace, EuclideanCone.lift_mk _ _ (norm_pos_iff.2 hx)]
    exact smul_inv_smul₀ hx' x

/-- **A real inner product space is the Euclidean cone over its unit sphere** with the angle
metric, by the isometry `[r, u] ↦ r • u`. For `V = EuclideanSpace ℝ (Fin n)` this is
`C(Sⁿ⁻¹) ≃ᵢ ℝⁿ`; for `n = 0` both sides are a point. -/
def euclideanConeIsometryEquiv : EuclideanCone (AngleSphere V) ≃ᵢ V where
  toEquiv := .ofBijective (coneToSpace V)
    ⟨(isometry_coneToSpace V).injective, surjective_coneToSpace V⟩
  isometry_toFun := isometry_coneToSpace V

variable {V}

@[simp]
theorem euclideanConeIsometryEquiv_vertex : euclideanConeIsometryEquiv V .vertex = 0 :=
  EuclideanCone.lift_vertex _ _

@[simp]
theorem euclideanConeIsometryEquiv_mk {r : ℝ} (hr : 0 ≤ r) (u : AngleSphere V) :
    euclideanConeIsometryEquiv V (.mk r u) = r • (u.val : V) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · exact EuclideanCone.lift_mk _ _ hr u

@[simp]
theorem euclideanConeIsometryEquiv_symm_zero : (euclideanConeIsometryEquiv V).symm 0 = .vertex := by
  rw [IsometryEquiv.symm_apply_eq, euclideanConeIsometryEquiv_vertex]

/-- The inverse isometry sends `r • u` to `[r, u]`. -/
theorem euclideanConeIsometryEquiv_symm_smul {r : ℝ} (hr : 0 ≤ r) (u : AngleSphere V) :
    (euclideanConeIsometryEquiv V).symm (r • (u.val : V)) = .mk r u := by
  rw [IsometryEquiv.symm_apply_eq, euclideanConeIsometryEquiv_mk hr]

end AngleSphere

end TauCeti
