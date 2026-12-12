/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Topology
public import TauCeti.Topology.MetricSpace.Length
public import TauCeti.Topology.Path.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.Homotopy.Path

/-!
# Radial geometry of asymptotic cone segments

The squared radius interpolates quadratically along a supplied segment. A segment between unit
points at chord distance less than two stays at positive radius. More generally, any path between
unit points at positive radius normalizes to a path in the unit slice.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Lemma 41.4.
* `radial_sq_eq_of_minimizing_between` and `radial_sq_interpolation_of_minimizing_segment`
  from `RadialQuadratic.lean`, adapted upstream from `QuadraticIdentity.lean`.
* `asymptoticConeRadius_sq_on_metric_segment`, `asymptoticConeRadius_lower_bound_on_unit_segment`,
  and `exists_normalized_path_of_metric_segment` from `AngularPaths.lean`.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

private theorem dist_mul_asymptoticConeRadius_sq_eq_of_dist_eq_add_dist_of_pos
    (x y z : AsymptoticCone p hc) (hxz : 0 < dist x z) (hzy : 0 < dist z y)
    (hbetween : dist x y = dist x z + dist z y) :
    dist x y * (asymptoticConeRadius hc z : ℝ) ^ 2 =
      dist z y * (asymptoticConeRadius hc x : ℝ) ^ 2 +
        dist x z * (asymptoticConeRadius hc y : ℝ) ^ 2 - dist x y * dist x z * dist z y := by
  let r (w : AsymptoticCone p hc) := (asymptoticConeRadius hc w : ℝ) ^ 2
  let P (w : AsymptoticCone p hc) (a : ℝ) :=
    a ^ 2 * r z + r w - a * (r z + r w - dist w z ^ 2)
  have hP (w : AsymptoticCone p hc) : P w 1 = dist w z ^ 2 := by
    dsimp only [P]
    ring
  have hderiv (w : AsymptoticCone p hc) :
      HasDerivAt (P w) (r z - r w + dist w z ^ 2) 1 := by
    convert (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (r z)).add
      (hasDerivAt_const 1 (r w))).sub
        ((hasDerivAt_id 1).mul_const (r z + r w - dist w z ^ 2)) using 1
    · funext a
      simp only [P, Pi.add_apply, Pi.sub_apply, id_eq]
    · norm_num
      ring
  have hx : P x 1 ≠ 0 := by rw [hP]; exact pow_ne_zero 2 hxz.ne'
  have hy : P y 1 ≠ 0 := by rw [hP, dist_comm y z]; exact pow_ne_zero 2 hzy.ne'
  let f (a : ℝ) := Real.sqrt (P x a) + Real.sqrt (P y a)
  -- The sum cannot decrease when the intermediate point is dilated.
  have hmin : IsLocalMin f 1 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a ha
    have hd (w : AsymptoticCone p hc) :
        P w a = dist w (asymptoticConeDilation hc a.toNNReal z) ^ 2 := by
      rw [dist_sq_asymptoticConeDilation, Real.coe_toNNReal _ ha.le]
    simp only [f, hP, hd, Real.sqrt_sq dist_nonneg]
    rw [dist_comm y z, ← hbetween,
      dist_comm y (asymptoticConeDilation hc a.toNNReal z)]
    exact dist_triangle _ _ _
  have hzero := hmin.hasDerivAt_eq_zero (((hderiv x).sqrt hx).add ((hderiv y).sqrt hy))
  simp only [hP, Real.sqrt_sq dist_nonneg, dist_comm y z] at hzero
  field_simp [hxz.ne', hzy.ne'] at hzero
  have hweight : dist x y * r z = dist z y * r x + dist x z * r y -
      dist x y * dist x z * dist z y := by
    rw [hbetween]
    linear_combination hzero
  exact hweight

/-- For a point metrically between two cone points, including either endpoint, the endpoint
distances determine the weighted squared-radius identity. -/
theorem dist_mul_asymptoticConeRadius_sq_eq_of_dist_eq_add_dist
    (x y z : AsymptoticCone p hc) (hbetween : dist x y = dist x z + dist z y) :
    dist x y * (asymptoticConeRadius hc z : ℝ) ^ 2 =
      dist z y * (asymptoticConeRadius hc x : ℝ) ^ 2 +
        dist x z * (asymptoticConeRadius hc y : ℝ) ^ 2 - dist x y * dist x z * dist z y := by
  by_cases hx : z = x
  · subst z
    simp
  by_cases hy : z = y
  · subst z
    simp
  exact dist_mul_asymptoticConeRadius_sq_eq_of_dist_eq_add_dist_of_pos x y z
    (dist_pos.mpr (Ne.symm hx)) (dist_pos.mpr hy) hbetween

/-- Squared radius along a constant-speed cone segment interpolates quadratically,
with correction term determined by the squared distance between its endpoints. -/
theorem IsGeodesicSegment.asymptoticConeRadius_sq_apply
    {x y : AsymptoticCone p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (asymptoticConeRadius hc (γ t) : ℝ) ^ 2 =
      (1 - t) * (asymptoticConeRadius hc x : ℝ) ^ 2 +
        t * (asymptoticConeRadius hc y : ℝ) ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have hxz := hγ.dist_source_apply ht
  have hzy := hγ.dist_apply_target ht
  by_cases hxy : x = y
  · subst y
    rw [dist_self, mul_zero] at hxz
    rw [← dist_eq_zero.mp hxz, dist_self]
    ring
  have hd := dist_pos.mpr hxy
  have hweight := dist_mul_asymptoticConeRadius_sq_eq_of_dist_eq_add_dist x y (γ t)
    (by rw [hxz, hzy]; ring)
  rw [hxz, hzy] at hweight
  apply mul_left_cancel₀ hd.ne'
  linear_combination hweight

/-- The radius along a segment between two unit points is bounded below by
its midpoint radius, which is positive at chord distance less than two. -/
theorem IsGeodesicSegment.sqrt_one_sub_dist_sq_div_four_le_asymptoticConeRadius
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (1 - dist x y ^ 2 / 4) ≤ (asymptoticConeRadius hc (γ t) : ℝ) := by
  refine (Real.sqrt_le_iff).mpr ⟨(asymptoticConeRadius hc (γ t)).coe_nonneg, ?_⟩
  rw [hγ.asymptoticConeRadius_sq_apply ht, x.property, y.property]
  simp only [NNReal.coe_one, one_pow, mul_one, ← Subtype.dist_eq]
  nlinarith [mul_nonneg (sq_nonneg (t - 1 / 2)) (sq_nonneg (dist x y))]

/-- A cone segment joining unit points at chord distance less than two has positive radius. -/
theorem IsGeodesicSegment.asymptoticConeRadius_pos
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < asymptoticConeRadius hc (γ t) := by
  have hsqrt : 0 < Real.sqrt (1 - dist x y ^ 2 / 4) := by
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr hxy) (by positivity : 0 < 2 + dist x y)]
  exact NNReal.coe_pos.mp
    (hsqrt.trans_le (hγ.sqrt_one_sub_dist_sq_div_four_le_asymptoticConeRadius ht))

end TauCeti

namespace Path

open TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

/-- A path between unit points at positive radius normalizes to a path in the unit slice. -/
noncomputable def asymptoticConeUnitPath {x y : AsymptoticConeUnitSlice p hc}
    (γ : Path x.val y.val) (hpos : ∀ t, 0 < asymptoticConeRadius hc (γ t)) : Path x y := by
  let u (z : AsymptoticConeUnitSlice p hc) : AsymptoticConePositive p hc :=
    ⟨z.val, by rw [z.property]; exact zero_lt_one⟩
  have hfix (z : AsymptoticConeUnitSlice p hc) : z = asymptoticConeNormalize hc (u z) := by
    apply Subtype.ext
    simp only [asymptoticConeNormalize_val, u, z.property, inv_one, asymptoticConeDilation_one]
  let γpos : Path (u x) (u y) :=
    Path.codRestrict (s := {z | 0 < asymptoticConeRadius hc z}) (x := u x) (y := u y) γ hpos
  exact (γpos.map (continuous_asymptoticConeNormalize hc)).cast (hfix x) (hfix y)

/-- The ambient values of the normalized path are the radial dilations to radius one. -/
@[simp]
theorem asymptoticConeUnitPath_apply_val {x y : AsymptoticConeUnitSlice p hc}
    (γ : Path x.val y.val) (hpos : ∀ t, 0 < asymptoticConeRadius hc (γ t)) (t : unitInterval) :
    (γ.asymptoticConeUnitPath hpos t).val =
      asymptoticConeDilation hc (asymptoticConeRadius hc (γ t))⁻¹ (γ t) := by
  simp only [Path.asymptoticConeUnitPath, Path.cast_coe, Path.map_coe,
    Function.comp_apply, asymptoticConeNormalize_val]
  rw [Path.codRestrict_coe]

end Path

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

/-- A segment connecting unit points at chord distance less than two normalizes to a path. -/
noncomputable def IsGeodesicSegment.asymptoticConeUnitPath
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2) : Path x y :=
  (Path.ofLine hγ.continuousOn hγ.source hγ.target).asymptoticConeUnitPath
    (fun t ↦ by simpa only [Path.ofLine_apply] using hγ.asymptoticConeRadius_pos hxy t.property)

/-- Ambient values along the normalized short segment are the radial dilations to radius one. -/
@[simp]
theorem IsGeodesicSegment.asymptoticConeUnitPath_apply_val
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2) (t : unitInterval) :
    (hγ.asymptoticConeUnitPath hxy t).val =
      asymptoticConeDilation hc (asymptoticConeRadius hc (γ t))⁻¹ (γ t) := by
  simp only [IsGeodesicSegment.asymptoticConeUnitPath, Path.asymptoticConeUnitPath_apply_val,
    Path.ofLine_apply]

end TauCeti
