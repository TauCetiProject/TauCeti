/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Basic
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Radial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Angular coordinates of normalized cone segments

An arctangent coordinate measures the angular increments along the radial normalization of a
segment between non-antipodal unit directions. In particular the midpoint bisects the angle.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open scoped NNReal unitInterval

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

/-- The signed arctangent coordinate, interpreted geometrically on a normalized segment of chord
length `0 ≤ d < 2`, with its origin at the midpoint. -/
noncomputable def asymptoticConeUnitPathArctan (d : ℝ) (t : I) : ℝ :=
  Real.arctan (((t : ℝ) - 1 / 2) * d / Real.sqrt (1 - d ^ 2 / 4))

/-- The coordinate formula; for `0 ≤ d < 2` it is the arctangent of the signed tangent leg
divided by the perpendicular leg of the segment. -/
theorem asymptoticConeUnitPathArctan_def (d : ℝ) (t : I) :
    asymptoticConeUnitPathArctan d t =
      Real.arctan (((t : ℝ) - 1 / 2) * d / Real.sqrt (1 - d ^ 2 / 4)) := (rfl)

/-- The signed arctangent coordinate at the initial endpoint. -/
@[simp] theorem asymptoticConeUnitPathArctan_zero (d : ℝ) : asymptoticConeUnitPathArctan d 0 =
    -Real.arctan (d / 2 / Real.sqrt (1 - d ^ 2 / 4)) := by
  rw [asymptoticConeUnitPathArctan_def, Set.Icc.coe_zero, ← Real.arctan_neg]
  congr 1
  ring

/-- The signed arctangent coordinate at the final endpoint. -/
@[simp] theorem asymptoticConeUnitPathArctan_one (d : ℝ) : asymptoticConeUnitPathArctan d 1 =
    Real.arctan (d / 2 / Real.sqrt (1 - d ^ 2 / 4)) := by
  rw [asymptoticConeUnitPathArctan_def, Set.Icc.coe_one]
  congr 1
  ring

/-- The signed arctangent coordinate vanishes at the midpoint. -/
@[simp] theorem asymptoticConeUnitPathArctan_half (d : ℝ) :
    asymptoticConeUnitPathArctan d unitInterval.half = 0 := by
  simp only [asymptoticConeUnitPathArctan_def, unitInterval.coe_half, sub_self, zero_mul,
    zero_div, Real.arctan_zero]

/-- For a nonnegative chord length the signed arctangent coordinate is monotone. -/
theorem monotone_asymptoticConeUnitPathArctan {d : ℝ} (hd : 0 ≤ d) :
    Monotone (asymptoticConeUnitPathArctan d) := by
  intro s t hst
  simp only [asymptoticConeUnitPathArctan_def]
  exact Real.arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.mpr hst) _) hd)
    (Real.sqrt_nonneg _))

/-- The angular increments of a radially normalized non-antipodal cone segment are the
increments of its monotone arctangent coordinate. -/
theorem IsGeodesicSegment.asymptoticConeUnitAngle_asymptoticConeUnitPath
    {x y : AsymptoticConeUnitSlice p hc}
    {γ : ℝ → AsymptoticCone p hc} (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2)
    {s t : I} (hst : s ≤ t) :
    asymptoticConeUnitAngle (hγ.asymptoticConeUnitPath hxy s) (hγ.asymptoticConeUnitPath hxy t) =
      asymptoticConeUnitPathArctan (dist x y) t - asymptoticConeUnitPathArctan (dist x y) s := by
  let b := Real.sqrt (1 - dist x y ^ 2 / 4)
  let a (t : I) := (t.val - 1 / 2) * dist x y
  let r (t : I) := asymptoticConeRadius hc (γ t)
  let φ := asymptoticConeUnitPathArctan (dist x y)
  let θ := hγ.asymptoticConeUnitPath hxy
  have hb2 : b ^ 2 = 1 - dist x y ^ 2 / 4 := by
    apply Real.sq_sqrt
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy.le) (by positivity : 0 ≤ 2 + dist x y)]
  have hb : 0 < b := by
    apply Real.sqrt_pos.mpr
    nlinarith only [mul_pos (sub_pos.mpr hxy) (by positivity : 0 < 2 + dist x y)]
  have hr (t : I) : 0 < r t := hγ.asymptoticConeRadius_pos hxy t.property
  have hsq (t : I) : (r t : ℝ) ^ 2 = b ^ 2 + a t ^ 2 := by
    have h := hγ.asymptoticConeRadius_sq_apply t.property
    simp only [x.property, y.property, NNReal.coe_one, one_pow, mul_one, ← Subtype.dist_eq] at h
    dsimp only [r, a]
    rw [h, hb2]
    ring
  have hrestore (t : I) : asymptoticConeDilation hc (r t) (θ t).val = γ t := by
    rw [hγ.asymptoticConeUnitPath_apply_val, asymptoticConeDilation_mul,
      mul_inv_cancel₀ (hr t).ne', asymptoticConeDilation_one]
  have hmono : Monotone φ := monotone_asymptoticConeUnitPathArctan dist_nonneg
  have hcos : Real.cos (asymptoticConeUnitAngle (θ s) (θ t)) = Real.cos (φ t - φ s) := by
    have hcone := asymptoticConeUnitAngle_law_cos
      (θ s) (θ t) (r s) (r t)
    rw [hrestore, hrestore, hγ.dist_eq s s.property t t.property, ← Subtype.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr hst))] at hcone
    have hcosφ (u : I) : Real.cos (φ u) = b / r u :=
      Real.cos_arctan_div hb (NNReal.coe_pos.mpr (hr u)) (a u) (hsq u)
    have hsinφ (u : I) : Real.sin (φ u) = a u / r u :=
      Real.sin_arctan_div hb (NNReal.coe_pos.mpr (hr u)) (a u) (hsq u)
    rw [Real.cos_sub, hcosφ s, hsinφ s, hcosφ t, hsinφ t]
    apply mul_left_cancel₀ (mul_pos (NNReal.coe_pos.mpr (hr s)) (NNReal.coe_pos.mpr (hr t))).ne'
    field_simp [(NNReal.coe_pos.mpr (hr s)).ne', (NNReal.coe_pos.mpr (hr t)).ne']
    dsimp only [a] at hsq hcone ⊢
    linear_combination (hsq s + hsq t + hcone) / 2
  apply Real.injOn_cos
    ⟨asymptoticConeUnitAngle_nonneg _ _, asymptoticConeUnitAngle_le_pi _ _⟩
    ⟨sub_nonneg.mpr (hmono hst), ?_⟩ hcos
  simp only [φ, asymptoticConeUnitPathArctan_def]
  linarith only [Real.arctan_lt_pi_div_two (a t / b), Real.neg_pi_div_two_lt_arctan (a s / b)]

/-- The normalized cone midpoint bisects the angle between two non-antipodal unit directions. -/
theorem IsGeodesicSegment.asymptoticConeUnitAngle_midpoint
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2) :
    asymptoticConeUnitAngle x (hγ.asymptoticConeUnitPath hxy unitInterval.half) =
      asymptoticConeUnitAngle x y / 2 ∧
      asymptoticConeUnitAngle (hγ.asymptoticConeUnitPath hxy unitInterval.half) y =
        asymptoticConeUnitAngle x y / 2 := by
  let θ := hγ.asymptoticConeUnitPath hxy
  have hangle (s u : I) (hsu : s ≤ u) :=
    hγ.asymptoticConeUnitAngle_asymptoticConeUnitPath hxy hsu
  have hleft := hangle 0 unitInterval.half unitInterval.nonneg'
  have hright := hangle unitInterval.half 1 unitInterval.le_one'
  have hends := hangle 0 1 unitInterval.nonneg'
  rw [θ.source] at hleft hends
  rw [θ.target] at hright hends
  simp only [asymptoticConeUnitPathArctan_zero, asymptoticConeUnitPathArctan_one,
    asymptoticConeUnitPathArctan_half]
    at hleft hright hends
  constructor <;> linarith only [hleft, hright, hends]

end TauCeti
