/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Topology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Angular distance on the asymptotic unit slice

The angle determined by the chord distance satisfies the triangle inequality: compare the cone
distance through a suitably dilated intermediate direction with a planar triangle.

The triangle comparison adapts `unitSliceAngle_triangle` from the Poincaré conjecture
formalization linked below.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

/-- The angular distance recovered from the chord distance on the unit slice. -/
def asymptoticConeUnitAngle (x y : AsymptoticConeUnitSlice p hc) : ℝ :=
  Real.arccos (1 - dist x y ^ 2 / 2)

/-- Two unit directions have angle equal to the arccosine of one minus half the squared chord. -/
theorem asymptoticConeUnitAngle_def (x y : AsymptoticConeUnitSlice p hc) :
    asymptoticConeUnitAngle x y = Real.arccos (1 - dist x y ^ 2 / 2) := (rfl)

/-- The unit-slice angle is jointly continuous in the two directions. -/
theorem continuous_asymptoticConeUnitAngle : Continuous
    (fun q : AsymptoticConeUnitSlice p hc × AsymptoticConeUnitSlice p hc ↦
      asymptoticConeUnitAngle q.1 q.2) := by
  simp only [asymptoticConeUnitAngle_def]
  exact Real.continuous_arccos.comp
    (continuous_const.sub (((continuous_fst.dist continuous_snd).pow 2).div_const 2))

/-- The angle from a unit direction to itself is zero. -/
@[simp] theorem asymptoticConeUnitAngle_self (x : AsymptoticConeUnitSlice p hc) :
    asymptoticConeUnitAngle x x = 0 := by
  simp [asymptoticConeUnitAngle_def]

/-- The angle between two unit directions is nonnegative. -/
theorem asymptoticConeUnitAngle_nonneg (x y : AsymptoticConeUnitSlice p hc) :
    0 ≤ asymptoticConeUnitAngle x y := Real.arccos_nonneg _

/-- The angle between two unit directions is at most π. -/
theorem asymptoticConeUnitAngle_le_pi (x y : AsymptoticConeUnitSlice p hc) :
    asymptoticConeUnitAngle x y ≤ Real.pi := Real.arccos_le_pi _

/-- The angle between two unit directions is symmetric. -/
theorem asymptoticConeUnitAngle_comm (x y : AsymptoticConeUnitSlice p hc) :
    asymptoticConeUnitAngle x y = asymptoticConeUnitAngle y x := by
  rw [asymptoticConeUnitAngle, asymptoticConeUnitAngle, dist_comm x y]

/-- The cosine of the unit-slice angle recovers the chord distance. -/
theorem cos_asymptoticConeUnitAngle (x y : AsymptoticConeUnitSlice p hc) :
    Real.cos (asymptoticConeUnitAngle x y) = 1 - dist x y ^ 2 / 2 := by
  apply Real.cos_arccos
  · nlinarith [asymptoticConeUnitSlice_dist_le_two x y, dist_nonneg (x := x) (y := y)]
  · nlinarith [sq_nonneg (dist x y)]

/-- The unit-slice angle vanishes exactly when the directions agree. -/
@[simp] theorem asymptoticConeUnitAngle_eq_zero_iff (x y : AsymptoticConeUnitSlice p hc) :
    asymptoticConeUnitAngle x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hcos := cos_asymptoticConeUnitAngle x y
    rw [h, Real.cos_zero] at hcos
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])
  · rintro rfl
    exact asymptoticConeUnitAngle_self x

/-- The unit directions and their radii determine the distance between the dilated points by the
law of cosines. -/
theorem asymptoticConeUnitAngle_law_cos
    (x y : AsymptoticConeUnitSlice p hc) (r s : ℝ≥0) :
    dist (asymptoticConeDilation hc r x.val) (asymptoticConeDilation hc s y.val) ^ 2 =
      (r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * r * s * Real.cos (asymptoticConeUnitAngle x y) := by
  rw [dist_sq_asymptoticConeDilation, dist_comm (asymptoticConeDilation hc r x.val) y.val,
    dist_sq_asymptoticConeDilation, dist_comm y.val x.val]
  simp only [asymptoticConeRadius_dilation, x.property, y.property, mul_one,
    NNReal.coe_one, one_pow, cos_asymptoticConeUnitAngle, Subtype.dist_eq]
  ring

private theorem dist_sq_dilation_unitAngle (x z : AsymptoticConeUnitSlice p hc) (r : ℝ≥0) :
    dist x.val (asymptoticConeDilation hc r z.val) ^ 2 =
      (r : ℝ) ^ 2 + 1 - 2 * r * Real.cos (asymptoticConeUnitAngle x z) := by
  simpa only [asymptoticConeDilation_one, NNReal.coe_one, one_pow, add_comm (1 : ℝ),
    mul_one] using asymptoticConeUnitAngle_law_cos x z 1 r

/-- Unit directions with chord distance two make angle π. -/
theorem asymptoticConeUnitAngle_eq_pi_of_dist_eq_two {x y : AsymptoticConeUnitSlice p hc}
    (h : dist x y = 2) : asymptoticConeUnitAngle x y = Real.pi := by
  rw [asymptoticConeUnitAngle_def, h]
  norm_num [Real.arccos_neg_one]

/-- The unit-slice angle is π exactly at chord distance two. -/
@[simp] theorem asymptoticConeUnitAngle_eq_pi_iff (x y : AsymptoticConeUnitSlice p hc) :
    asymptoticConeUnitAngle x y = Real.pi ↔ dist x y = 2 := by
  refine ⟨fun h ↦ ?_, asymptoticConeUnitAngle_eq_pi_of_dist_eq_two⟩
  have hcos := cos_asymptoticConeUnitAngle x y
  rw [h, Real.cos_pi] at hcos
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by linarith only [hcos])

private theorem dist_dilation_unitAngle_eq {a b L : ℝ} (x z : AsymptoticConeUnitSlice p hc)
    (r : ℝ≥0) (ha : a = asymptoticConeUnitAngle x z) (hsa : 0 ≤ Real.sin a)
    (hs : 0 < Real.sin a + Real.sin b) (hL : 0 ≤ L)
    (hL2 : L ^ 2 = (Real.cos a - Real.cos b) ^ 2 + (Real.sin a + Real.sin b) ^ 2)
    (hr : (r : ℝ) = (Real.cos a * Real.sin b + Real.cos b * Real.sin a) /
        (Real.sin a + Real.sin b)) :
    dist x.val (asymptoticConeDilation hc r z.val) =
      Real.sin a / (Real.sin a + Real.sin b) * L := by
  have hd := dist_sq_dilation_unitAngle x z r
  rw [← ha] at hd
  have hsub : (r : ℝ) - Real.cos a =
      Real.sin a * (Real.cos b - Real.cos a) / (Real.sin a + Real.sin b) := by
    rw [hr]
    field_simp [hs.ne']
    ring
  have heq : dist x.val (asymptoticConeDilation hc r z.val) ^ 2 =
      (Real.sin a / (Real.sin a + Real.sin b) * L) ^ 2 := by
    calc
      _ = ((r : ℝ) - Real.cos a) ^ 2 + Real.sin a ^ 2 := by
        nlinarith only [hd, Real.sin_sq_add_cos_sq a]
      _ = _ := by
        rw [hsub, mul_pow, hL2]
        field_simp [hs.ne']
        ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (div_nonneg hsa hs.le) hL)).mp heq

/-- The angles between directions satisfy the triangle inequality. -/
theorem asymptoticConeUnitAngle_triangle (x z y : AsymptoticConeUnitSlice p hc) :
    asymptoticConeUnitAngle x y ≤ asymptoticConeUnitAngle x z + asymptoticConeUnitAngle z y := by
  by_cases hx : x = z
  · subst z
    simp [asymptoticConeUnitAngle]
  by_cases hy : y = z
  · subst z
    simp [asymptoticConeUnitAngle]
  let a := asymptoticConeUnitAngle x z
  let b := asymptoticConeUnitAngle z y
  have hb' : b = asymptoticConeUnitAngle y z := asymptoticConeUnitAngle_comm z y
  have ha : 0 < a := (asymptoticConeUnitAngle_nonneg x z).lt_of_ne
    (Ne.symm (mt (asymptoticConeUnitAngle_eq_zero_iff x z).mp hx))
  have hb : 0 < b := (asymptoticConeUnitAngle_nonneg z y).lt_of_ne
    (Ne.symm (mt (asymptoticConeUnitAngle_eq_zero_iff z y).mp (Ne.symm hy)))
  by_cases hlarge : Real.pi ≤ a + b
  · exact (asymptoticConeUnitAngle_le_pi x y).trans hlarge
  have hsum : a + b < Real.pi := lt_of_not_ge hlarge
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hs : 0 < Real.sin a + Real.sin b := add_pos hsa hsb
  -- The planar chord between angles `a` and `-b` crosses the intermediate ray here.
  let r : ℝ≥0 := ⟨(Real.cos a * Real.sin b + Real.cos b * Real.sin a) /
    (Real.sin a + Real.sin b), by
      rw [mul_comm (Real.cos a), ← Real.sin_add, add_comm b a]
      exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hsum).le hs.le⟩
  let L := Real.sqrt ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a + Real.sin b) ^ 2)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = (Real.cos a - Real.cos b) ^ 2 + (Real.sin a + Real.sin b) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr : (r : ℝ) = (Real.cos a * Real.sin b + Real.cos b * Real.sin a) /
      (Real.sin a + Real.sin b) := NNReal.coe_mk _ _
  have hxz := dist_dilation_unitAngle_eq (a := a) x z r rfl hsa.le hs hL hL2 hr
  have hyz := dist_dilation_unitAngle_eq y z r hb' hsb.le (by rwa [add_comm]) hL
    (by rw [hL2]; ring) (by rw [hr]; ring)
  have hsplit : Real.sin a / (Real.sin a + Real.sin b) * L +
      Real.sin b / (Real.sin b + Real.sin a) * L = L := by
    have hs' : Real.sin b + Real.sin a ≠ 0 := (add_pos hsb hsa).ne'
    field_simp [hs.ne', hs']
    ring
  have htriangle : dist x.val y.val ≤ L := by
    have h := dist_triangle x.val (asymptoticConeDilation hc r z.val) y.val
    rw [dist_comm (asymptoticConeDilation hc r z.val) y.val, hxz, hyz] at h
    linarith only [h, hsplit]
  have hLcos : L ^ 2 = 2 - 2 * Real.cos (a + b) := by
    rw [Real.cos_add]
    nlinarith only [hL2, Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
  have hcos : Real.cos (a + b) ≤ 1 - dist x y ^ 2 / 2 := by
    rw [Subtype.dist_eq]
    nlinarith only [hLcos, (sq_le_sq₀ dist_nonneg hL).mpr htriangle]
  exact (Real.arccos_le_arccos hcos).trans_eq (Real.arccos_cos (add_pos ha hb).le hsum.le)


end TauCeti
