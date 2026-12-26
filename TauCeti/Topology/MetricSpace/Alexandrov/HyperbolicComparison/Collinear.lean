/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicFourPoint
import Mathlib.Tactic.FinCases

/-!
# Collinear comparison angles

A point between two distinct endpoints gives comparison angle pi. The
four-point inequality then bounds the sum of the comparison angles from a
third point to those endpoints by pi, including coincident third points.
-/

public noncomputable section

namespace TauCeti

/-- A degenerate triangle with opposite side equal to the sum of its positive
adjacent sides has comparison angle pi. -/
theorem hyperbolicComparisonAngle_add_eq_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hyperbolicComparisonAngle a b (a + b) = Real.pi := by
  have hden : Real.sinh a * Real.sinh b ≠ 0 :=
    mul_ne_zero (Real.sinh_pos_iff.mpr ha).ne' (Real.sinh_pos_iff.mpr hb).ne'
  rw [hyperbolicComparisonAngle_def, Real.cosh_add]
  have hquot :
      (Real.cosh a * Real.cosh b -
        (Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b)) /
        (Real.sinh a * Real.sinh b) = -1 := by
    apply (div_eq_iff hden).mpr
    ring
  rw [hquot, Real.arccos_neg_one]

/-- Two coincident points distinct from the center have comparison angle zero. -/
theorem hyperbolicComparisonAngle_self_zero {a : ℝ} (ha : 0 < a) :
    hyperbolicComparisonAngle a a 0 = 0 := by
  have hs : Real.sinh a * Real.sinh a ≠ 0 :=
    mul_ne_zero (Real.sinh_pos_iff.mpr ha).ne' (Real.sinh_pos_iff.mpr ha).ne'
  have hnum : Real.cosh a * Real.cosh a - 1 = Real.sinh a * Real.sinh a := by
    nlinarith only [Real.cosh_sq_sub_sinh_sq a]
  rw [hyperbolicComparisonAngle_def, Real.cosh_zero, hnum, div_self hs, Real.arccos_one]

/-- At a point between two endpoints, the comparison angles from any third
point to those endpoints have sum at most pi. -/
theorem HasHyperbolicFourPointComparison.hyperbolicComparisonAngle_add_le_pi_of_between
    {X : Type*} [MetricSpace X] (hX : HasHyperbolicFourPointComparison X) {p y z q : X}
    (hpy : p ≠ y) (hyz : 0 < dist y z) (hyq : 0 < dist y q)
    (hbetween : dist z q = dist y z + dist y q) :
    hyperbolicComparisonAngle (dist y p) (dist y z) (dist p z) +
      hyperbolicComparisonAngle (dist y p) (dist y q) (dist p q) ≤ Real.pi := by
  by_cases hpz : p = z
  · subst p
    rw [dist_self, hyperbolicComparisonAngle_self_zero hyz, hbetween,
      hyperbolicComparisonAngle_add_eq_pi hyz hyq, zero_add]
  by_cases hpq : p = q
  · subst p
    rw [dist_self, hyperbolicComparisonAngle_self_zero hyq, add_zero, dist_comm q z, hbetween,
      add_comm (dist y z) (dist y q), hyperbolicComparisonAngle_add_eq_pi hyq hyz]
  have hyz' : y ≠ z := dist_pos.mp hyz
  have hyq' : y ≠ q := dist_pos.mp hyq
  have hzq : z ≠ q := by
    intro heq
    rw [heq, dist_self] at hbetween
    linarith
  let v : Fin 4 → X := ![y, p, z, q]
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [v, Ne.symm hpy, Ne.symm hpz, Ne.symm hpq, Ne.symm hyz',
        Ne.symm hyq', Ne.symm hzq]
  have hfour := hX.angle_sum_le v hv
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hfour
  rw [hbetween, hyperbolicComparisonAngle_add_eq_pi hyz hyq] at hfour
  linarith only [hfour]

/-- Opposite endpoints of a minimizing segment give complementary upper
bounds for comparison angles at an interior point. -/
theorem HasHyperbolicFourPointComparison.hyperbolicComparisonAngle_le_pi_sub_of_between
    {X : Type*} [MetricSpace X] (hX : HasHyperbolicFourPointComparison X) {p y z q : X}
    (hpy : p ≠ y) (hyz : 0 < dist y z) (hyq : 0 < dist y q)
    (hbetween : dist z q = dist y z + dist y q) :
    hyperbolicComparisonAngle (dist y p) (dist y z) (dist p z) ≤
      Real.pi - hyperbolicComparisonAngle (dist y p) (dist y q) (dist p q) := by
  linarith only [hX.hyperbolicComparisonAngle_add_le_pi_of_between hpy hyz hyq hbetween]

end TauCeti
