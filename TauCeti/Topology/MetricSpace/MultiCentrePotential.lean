/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Gibbons–Hawking multi-centre potential

The radial lower bound used in the completeness argument and the first-order expansion
at infinity use only the triangle inequality. In particular they apply in Euclidean
three-space with origin `o`, where the leading coefficient is half the number of centres.
-/

@[expose] public section

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The Gibbons–Hawking potential with constant term `c` and centres `s`.
Geometrically it is used away from the centres. Division by zero gives zero in Lean. -/
noncomputable def multiCentrePotential (s : Finset X) (c : ℝ) (x : X) : ℝ :=
  c + ∑ p ∈ s, 1 / (2 * dist x p)

/-- Outside the ball containing the centres, each pole contributes at least
one quarter of the reciprocal radius, provided the evaluation point avoids the poles. -/
theorem le_multiCentrePotential (s : Finset X) (c : ℝ) (o x : X)
    (hs : ∀ p ∈ s, dist p o ≤ dist x o) (hx : ∀ p ∈ s, 0 < dist x p) :
    c + s.card / (4 * dist x o) ≤ multiCentrePotential s c x := by
  unfold multiCentrePotential
  apply add_le_add_right
  calc
    _ = ∑ _p ∈ s, 1 / (4 * dist x o) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun p hp ↦
      one_div_le_one_div_of_le (mul_pos two_pos (hx p hp))
        (by linarith [dist_triangle_right x p o, hs p hp])

/-- Beyond twice the radius of the centres, the error in replacing all poles by
one pole at `o` is bounded by the first radial moment times the inverse square radius. -/
theorem abs_multiCentrePotential_sub_le (s : Finset X) (c : ℝ) (o x : X)
    (hs : ∀ p ∈ s, 2 * dist p o ≤ dist x o) :
    |multiCentrePotential s c x - (c + s.card / (2 * dist x o))| ≤
      (∑ p ∈ s, dist p o) / dist x o ^ 2 := by
  have hcard : (s.card : ℝ) / (2 * dist x o) = ∑ _p ∈ s, 1 / (2 * dist x o) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  rw [multiCentrePotential, add_sub_add_left_eq_sub, hcard, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have h := hs p hp
  have hd := abs_dist_sub_le o p x
  rw [dist_comm o x, dist_comm p x, dist_comm o p, abs_le] at hd
  have := dist_nonneg (x := p) (y := o)
  rcases (dist_nonneg (x := x) (y := o)).lt_or_eq with hxo | hxo
  · have hxp : 0 < dist x p := by linarith [dist_triangle x p o]
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith [hd.1, hd.2]
  · have hxp : dist x p = 0 := by
      linarith [dist_triangle_right x p o, dist_nonneg (x := x) (y := p)]
    simp [← hxo, hxp]

end Metric
