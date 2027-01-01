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

public section

namespace Finset

variable {X : Type*}

section Dist

variable [Dist X]

/-- The Gibbons–Hawking potential with constant term `c` and centres `s`.
Geometrically it is used away from the centres. Division by zero gives zero in Lean. -/
noncomputable def multiCenterPotential (s : Finset X) (c : ℝ) (x : X) : ℝ :=
  c + ∑ p ∈ s, 1 / (2 * dist x p)

/-- The potential is the background constant plus the sum of the pole terms. -/
theorem multiCenterPotential_def (s : Finset X) (c : ℝ) (x : X) :
    s.multiCenterPotential c x = c + ∑ p ∈ s, 1 / (2 * dist x p) := (rfl)

/-- Without centres only the background constant remains. -/
@[simp] theorem multiCenterPotential_empty (c : ℝ) (x : X) :
    (∅ : Finset X).multiCenterPotential c x = c := by
  simp [multiCenterPotential_def]

/-- A single centre gives the potential of the Taub–NUT model. -/
@[simp] theorem multiCenterPotential_singleton (p : X) (c : ℝ) (x : X) :
    ({p} : Finset X).multiCenterPotential c x = c + 1 / (2 * dist x p) := by
  simp [multiCenterPotential_def]

/-- Isolate the singular term at a new centre from the remaining potential. -/
theorem multiCenterPotential_insert [DecidableEq X] (s : Finset X) {p : X} (hp : p ∉ s)
    (c : ℝ) (x : X) :
    (insert p s).multiCenterPotential c x = 1 / (2 * dist x p) + s.multiCenterPotential c x := by
  rw [multiCenterPotential_def, sum_insert hp, add_left_comm, multiCenterPotential_def]

end Dist

variable [PseudoMetricSpace X]

/-- The background constant bounds the potential from below, even at a centre. -/
theorem le_multiCenterPotential (s : Finset X) (c : ℝ) (x : X) :
    c ≤ s.multiCenterPotential c x := by
  rw [multiCenterPotential_def]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦
    div_nonneg zero_le_one (mul_nonneg zero_le_two dist_nonneg))

/-- Outside the ball containing the centres, each pole contributes at least
one quarter of the reciprocal radius, provided the evaluation point avoids the poles. -/
theorem add_card_div_le_multiCenterPotential (s : Finset X) (c : ℝ) (o x : X)
    (hs : ∀ p ∈ s, dist p o ≤ dist x o) (hx : ∀ p ∈ s, 0 < dist x p) :
    c + s.card / (4 * dist x o) ≤ s.multiCenterPotential c x := by
  rw [multiCenterPotential_def]
  apply add_le_add_right
  calc
    _ = ∑ _p ∈ s, 1 / (4 * dist x o) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun p hp ↦
      one_div_le_one_div_of_le (mul_pos two_pos (hx p hp))
        (by linarith [dist_triangle_right x p o, hs p hp])

/-- Beyond twice the radius of the centres, the error in replacing all poles by
one pole at `o` is bounded by the first radial moment times the inverse square radius. -/
theorem abs_multiCenterPotential_sub_le (s : Finset X) (c : ℝ) (o x : X)
    (hs : ∀ p ∈ s, 2 * dist p o ≤ dist x o) :
    |s.multiCenterPotential c x - (c + s.card / (2 * dist x o))| ≤
      (∑ p ∈ s, dist p o) / dist x o ^ 2 := by
  have hcard : (s.card : ℝ) / (2 * dist x o) = ∑ _p ∈ s, 1 / (2 * dist x o) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  rw [multiCenterPotential_def, add_sub_add_left_eq_sub, hcard, ← Finset.sum_sub_distrib,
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

end Finset
