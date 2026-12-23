/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs

/-!
# Rounding the distances of a metric space up

Rounding every distance of a metric space up to a multiple of a mesh `h > 0` gives a metric,
`MetricSpace.roundUp`, because the ceiling is monotone and subadditive. It increases each distance
by less than `h`. So a finite metric space is approximated by metric spaces on the same points whose
distances are multiples of `h`, for instance rational numbers when `h` is rational.

Rounding to the nearest multiple does not work: it can break the triangle inequality.
-/

public section

namespace MetricSpace

variable {X : Type*}

/-- The metric that rounds every distance of `m` up to a multiple of the mesh `h > 0`. Distinct
points are then at distance at least `h` (`MetricSpace.le_dist_roundUp`). -/
@[instance_reducible]
noncomputable def roundUp (m : MetricSpace X) {h : ℝ} (hh : 0 < h) : MetricSpace X where
  dist x y := h * ⌈dist x y / h⌉
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    have hsub : ⌈dist x z / h⌉ ≤ ⌈dist x y / h⌉ + ⌈dist y z / h⌉ :=
      (Int.ceil_mono (by rw [← add_div]; gcongr; exact dist_triangle x y z)).trans
        (Int.ceil_add_le _ _)
    rw [← mul_add]
    gcongr
    exact_mod_cast hsub
  eq_of_dist_eq_zero {x y} hxy := by
    have hle : dist x y / h ≤ 0 := by
      simpa [(mul_eq_zero_iff_left hh.ne').1 hxy] using Int.le_ceil (dist x y / h)
    exact dist_le_zero.1 (by simpa using (div_le_iff₀ hh).1 hle)

variable (m : MetricSpace X) {h : ℝ} (hh : 0 < h) (x y : X)

/-- The rounded distance is `h` times the ceiling of the original distance divided by `h`. -/
@[simp]
theorem dist_roundUp : (m.roundUp hh).dist x y = h * ⌈m.dist x y / h⌉ :=
  (rfl)

/-- Rounding up does not decrease distances. -/
theorem dist_le_dist_roundUp : m.dist x y ≤ (m.roundUp hh).dist x y := by
  rw [dist_roundUp, ← div_le_iff₀' hh]
  exact Int.le_ceil _

/-- Rounding up to a multiple of `h` increases each distance by less than `h`. -/
theorem dist_roundUp_lt_add : (m.roundUp hh).dist x y < m.dist x y + h := by
  rw [dist_roundUp, ← lt_div_iff₀' hh, add_div, div_self hh.ne']
  exact Int.ceil_lt_add_one _

/-- Distinct points are at rounded distance at least `h`. -/
theorem le_dist_roundUp {x y : X} (hxy : x ≠ y) : h ≤ (m.roundUp hh).dist x y := by
  rw [dist_roundUp]
  refine le_mul_of_one_le_right hh.le ?_
  exact_mod_cast Int.one_le_ceil_iff.2 (div_pos (dist_pos.2 hxy) hh)

end MetricSpace
