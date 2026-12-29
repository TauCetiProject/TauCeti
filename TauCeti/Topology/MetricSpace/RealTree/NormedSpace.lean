/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# The real normed spaces that are real trees

A real normed space is a real tree if and only if its dimension is at most `1`. The same holds for
the four-point condition, so a real tree contains no isometric copy of a normed plane, whatever its
norm.

In a strictly convex space, such as a Euclidean space, any two points `a, b` are joined by a unique
isometry from `[0, d(a, b)]`. If its dimension is at least `2`, such a space thus satisfies the
condition `TauCeti.IsRealTree.existsUnique_isometry` in the definition of a real tree, and fails the
condition `TauCeti.IsRealTree.range_eq_of_injective` on injective paths: uniqueness of segments does
not characterize real trees among geodesic spaces.

## Main results

* `TauCeti.FourPointCondition.eq_or_eq_neg_of_norm_eq`: in a real normed space with the four-point
  condition, two vectors of the same norm are equal or opposite.
* `TauCeti.fourPointCondition_iff_rank_le_one` and `TauCeti.isRealTree_iff_rank_le_one`: a real
  normed space satisfies the four-point condition, or is a real tree, if and only if its dimension
  is at most `1`.
* `TauCeti.existsUnique_isometry_of_strictConvexSpace`: in a strictly convex real normed space,
  or an affine space over it, any two points `a, b` are joined by a unique isometry from
  `[0, d(a, b)]`.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space with the four-point condition, two vectors of the same norm are equal or
opposite. -/
theorem FourPointCondition.eq_or_eq_neg_of_norm_eq (h : FourPointCondition E) {x y : E}
    (hxy : ‖x‖ = ‖y‖) : x = y ∨ x = -y := by
  have h2 (w : E) : ‖w + w‖ = 2 * ‖w‖ := by rw [← two_smul ℝ w, norm_smul, Real.norm_two]
  -- the condition at `u, -u, v, -v`
  have key (u v : E) : ‖u‖ + ‖v‖ ≤ max ‖u - v‖ ‖u + v‖ := by
    have h4 := h.dist_add_dist_le_max u (-u) v (-v)
    have hneg : ‖-u - v‖ = ‖u + v‖ := by rw [← neg_add', norm_neg]
    simp only [dist_eq_norm, sub_neg_eq_add, h2, norm_neg_add, hneg] at h4
    grind
  -- at `x, y` it says that `x - y` or `x + y` has norm at least `2 ‖x‖`, at `x - y, x + y` that the
  -- other one is `0`
  have h₁ := key x y
  have h₂ := key (x - y) (x + y)
  have h2x : ‖(x - y) + (x + y)‖ = 2 * ‖x‖ := by rw [sub_add_add_cancel, h2]
  have h2y : ‖(x - y) - (x + y)‖ = 2 * ‖y‖ := by
    rw [show (x - y) - (x + y) = -(y + y) by abel, norm_neg, h2]
  rw [h2x, h2y] at h₂
  rw [← sub_eq_zero, ← norm_le_zero_iff, eq_neg_iff_add_eq_zero, ← norm_le_zero_iff (a := x + y)]
  grind

/-- **A real normed space satisfies the four-point condition if and only if its dimension is at
most `1`.** -/
theorem fourPointCondition_iff_rank_le_one : FourPointCondition E ↔ Module.rank ℝ E ≤ 1 := by
  rw [rank_le_one_iff]
  constructor
  · intro h
    rcases subsingleton_or_nontrivial E with _ | _
    · exact ⟨0, fun v ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
      refine ⟨e, fun v ↦ ?_⟩
      rcases h.eq_or_eq_neg_of_norm_eq (x := ‖v‖ • e) (y := v) (by simp [norm_smul, he])
        with hv | hv
      · exact ⟨‖v‖, hv⟩
      · exact ⟨-‖v‖, by rw [neg_smul, hv, neg_neg]⟩
  · rintro ⟨e, he⟩
    choose r hr using he
    refine fourPointCondition_real.of_isometry (f := fun v ↦ r v * ‖e‖) (.of_dist_eq fun v w ↦ ?_)
    calc dist (r v * ‖e‖) (r w * ‖e‖) = ‖r v - r w‖ * ‖e‖ := by
          rw [dist_mul_right₀, norm_norm, dist_eq_norm]
      _ = ‖r v • e - r w • e‖ := by rw [← sub_smul, norm_smul]
      _ = dist v w := by rw [hr, hr, dist_eq_norm]

/-- **A real normed space is a real tree if and only if its dimension is at most `1`.** -/
theorem isRealTree_iff_rank_le_one : IsRealTree E ↔ Module.rank ℝ E ≤ 1 :=
  isRealTree_iff_fourPointCondition.trans fourPointCondition_iff_rank_le_one

/-- In a strictly convex real normed space, or an affine space over it, any two points `a, b` are
joined by a unique isometry from `[0, d(a, b)]`. This is the condition
`TauCeti.IsRealTree.existsUnique_isometry` in the definition of a real tree. -/
theorem existsUnique_isometry_of_strictConvexSpace {P : Type*} [StrictConvexSpace ℝ E]
    [MetricSpace P] [NormedAddTorsor E P] (a b : P) :
    ∃! f : Icc (0 : ℝ) (dist a b) → P, Isometry f ∧ f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a ∧
      f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b := by
  have : IsGeodesicSpace P := .of_normedAddTorsor (V := E)
  refine InjOn.existsUnique_isometry_of_treeSegment fun x hx y hy hxy ↦ ?_
  rw [mem_treeSegment, dist_add_dist_eq_iff (V := E)] at hx hy
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hy
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [dist_left_lineMap, dist_left_lineMap, Real.norm_of_nonneg hr.1, Real.norm_of_nonneg hs.1,
      mul_left_inj' (dist_ne_zero.2 hab)] at hxy
    rw [hxy]

end TauCeti
