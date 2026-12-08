/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero

/-!
# Flat rectangles in CAT(0) spaces

Let `γ` be a geodesic segment from `x` to `u` and `η` a geodesic segment from `y` to `v` in a
CAT(0) pseudometric space. Opposite sides of the quadrilateral `x u v y` are equal,
`d(x, y) = d(u, v) = δ` and `d(x, u) = d(y, v) = h`, and both diagonals satisfy Pythagoras's
relation, `d(x, v)² = d(y, u)² = δ² + h²`. Then the two segments span a flat Euclidean rectangle:
`d(γ s, η t)² = δ² + (s - t)² h²` for all `s, t ∈ [0, 1]`.

Under these hypotheses Reshetnyak's quadruple inequality
`TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le` is an equality for `(x, u, v, y)`. In a CAT(0)
space such an equality passes to the quadrilateral `(x, γ a, η c, y)` for all `a, c ∈ [0, 1]`;
this holds without the rectangle hypotheses and is stated separately.

## Main statements

* `TauCeti.IsGeodesicSegment.dist_sq_add_dist_sq_eq_of_dist_sq_add_dist_sq_eq`: if Reshetnyak's
  inequality is an equality for `(x, u, v, y)`, then it is an equality for `(x, γ a, η c, y)` for
  all `a, c ∈ [0, 1]`.
* `TauCeti.IsGeodesicSegment.dist_sq_eq_of_isCATZeroSpace`: the flat rectangle theorem,
  `d(γ s, η t)² = d(x, y)² + (s - t)² d(x, u)²` for `s, t ∈ [0, 1]`.

## References

* S. R. B. Poulsen, *A gentle introduction to CAT(0) spaces*, arXiv:2406.09883v2, Thm 3.4.6 (the
  same fact in the form with angles).
-/

public section

namespace TauCeti

open Set

variable {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X] {γ η : ℝ → X} {x y u v : X}

/-- **Equality in Reshetnyak's inequality passes to sub-quadrilaterals.** Let `γ` be a geodesic
segment from `x` to `u` and `η` one from `y` to `v` in a CAT(0) space. If Reshetnyak's inequality
is an equality for `(x, u, v, y)`, that is
`d(x, v)² + d(y, u)² = d(x, y)² + d(u, v)² + 2 d(x, u) d(y, v)`, then for `a, c ∈ [0, 1]`,
`d(x, η c)² + d(γ a, y)² = d(x, y)² + d(γ a, η c)² + 2 a c d(x, u) d(y, v)`. -/
theorem IsGeodesicSegment.dist_sq_add_dist_sq_eq_of_dist_sq_add_dist_sq_eq
    (hγ : IsGeodesicSegment γ x u) (hη : IsGeodesicSegment η y v)
    (h : dist x v ^ 2 + dist y u ^ 2 = dist x y ^ 2 + dist u v ^ 2 + 2 * dist x u * dist y v)
    {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    dist x (η c) ^ 2 + dist (γ a) y ^ 2 =
      dist x y ^ 2 + dist (γ a) (η c) ^ 2 + 2 * a * c * dist x u * dist y v := by
  -- Split the quadrilateral `(x, u, v, y)` at `γ a` and `η c` into four quadrilaterals.
  -- Reshetnyak's inequality bounds the defect of each of them, the four defects add up to the
  -- defect `2 d(x, u) d(y, v)` of `(x, u, v, y)`, and so do the four bounds.
  have h1 := IsCATZeroSpace.dist_sq_add_dist_sq_le x (γ a) (η c) y
  have h2 := IsCATZeroSpace.dist_sq_add_dist_sq_le (γ a) u (η c) y
  have h3 := IsCATZeroSpace.dist_sq_add_dist_sq_le x (γ a) v (η c)
  have h4 := IsCATZeroSpace.dist_sq_add_dist_sq_le (γ a) u v (η c)
  rw [dist_comm y x, dist_comm (η c) y, hγ.dist_source_apply ha, hη.dist_source_apply hc] at h1
  rw [dist_comm u y, dist_comm y (γ a), dist_comm (η c) y, hγ.dist_apply_target ha,
    hη.dist_source_apply hc] at h2
  rw [dist_comm (η c) x, dist_comm v (η c), hγ.dist_source_apply ha,
    hη.dist_apply_target hc] at h3
  rw [dist_comm (η c) (γ a), dist_comm v (η c), hγ.dist_apply_target ha,
    hη.dist_apply_target hc] at h4
  apply le_antisymm <;> linarith

omit [IsCATZeroSpace X] in
/-- If opposite sides of `(x, u, v, y)` are equal and both diagonals satisfy Pythagoras's relation,
then Reshetnyak's inequality is an equality for `(x, u, v, y)`. -/
private theorem dist_sq_add_dist_sq_eq_of_dist_eq_of_dist_sq_eq (hxy : dist x y = dist u v)
    (hxu : dist x u = dist y v) (hxv : dist x v ^ 2 = dist x y ^ 2 + dist x u ^ 2)
    (hyu : dist y u ^ 2 = dist x y ^ 2 + dist x u ^ 2) :
    dist x v ^ 2 + dist y u ^ 2 = dist x y ^ 2 + dist u v ^ 2 + 2 * dist x u * dist y v := by
  rw [hxv, hyu, ← hxy, ← hxu]
  ring

/-- Let `γ` be a geodesic segment from `x` to `u` and `η` one from `y` to `v` in a CAT(0) space,
with `d(x, y) = d(u, v)`, `d(x, u) = d(y, v)` and `d(x, v)² = d(y, u)² = d(x, y)² + d(x, u)²`.
Then `d(γ a, y)² = d(x, η a)² = d(x, y)² + a² d(x, u)²` for `a ∈ [0, 1]`. -/
private theorem IsGeodesicSegment.dist_sq_apply_eq_and_dist_sq_apply_eq_of_isCATZeroSpace
    (hγ : IsGeodesicSegment γ x u) (hη : IsGeodesicSegment η y v)
    (hxy : dist x y = dist u v) (hxu : dist x u = dist y v)
    (hxv : dist x v ^ 2 = dist x y ^ 2 + dist x u ^ 2)
    (hyu : dist y u ^ 2 = dist x y ^ 2 + dist x u ^ 2) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    dist (γ a) y ^ 2 = dist x y ^ 2 + a ^ 2 * dist x u ^ 2 ∧
      dist x (η a) ^ 2 = dist x y ^ 2 + a ^ 2 * dist x u ^ 2 := by
  have hk := hγ.dist_sq_add_dist_sq_eq_of_dist_sq_add_dist_sq_eq hη
    (dist_sq_add_dist_sq_eq_of_dist_eq_of_dist_sq_eq hxy hxu hxv hyu) ha ha
  -- Reshetnyak's inequality for `(γ a, η a, y, x)` and `hk` give `d(γ a, η a) = d(x, y)`.
  have hR := IsCATZeroSpace.dist_sq_add_dist_sq_le (γ a) (η a) y x
  rw [dist_comm (η a) x, dist_comm (η a) y, dist_comm y x, hη.dist_source_apply ha,
    hγ.dist_source_apply ha] at hR
  rw [← hxu] at hk hR
  have hd : dist (γ a) (η a) = dist x y := by
    have h0 : (dist (γ a) (η a) - dist x y) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  rw [hd] at hk
  -- The comparison inequality bounds each of the two squared distances from above.
  have hγy := hγ.dist_sq_le y ha
  have hηx := hη.dist_sq_le x ha
  rw [dist_comm y (γ a), dist_comm y x, hyu] at hγy
  rw [hxv, ← hxu] at hηx
  constructor <;> linarith

/-- **Flat rectangles in a CAT(0) space.** Let `γ` be a geodesic segment from `x` to `u` and `η`
one from `y` to `v`. If opposite sides are equal, `d(x, y) = d(u, v)` and `d(x, u) = d(y, v)`,
and both diagonals satisfy Pythagoras's relation, `d(x, v)² = d(y, u)² = d(x, y)² + d(x, u)²`,
then `d(γ s, η t)² = d(x, y)² + (s - t)² d(x, u)²` for all `s, t ∈ [0, 1]`. -/
theorem IsGeodesicSegment.dist_sq_eq_of_isCATZeroSpace (hγ : IsGeodesicSegment γ x u)
    (hη : IsGeodesicSegment η y v) (hxy : dist x y = dist u v) (hxu : dist x u = dist y v)
    (hxv : dist x v ^ 2 = dist x y ^ 2 + dist x u ^ 2)
    (hyu : dist y u ^ 2 = dist x y ^ 2 + dist x u ^ 2) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ s) (η t) ^ 2 = dist x y ^ 2 + (s - t) ^ 2 * dist x u ^ 2 := by
  have hk := hγ.dist_sq_add_dist_sq_eq_of_dist_sq_add_dist_sq_eq hη
    (dist_sq_add_dist_sq_eq_of_dist_eq_of_dist_sq_eq hxy hxu hxv hyu) hs ht
  have hγs :=
    (hγ.dist_sq_apply_eq_and_dist_sq_apply_eq_of_isCATZeroSpace hη hxy hxu hxv hyu hs).1
  have hηt :=
    (hγ.dist_sq_apply_eq_and_dist_sq_apply_eq_of_isCATZeroSpace hη hxy hxu hxv hyu ht).2
  rw [← hxu] at hk
  linarith

end TauCeti
