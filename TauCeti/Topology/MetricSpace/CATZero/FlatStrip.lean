/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.BddAbove
public import TauCeti.Topology.MetricSpace.CATZero.Projection

/-!
# The flat strip theorem

A geodesic line of a pseudometric space `X` is an isometry `c : ℝ → X`. In a CAT(0) space, let
`c, c'` be two geodesic lines whose distance `t ↦ d(c t, c' t)` is bounded. This file proves the
distance form of the flat strip theorem: after a shift `a` of the parameter of `c'` there is a width
`D ≥ 0` with

`d(c s, c' (t + a))² = D² + (s - t)²` for all `s, t`,

which are the distances between the points `(s, 0)` and `(t, D)` of the plane. In particular the
two lines are parallel lines of a Euclidean plane as far as their mutual distances go.

The classical theorem, for a CAT(0) metric space, says more: the convex hull of the two lines is
isometric to a flat strip `ℝ × [0, D]` (Bridson–Haefliger, Theorem II.2.13; Poulsen, Thm 3.4.7,
which states it with `D > 0`). That isometry is not formalised here.

The distance between two geodesic lines is a convex function of the parameter
(`Isometry.convexOn_dist_of_isCATZeroSpace`), and a convex function on `ℝ` bounded above is
constant, so lines at bounded distance are equidistant
(`Isometry.dist_eq_dist_of_bddAbove_of_isCATZeroSpace`).
Shifting the parameter of `c'` to minimize that distance makes `c t` a nearest point of `c` to
`c' (t + a)`, and the Pythagoras inequality for nearest points on a geodesic line
(`Isometry.dist_sq_add_sq_le_of_isMinOn`) bounds `d(c s, c' (t + a))²` below by `D² + (s - t)²`.
Reshetnyak's quadruple inequality `TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le` for the
quadrilateral `(c s, c t, c' (t + a), c' (s + a))` gives the matching upper bound for the sum of the
two diagonals. No angles are used.

## Main statements

* `Isometry.dist_eq_dist_of_bddAbove_of_isCATZeroSpace`: two geodesic lines at bounded distance
  in a CAT(0) space are at constant distance.
* `Isometry.exists_dist_sq_eq_of_bddAbove_of_isCATZeroSpace`: the flat strip theorem, in its
  distance form.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer, 1999, Chapter II.2, Theorem 2.13.
* S. R. B. Poulsen, *A gentle introduction to CAT(0) spaces*, arXiv:2406.09883v2, Thm 3.4.7.
-/

public section

open Set Filter TauCeti

variable {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X] {c c' : ℝ → X}

/-- **Geodesic lines at bounded distance are equidistant.** In a CAT(0) space, if two geodesic
lines `c, c' : ℝ → X` have `t ↦ d(c t, c' t)` bounded above, then this distance is constant. -/
theorem Isometry.dist_eq_dist_of_bddAbove_of_isCATZeroSpace (hc : Isometry c)
    (hc' : Isometry c') (hb : BddAbove (range fun t ↦ dist (c t) (c' t))) (s t : ℝ) :
    dist (c s) (c' s) = dist (c t) (c' t) :=
  (hc.convexOn_dist_of_isCATZeroSpace hc').eq_of_bddAbove hb s t

/-- Two geodesic lines at bounded distance in a CAT(0) space stay at bounded distance after a
shift of the parameter of one of them, so `d(c s, c' (s + a)) = d(c 0, c' a)` for all `s`. -/
private theorem Isometry.dist_apply_add_eq_of_bddAbove_of_isCATZeroSpace (hc : Isometry c)
    (hc' : Isometry c') (hb : BddAbove (range fun t ↦ dist (c t) (c' t))) (a s : ℝ) :
    dist (c s) (c' (s + a)) = dist (c 0) (c' a) := by
  have hca : Isometry fun t ↦ c' (t + a) := hc'.comp (IsometryEquiv.addRight a).isometry
  obtain ⟨B, hB⟩ := hb
  -- The shifted line `c' (· + a)` stays within `|a|` of `c'`.
  have hba : BddAbove (range fun t ↦ dist (c t) (c' (t + a))) := by
    refine ⟨B + |a|, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hct : dist (c' t) (c' (t + a)) = |a| := by
      rw [hc'.dist_eq, Real.dist_eq, sub_add_cancel_left, abs_neg]
    linarith [hB (mem_range_self t), dist_triangle (c t) (c' t) (c' (t + a))]
  simpa using hc.dist_eq_dist_of_bddAbove_of_isCATZeroSpace hca hba s 0

/-- **The flat strip theorem, distance form.** In a CAT(0) space, let `c, c' : ℝ → X` be geodesic
lines (isometries) with `t ↦ d(c t, c' t)` bounded above. Then there are a shift `a` and a width
`D ≥ 0` with `d(c s, c' (t + a))² = D² + (s - t)²` for all `s, t`: the points of the two lines are
at the distances of the points `(s, 0)` and `(t, D)` of the Euclidean plane. The width may be `0`,
for instance when `c' = c`. For a CAT(0) metric space, Bridson–Haefliger, Theorem II.2.13, states
that the convex hull of the two lines is isometric to a flat strip `ℝ × [0, D]`, and Poulsen,
Thm 3.4.7, states the same with `D > 0`; that isometry is not formalised here. -/
theorem Isometry.exists_dist_sq_eq_of_bddAbove_of_isCATZeroSpace (hc : Isometry c)
    (hc' : Isometry c') (hb : BddAbove (range fun t ↦ dist (c t) (c' t))) :
    ∃ a D, 0 ≤ D ∧ ∀ s t, dist (c s) (c' (t + a)) ^ 2 = D ^ 2 + (s - t) ^ 2 := by
  -- `Δ a = d(c 0, c' a)` is the constant distance between `c` and `c' (· + a)`.
  set Δ : ℝ → ℝ := fun a ↦ dist (c 0) (c' a)
  have hshift (u t : ℝ) : dist (c u) (c' t) = Δ (t - u) := by
    have h := hc.dist_apply_add_eq_of_bddAbove_of_isCATZeroSpace hc' hb (t - u) u
    rwa [add_sub_cancel] at h
  -- `Δ` is continuous and `Δ a ≥ |a| - Δ 0`, so it attains its minimum at some `a₀`.
  have hlim : Tendsto Δ (cocompact ℝ) atTop := by
    refine tendsto_atTop_mono (fun a ↦ ?_)
      (tendsto_atTop_add_const_right _ (-Δ 0) (tendsto_dist_left_cocompact_atTop (0 : ℝ)))
    have h0a : dist (c' 0) (c' a) = dist 0 a := hc'.dist_eq 0 a
    linarith [dist_triangle (c' 0) (c 0) (c' a), dist_comm (c' 0) (c 0)]
  obtain ⟨a₀, ha₀⟩ := (continuous_const.dist hc'.continuous).exists_forall_le hlim
  refine ⟨a₀, Δ a₀, dist_nonneg, fun s t ↦ ?_⟩
  have hD (t : ℝ) : dist (c t) (c' (t + a₀)) = Δ a₀ := by
    rw [hshift, add_sub_cancel_left]
  -- `c t` is a nearest point of `c` to `c' (t + a₀)`, so the Pythagoras inequality applies.
  have hpy (s t : ℝ) : Δ a₀ ^ 2 + (s - t) ^ 2 ≤ dist (c s) (c' (t + a₀)) ^ 2 := by
    have hmin : IsMinOn (dist (c' (t + a₀))) (range c) (c t) := by
      rw [isMinOn_iff]
      rintro _ ⟨u, rfl⟩
      rw [dist_comm, dist_comm _ (c u), hD, hshift]
      exact ha₀ _
    have h := hc.dist_sq_add_sq_le_of_isMinOn hmin s
    rwa [dist_comm _ (c t), hD, dist_comm] at h
  -- Reshetnyak's inequality for `(c s, c t, c' (t + a₀), c' (s + a₀))` bounds the sum of the two
  -- squared diagonals by `2 Δ(a₀)² + 2 (s - t)²`, so both Pythagoras inequalities are equalities.
  have h := IsCATZeroSpace.dist_sq_add_dist_sq_le (c s) (c t) (c' (t + a₀)) (c' (s + a₀))
  -- The four sides of the quadrilateral.
  have h₁₂ : dist (c s) (c t) = |s - t| := by
    rw [hc.dist_eq, Real.dist_eq]
  have h₂₃ : dist (c t) (c' (t + a₀)) = Δ a₀ := hD t
  have h₃₄ : dist (c' (t + a₀)) (c' (s + a₀)) = |s - t| := by
    rw [hc'.dist_eq, Real.dist_eq, abs_sub_comm, add_sub_add_right_eq_sub]
  have h₄₁ : dist (c' (s + a₀)) (c s) = Δ a₀ := (dist_comm _ _).trans (hD s)
  rw [h₁₂, h₂₃, h₃₄, h₄₁] at h
  nlinarith [hpy s t, hpy t s, abs_mul_abs_self (s - t)]
