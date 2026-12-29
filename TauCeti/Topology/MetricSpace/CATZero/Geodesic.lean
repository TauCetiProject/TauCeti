/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero

/-!
# Geodesic segments in CAT(0) spaces

This file derives Busemann convexity from the CAT(0) comparison inequality
`TauCeti.IsGeodesicSegment.dist_sq_le`: for two geodesic segments and `t ∈ [0, 1]`, the distance
between their points at time `t` is at most the convex combination `(1 - t) d(x, x') + t d(y, y')`
of the distances between their endpoints. Consequently two geodesic segments with the same
endpoints are at distance `0` at each time `t ∈ [0, 1]`, so in a CAT(0) metric space they agree
on `[0, 1]`. For two geodesic lines, that is isometries `c, c' : ℝ → X`, Busemann convexity says
that `t ↦ d(c t, c' t)` is a convex function on `ℝ`.

## Main statements

* `TauCeti.IsGeodesicSegment.dist_le_of_isCATZeroSpace`: Busemann convexity, for `t ∈ [0, 1]`.
* `TauCeti.IsGeodesicSegment.dist_eq_zero_of_isCATZeroSpace`: two geodesic segments with the same
  endpoints are at distance `0` at each time `t ∈ [0, 1]`.
* `TauCeti.IsGeodesicSegment.eqOn_of_isCATZeroSpace`: two geodesic segments with the same
  endpoints in a CAT(0) metric space agree on `[0, 1]`.
* `Isometry.convexOn_dist_of_isCATZeroSpace`: the distance `t ↦ d(c t, c' t)` between two
  geodesic lines `c, c' : ℝ → X` is a convex function on `ℝ`.

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat
  Kernels and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003),
  357--390; Cor 2.5 and (2.6), p. 7 (page numbers of the author's preprint on his web page).
-/

public section

namespace TauCeti

open Set

variable {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X]

/-- Busemann convexity for two geodesic segments `γ` from `x` to `y` and `σ` from `x` to `y'`
with a common start: `dist (γ t) (σ t) ≤ t * dist y y'` for `t ∈ [0, 1]`. -/
private theorem IsGeodesicSegment.dist_le_mul_of_isCATZeroSpace {γ σ : ℝ → X} {x y y' : X}
    (hγ : IsGeodesicSegment γ x y) (hσ : IsGeodesicSegment σ x y') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ t) (σ t) ≤ t * dist y y' := by
  -- The comparison inequality at `γ t` along `σ` and at `y'` along `γ` combine to
  -- `d(γ t, σ t)² ≤ t² d(y, y')²`.
  have h1 := hσ.dist_sq_le (γ t) ht
  have h2 := hγ.dist_sq_le y' ht
  rw [dist_comm (γ t) x, hγ.dist_source_apply ht, dist_comm (γ t) y'] at h1
  rw [dist_comm y' x, dist_comm y' y] at h2
  have hsq : dist (γ t) (σ t) ^ 2 ≤ (t * dist y y') ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 ht.1
    nlinarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg) two_ne_zero).1 hsq

/-- **Busemann convexity of a CAT(0) space.** For geodesic segments `γ` from `x` to `y` and `σ`
from `x'` to `y'` and `t ∈ [0, 1]`, `d(γ t, σ t) ≤ (1 - t) d(x, x') + t d(y, y')`
(Sturm, Cor 2.5, (2.6), p. 7). -/
theorem IsGeodesicSegment.dist_le_of_isCATZeroSpace {γ σ : ℝ → X} {x y x' y' : X}
    (hγ : IsGeodesicSegment γ x y) (hσ : IsGeodesicSegment σ x' y') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ t) (σ t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  -- Compare both segments with a geodesic segment `ρ` from `x` to `y'`.
  obtain ⟨ρ, hρ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y'
  have h1 := hγ.dist_le_mul_of_isCATZeroSpace hρ ht
  have h2 := hρ.reverse.dist_le_mul_of_isCATZeroSpace hσ.reverse (Icc.one_sub_mem ht)
  simp only [sub_sub_cancel] at h2
  linarith [dist_triangle (γ t) (ρ t) (σ t)]

/-- Two geodesic segments with the same endpoints in a CAT(0) space are at distance `0` at each
time `t ∈ [0, 1]`. -/
theorem IsGeodesicSegment.dist_eq_zero_of_isCATZeroSpace {γ γ' : ℝ → X} {x y : X}
    (h : IsGeodesicSegment γ x y) (h' : IsGeodesicSegment γ' x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ t) (γ' t) = 0 :=
  le_antisymm (by simpa using h.dist_le_of_isCATZeroSpace h' ht) dist_nonneg

/-- **Uniqueness of geodesic segments in a CAT(0) space.** Two geodesic segments with the same
endpoints in a CAT(0) metric space agree on `[0, 1]`. -/
theorem IsGeodesicSegment.eqOn_of_isCATZeroSpace {X : Type*} [MetricSpace X] [IsCATZeroSpace X]
    {γ γ' : ℝ → X} {x y : X} (h : IsGeodesicSegment γ x y) (h' : IsGeodesicSegment γ' x y) :
    EqOn γ γ' (Icc 0 1) := fun _ ht ↦
  dist_eq_zero.1 (h.dist_eq_zero_of_isCATZeroSpace h' ht)

end TauCeti

open Set TauCeti

variable {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X]

/-- **The distance between two geodesic lines is convex.** In a CAT(0) space, for geodesic lines
`c, c' : ℝ → X` (isometries), the function `t ↦ d(c t, c' t)` is convex on `ℝ`. -/
theorem Isometry.convexOn_dist_of_isCATZeroSpace {c c' : ℝ → X} (hc : Isometry c)
    (hc' : Isometry c') : ConvexOn ℝ univ fun t ↦ dist (c t) (c' t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  -- Read from `x` to `y`, both lines are geodesic segments on `[0, 1]`; apply Busemann convexity
  -- at time `b`.
  have h := ((isGeodesicSegment_lineMap x y).comp_isometry hc).dist_le_of_isCATZeroSpace
    ((isGeodesicSegment_lineMap x y).comp_isometry hc') ⟨hb, by linarith⟩
  simpa only [Function.comp_apply, AffineMap.lineMap_apply_module, smul_eq_mul] using h
