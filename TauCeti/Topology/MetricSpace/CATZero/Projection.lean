/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero.Geodesic
public import TauCeti.Topology.MetricSpace.Length.Minimizer

/-!
# Nearest points on convex sets of CAT(0) spaces

Let `C` be a geodesically convex set of a CAT(0) space and `y` a point. A point `p ∈ C` is a
*nearest point* of `C` to `y` when `d(y, p) ≤ d(y, q)` for every `q ∈ C`, written
`IsMinOn (dist y) C p`. This file is the metric form of the projection theorem for closed convex
sets of Hilbert spaces (`exists_norm_eq_iInf_of_complete_convex`,
`norm_eq_iInf_iff_real_inner_le_zero`): nearest points satisfy the Pythagoras inequality, they
exist on complete sets, they are unique in a metric space, and they move by at most the distance
between the points projected. None of these statements needs local compactness.

The CN inequality says that `z ↦ d(y, z)²` is midpoint `1`-strongly convex, so the results on
minimizers of midpoint strongly convex functions in
`TauCeti.Topology.MetricSpace.Length.Minimizer` apply to it.

## Main results

* `IsMinOn.dist_sq_add_dist_sq_le`: the Pythagoras inequality `d(y, p)² + d(p, q)² ≤ d(y, q)²` for
  a nearest point `p ∈ C` to `y` and every `q ∈ C`.
* `TauCeti.isMinOn_dist_iff_forall_dist_sq_add_dist_sq_le`: a point of `C` is a nearest point to
  `y` exactly when it satisfies the Pythagoras inequality against every point of `C`.
* `IsMinOn.dist_le_dist_of_isMinOn`: nearest points `p, p'` to `y, y'` satisfy
  `d(p, p') ≤ d(y, y')`.
* `Isometry.dist_sq_add_sq_le_of_isMinOn`: the Pythagoras inequality
  `d(y, c t)² + (s - t)² ≤ d(y, c s)²` for a nearest point `c t` to `y` on a geodesic line `c`,
  in a pseudometric space, where the range of `c` need not be geodesically convex.
* `TauCeti.exists_isMinOn_dist`: a nonempty complete geodesically convex set has a nearest point
  to every point.
* `TauCeti.existsUnique_isMinOn_dist`: in a CAT(0) metric space this nearest point is unique.

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat Kernels
  and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003), 357--390;
  Prop 2.6, p. 8 (page numbers of the author's preprint on his web page).
-/

public section

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X] {C : Set X} {y y' p p' q : X}

namespace TauCeti

/-- The CN inequality, read as midpoint `1`-strong convexity of `z ↦ d(y, z)²` in the form taken
by the results of `TauCeti.Topology.MetricSpace.Length.Minimizer`. -/
private theorem dist_sq_le_of_dist_eq_half_left (y : X) {q q' m : X}
    (h₁ : dist q m = dist q q' / 2) (h₂ : dist m q' = dist q q' / 2) :
    dist y m ^ 2 ≤ dist y q ^ 2 / 2 + dist y q' ^ 2 / 2 - 1 / 4 * dist q q' ^ 2 := by
  linarith [IsCATZeroSpace.dist_sq_le_of_dist_eq_half h₁ h₂ y]

end TauCeti

open Set TauCeti

/-- **The Pythagoras inequality for nearest points.** Let `C` be a geodesically convex set of a
CAT(0) space and `p ∈ C` a nearest point of `C` to `y`. Then `d(y, p)² + d(p, q)² ≤ d(y, q)²` for
every `q ∈ C` (Sturm, Prop 2.6 (ii)). No completeness is assumed. -/
theorem IsMinOn.dist_sq_add_dist_sq_le (hp : IsMinOn (dist y) C p)
    (hconv : IsGeodesicallyConvexSet C) (hpC : p ∈ C) (hq : q ∈ C) :
    dist y p ^ 2 + dist p q ^ 2 ≤ dist y q ^ 2 := by
  have hp₂ : IsMinOn (fun z ↦ dist y z ^ 2) C p :=
    isMinOn_iff.2 fun z hz ↦ pow_le_pow_left₀ dist_nonneg (isMinOn_iff.1 hp z hz) 2
  have h := hp₂.add_mul_dist_sq_le (c := 1) hconv
    (fun _ _ _ _ _ _ h₁ h₂ ↦ dist_sq_le_of_dist_eq_half_left y h₁ h₂) hpC hq
  rwa [one_mul, dist_comm q p] at h

/-- **Nearest points move by at most the distance between the points projected.** Let `C` be a
geodesically convex set of a CAT(0) space. If `p ∈ C` is a nearest point of `C` to `y` and
`p' ∈ C` one to `y'`, then `d(p, p') ≤ d(y, y')` (Sturm, Prop 2.6 (iii)). No completeness is
assumed. -/
theorem IsMinOn.dist_le_dist_of_isMinOn (hp : IsMinOn (dist y) C p)
    (hp' : IsMinOn (dist y') C p') (hconv : IsGeodesicallyConvexSet C) (hpC : p ∈ C)
    (hp'C : p' ∈ C) : dist p p' ≤ dist y y' := by
  -- The Pythagoras inequalities at `p` and `p'` give
  -- `2 d(p, p')² ≤ d(y, p')² + d(y', p)² - d(y, p)² - d(y', p')²`, and Reshetnyak's inequality
  -- for `(y, y', p', p)` bounds the right side by `2 d(y, y') d(p, p')`.
  have h₁ := hp.dist_sq_add_dist_sq_le hconv hpC hp'C
  have h₂ := hp'.dist_sq_add_dist_sq_le hconv hp'C hpC
  have h₃ := IsCATZeroSpace.dist_sq_add_dist_sq_le y y' p' p
  rw [dist_comm p' p] at h₂ h₃
  rw [dist_comm p y] at h₃
  nlinarith [dist_nonneg (x := p) (y := p'), dist_nonneg (x := y) (y := y')]

/-- **The Pythagoras inequality for nearest points of a geodesic line.** Let `c : ℝ → X` be a
geodesic line (an isometry) in a CAT(0) space and `c t` a nearest point of its range to `y`. Then
`d(y, c t)² + (s - t)² ≤ d(y, c s)²` for every `s`. The space may be pseudometric, so the range
of `c` need not be geodesically convex. -/
theorem Isometry.dist_sq_add_sq_le_of_isMinOn {c : ℝ → X} (hc : Isometry c) {t : ℝ}
    (hmin : IsMinOn (dist y) (range c) (c t)) (s : ℝ) :
    dist y (c t) ^ 2 + (s - t) ^ 2 ≤ dist y (c s) ^ 2 := by
  -- By Busemann convexity the points at distance `0` from the line form a geodesically convex
  -- set, and `c t` is a nearest point of it to `y`.
  let C := {z | ∃ u, dist z (c u) = 0}
  have hconv : IsGeodesicallyConvexSet C := by
    rw [isGeodesicallyConvexSet_def]
    rintro x ⟨a, ha⟩ x' ⟨b, hb⟩ γ hγ τ hτ
    refine ⟨AffineMap.lineMap a b τ, le_antisymm ?_ dist_nonneg⟩
    simpa [ha, hb] using
      hγ.dist_le_of_isCATZeroSpace ((isGeodesicSegment_lineMap a b).comp_isometry hc) hτ
  have hmem (u : ℝ) : c u ∈ C := ⟨u, dist_self _⟩
  have hminC : IsMinOn (dist y) C (c t) := isMinOn_iff.2 fun z ⟨u, hu⟩ ↦ by
    rw [dist_congr_left hu]
    exact isMinOn_iff.1 hmin _ (mem_range_self u)
  have h := hminC.dist_sq_add_dist_sq_le hconv (hmem t) (hmem s)
  rw [hc.dist_eq, Real.dist_eq, sq_abs] at h
  linarith [sub_sq_comm t s]

namespace TauCeti

/-- **Nearest points are characterized by the Pythagoras inequality.** In a CAT(0) space, a point
`p` of a geodesically convex set `C` is a nearest point of `C` to `y` if and only if
`d(y, p)² + d(p, q)² ≤ d(y, q)²` for every `q ∈ C`. -/
theorem isMinOn_dist_iff_forall_dist_sq_add_dist_sq_le (hconv : IsGeodesicallyConvexSet C)
    (hpC : p ∈ C) :
    IsMinOn (dist y) C p ↔ ∀ q ∈ C, dist y p ^ 2 + dist p q ^ 2 ≤ dist y q ^ 2 := by
  refine ⟨fun hp q hq ↦ hp.dist_sq_add_dist_sq_le hconv hpC hq, fun h ↦ ?_⟩
  refine isMinOn_iff.2 fun q hq ↦ (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  linarith [h q hq, sq_nonneg (dist p q)]

/-- **Existence of nearest points** (Sturm, Prop 2.6 (i)). In a CAT(0) space, a nonempty
complete geodesically convex set `C` has a nearest point to every point `y`. The space itself
need not be complete or proper. -/
theorem exists_isMinOn_dist (hC : IsComplete C) (hne : C.Nonempty)
    (hconv : IsGeodesicallyConvexSet C) (y : X) : ∃ p ∈ C, IsMinOn (dist y) C p := by
  have hG : LowerSemicontinuousOn (fun z ↦ dist y z ^ 2) C :=
    ((continuous_const.dist continuous_id).pow 2).lowerSemicontinuous.lowerSemicontinuousOn C
  obtain ⟨p, hpC, hp⟩ := exists_isMinOn_of_midpoint hC hne hconv hG one_pos
    fun _ _ _ _ _ _ h₁ h₂ ↦ dist_sq_le_of_dist_eq_half_left y h₁ h₂
  exact ⟨p, hpC, isMinOn_iff.2 fun q hq ↦
    (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 (isMinOn_iff.1 hp q hq)⟩

/-- **Existence and uniqueness of nearest points** (Sturm, Prop 2.6 (i)). In a CAT(0) metric
space, a nonempty complete geodesically convex set `C` has exactly one nearest point to every
point `y`. -/
theorem existsUnique_isMinOn_dist {X : Type*} [MetricSpace X] [IsCATZeroSpace X] {C : Set X}
    (hC : IsComplete C) (hne : C.Nonempty) (hconv : IsGeodesicallyConvexSet C) (y : X) :
    ∃! p, p ∈ C ∧ IsMinOn (dist y) C p := by
  obtain ⟨p, hpC, hp⟩ := exists_isMinOn_dist hC hne hconv y
  refine ⟨p, ⟨hpC, hp⟩, fun p' ⟨hp'C, hp'⟩ ↦ dist_le_zero.1 ?_⟩
  simpa using hp'.dist_le_dist_of_isMinOn hp hconv hp'C hpC

end TauCeti
