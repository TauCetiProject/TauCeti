/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.CBBZero
public import TauCeti.Topology.MetricSpace.Length.Midpoint

/-!
# The comparison-triangle characterization of CAT(0) spaces

Tau Ceti defines a CAT(0) space (`TauCeti.IsCATZeroSpace`) by the CN inequality of Bruhat and Tits
at midpoints. The classical definition instead compares geodesic triangles with triangles in the
Euclidean plane: a *comparison triangle* of three points `x, y, z` is a triple of points
`x', y', z'` of `EuclideanSpace ℝ (Fin 2)` with the same three pairwise distances, and the space is
CAT(0) when every two points on two sides of a geodesic triangle are no further apart than the
corresponding points of the comparison triangle. This file proves that the two definitions agree on
a geodesic space.

Two points on two sides of a triangle share a vertex of the triangle, so the comparison is stated
for two geodesic segments `γ` from `x` to `y` and `σ` from `x` to `z`: for `s, t ∈ [0, 1]`,
`d(γ s, σ t) ≤ |lineMap x' y' s - lineMap x' z' t|`. After relabelling the vertices and reversing
the segments, this is the comparison inequality for every pair of points of a geodesic triangle.

The forward direction holds for comparison points in any Euclidean affine space: it applies the
CAT(0) inequality `TauCeti.IsGeodesicSegment.dist_sq_le` twice and identifies each bound with a
distance in the Euclidean space, where the same inequality is an equality (Stewart's theorem,
`TauCeti.IsGeodesicSegment.dist_sq_eq`). The reverse direction runs a geodesic segment through a
given midpoint (`TauCeti.IsGeodesicSpace.exists_isGeodesicSegment_apply_half_eq`) and compares the
midpoint with the midpoint of a side of a comparison triangle.

## Main statements

* `TauCeti.exists_comparison_triangle`: three points of a pseudometric space have a comparison
  triangle in the Euclidean plane.
* `TauCeti.IsGeodesicSegment.dist_le_dist_lineMap`: the comparison inequality in a CAT(0) space,
  for comparison points in any Euclidean affine space.
* `TauCeti.isCATZeroSpace_iff_comparison`: a geodesic space is CAT(0) if and only if it satisfies
  the comparison inequality against comparison triangles in the Euclidean plane.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer, 1999, Chapter II.1, Definition 1.1.
* S. R. B. Poulsen, *A gentle introduction to CAT(0) spaces*, arXiv:2406.09883v2, Definition 3.1.1
  and Proposition 3.2.1.
-/

public section

namespace TauCeti

open Set AffineMap

variable {X : Type*} [PseudoMetricSpace X]

/-- **Comparison triangles exist.** Any three points `x, y, z` of a pseudometric space have a
*comparison triangle*: points `x', y', z'` of the Euclidean plane with the same three pairwise
distances. -/
theorem exists_comparison_triangle (x y z : X) :
    ∃ x' y' z' : EuclideanSpace ℝ (Fin 2), dist x' y' = dist x y ∧ dist x' z' = dist x z ∧
      dist y' z' = dist y z := by
  set c := dist x y
  set b := dist x z
  set a := dist y z
  have hc : 0 ≤ c := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have ha : 0 ≤ a := dist_nonneg
  have h₁ : a ≤ c + b := by linarith [dist_triangle_left y z x]
  have h₂ : b ≤ c + a := dist_triangle x y z
  have h₃ : c ≤ b + a := by linarith [dist_triangle x z y, dist_comm z y]
  -- Two points of the plane are at distance `r ≥ 0` when their squared distance is `r²`.
  have key : ∀ (u v : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 ≤ r →
      (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = r ^ 2 → dist u v = r := fun u v r hr h => by
    rw [← sq_eq_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, h]
  rcases hc.eq_or_lt with hc0 | hc0
  · -- If `d(x, y) = 0`, then `d(y, z) = d(x, z)`: put `x' = y' = 0` and `z' = (b, 0)`.
    have hab : a = b := by linarith
    refine ⟨0, 0, !₂[b, 0], key _ _ _ hc ?_, key _ _ _ hb ?_, key _ _ _ ha ?_⟩ <;>
      simp only [Fin.isValue, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · rw [← hc0]; ring
    · ring
    · rw [hab]; ring
  · -- Otherwise `x' = 0`, `y' = (c, 0)` and `z' = (p, √(b² - p²))` with
    -- `p = (c² + b² - a²) / (2c)`; here `p² ≤ b²` by the triangle inequalities.
    set p := (c ^ 2 + b ^ 2 - a ^ 2) / (2 * c) with hp
    have hpc : 2 * c * p = c ^ 2 + b ^ 2 - a ^ 2 := by rw [hp]; field_simp
    have hpb : p ^ 2 ≤ b ^ 2 := by
      have hf : 0 ≤ (a - b + c) * (a + b - c) * (b + c - a) * (b + c + a) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
          (by linarith)
      have h4 : (2 * c) ^ 2 * p ^ 2 ≤ (2 * c) ^ 2 * b ^ 2 := by
        rw [← mul_pow, hpc]
        nlinarith [hf]
      exact le_of_mul_le_mul_left h4 (by positivity)
    have hq : √(b ^ 2 - p ^ 2) ^ 2 = b ^ 2 - p ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨0, !₂[c, 0], !₂[p, √(b ^ 2 - p ^ 2)], key _ _ _ hc ?_, key _ _ _ hb ?_,
      key _ _ _ ha ?_⟩ <;>
      simp only [Fin.isValue, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · ring
    · linear_combination hq
    · linear_combination hq - hpc

/-- **The CAT(0) comparison inequality.** In a CAT(0) space, let `γ` be a geodesic segment from
`x` to `y` and `σ` one from `x` to `z`, and let `x', y', z'` be points of a Euclidean affine space
(a metric torsor over a real inner product space) with the same pairwise distances as `x, y, z`.
Then for `s, t ∈ [0, 1]` the points `γ s` and `σ t` are no further apart than the corresponding
points of the sides of the triangle `x' y' z'`. -/
theorem IsGeodesicSegment.dist_le_dist_lineMap [IsCATZeroSpace X] {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {γ σ : ℝ → X} {x y z : X} (hγ : IsGeodesicSegment γ x y) (hσ : IsGeodesicSegment σ x z)
    {x' y' z' : P} (hxy : dist x' y' = dist x y) (hxz : dist x' z' = dist x z)
    (hyz : dist y' z' = dist y z) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ s) (σ t) ≤ dist (lineMap x' y' s) (lineMap x' z' t) := by
  -- In `P` the comparison inequality of `TauCeti.IsGeodesicSegment.dist_sq_le` is an equality.
  have := IsCATZeroSpace.of_normedAddTorsor (V := V) (P := P)
  have := IsCBBZeroSpace.of_normedAddTorsor (V := V) (P := P)
  have hγ' := isGeodesicSegment_lineMap x' y'
  have hσ' := isGeodesicSegment_lineMap x' z'
  -- First compare `y` with `σ t`: `d(y, σ t) ≤ |y' - lineMap x' z' t|`.
  have h₁ := hσ.dist_sq_le y ht
  have e₁ := hσ'.dist_sq_eq y' ht
  rw [dist_comm y x] at h₁
  rw [dist_comm y' x', hxy, hyz, hxz] at e₁
  -- Then compare `σ t` with `γ s`, using `d(x, σ t) = t d(x, z) = |x' - lineMap x' z' t|`.
  have h₂ := hγ.dist_sq_le (σ t) hs
  have e₂ := hγ'.dist_sq_eq (lineMap x' z' t) hs
  rw [dist_comm (σ t) x, hσ.dist_source_apply ht] at h₂
  rw [dist_comm (lineMap x' z' t) x', hσ'.dist_source_apply ht, hxy, hxz] at e₂
  have h₃ : dist (σ t) (γ s) ^ 2 ≤ dist (lineMap x' z' t) (lineMap x' y' s) ^ 2 := by
    rw [e₂]
    refine h₂.trans ?_
    have := mul_le_mul_of_nonneg_left (h₁.trans_eq e₁.symm) hs.1
    rw [dist_comm (σ t) y, dist_comm (lineMap x' z' t) y']
    linarith
  rw [dist_comm (γ s), dist_comm (lineMap x' y' s)]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 h₃

/-- **The comparison-triangle characterization of CAT(0) spaces.** A geodesic pseudometric space is
CAT(0) if and only if, for every geodesic segment `γ` from `x` to `y`, every geodesic segment `σ`
from `x` to `z` and every comparison triangle `x', y', z'` of `x, y, z` in the Euclidean plane,
`d(γ s, σ t) ≤ |lineMap x' y' s - lineMap x' z' t|` for all `s, t ∈ [0, 1]`. -/
theorem isCATZeroSpace_iff_comparison [IsGeodesicSpace X] :
    IsCATZeroSpace X ↔ ∀ ⦃γ σ : ℝ → X⦄ ⦃x y z : X⦄, IsGeodesicSegment γ x y →
      IsGeodesicSegment σ x z → ∀ ⦃x' y' z' : EuclideanSpace ℝ (Fin 2)⦄,
        dist x' y' = dist x y → dist x' z' = dist x z → dist y' z' = dist y z →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (σ t) ≤ dist (lineMap x' y' s) (lineMap x' z' t) := by
  refine ⟨fun _ γ σ x y z hγ hσ x' y' z' hxy hxz hyz s hs t ht =>
    hγ.dist_le_dist_lineMap hσ hxy hxz hyz hs ht, fun H => ⟨fun {x y m} hx hy z => ?_⟩⟩
  -- Run a geodesic segment `γ` from `x` to `y` through `m`, take any `σ` from `x` to `z`, and
  -- compare `m = γ (1 / 2)` and `z = σ 1` in a comparison triangle.
  obtain ⟨γ, hγ, hγm⟩ := IsGeodesicSpace.exists_isGeodesicSegment_apply_half_eq hx hy
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x z
  obtain ⟨x', y', z', hxy, hxz, hyz⟩ := exists_comparison_triangle x y z
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := H hγ hσ hxy hxz hyz _ hhalf _ (right_mem_Icc.2 zero_le_one)
  rw [hγm, hσ.target, lineMap_apply_one] at h
  -- In the plane, the distance from `z'` to the midpoint of `x' y'` is given by Stewart's theorem.
  have e := (isGeodesicSegment_lineMap x' y').dist_sq_eq z' hhalf
  rw [dist_comm z' x', dist_comm z' y', hxz, hyz, hxy] at e
  have h' := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_comm z m, dist_comm z x, dist_comm z y]
  rw [dist_comm (lineMap x' y' _) z'] at h'
  linarith

end TauCeti
