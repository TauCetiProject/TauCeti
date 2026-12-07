/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Geometry.Euclidean.Triangle
public import TauCeti.Analysis.Convex.Midpoint
public import TauCeti.Topology.MetricSpace.Length

/-!
# CAT(0) spaces

A geodesic space is CAT(0) when its geodesic triangles are no fatter than their Euclidean
comparison triangles. This file uses the equivalent two-point form of Bruhat and Tits: a geodesic
space is CAT(0) exactly when every midpoint `m` of two points `x, y` satisfies the *CN inequality*

`d(z, m)² ≤ (d(z, x)² + d(z, y)²) / 2 - d(x, y)² / 4` for every `z`.

In a Euclidean space this is an equality, Apollonius's theorem, so the inequality says that
distances to a midpoint are at most their Euclidean values. Completeness is not assumed; a complete
CAT(0) space is a Hadamard space.

The CN inequality propagates from midpoints to the whole of a geodesic segment: the squared
distance from a fixed point is strongly convex along every geodesic segment. This is the convexity
that makes barycenters of probability measures unique in CAT(0) spaces.

## Main definitions

* `TauCeti.IsCATZeroSpace X` — `X` is a geodesic space satisfying the CN inequality at every
  midpoint.

## Main results

* `TauCeti.IsGeodesicSegment.strongConvexOn_dist_sq` — along a geodesic segment `γ` from `x` to
  `y` in a CAT(0) space, `t ↦ d(z, γ t)²` is `2 d(x, y)²`-strongly convex on `[0, 1]`.
* `TauCeti.IsGeodesicSegment.dist_sq_le` — the resulting comparison inequality
  `d(z, γ t)² ≤ (1 - t) d(z, x)² + t d(z, y)² - t (1 - t) d(x, y)²`.
* `TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le`: Reshetnyak's quadruple inequality
  `d(x₁, x₃)² + d(x₂, x₄)² ≤ d(x₂, x₃)² + d(x₄, x₁)² + 2 d(x₁, x₂) d(x₃, x₄)`.
* `TauCeti.IsCATZeroSpace.of_isometry` — a geodesic space embedding isometrically in a CAT(0)
  space is CAT(0).
* `TauCeti.IsCATZeroSpace.of_normedAddTorsor` and `TauCeti.instIsCATZeroSpace` — real inner
  product spaces, and Euclidean affine spaces over them, are CAT(0).

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer, 1999, Chapter II.1, Exercise 1.9(1).
* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS 41 (1972),
  5--251, §3.2.
* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat
  Kernels and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003),
  357--390.
-/

public section

namespace TauCeti

open Set

/-- A *CAT(0) space*, in the Bruhat--Tits form: a geodesic space in which every midpoint `m` of two
points `x, y` satisfies the CN inequality `d(z, m)² ≤ (d(z, x)² + d(z, y)²) / 2 - d(x, y)² / 4`
for every `z`. For geodesic spaces this is equivalent to the comparison-triangle definition. -/
class IsCATZeroSpace (X : Type*) [PseudoMetricSpace X] : Prop extends IsGeodesicSpace X where
  /-- The CN inequality of Bruhat and Tits at a midpoint `m` of `x` and `y`. -/
  dist_sq_le_of_dist_eq_half {x y m : X} (hx : dist x m = dist x y / 2)
    (hy : dist m y = dist x y / 2) (z : X) :
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

variable {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X] {γ : ℝ → X} {x y : X}

/-- **Strong convexity of the squared distance in a CAT(0) space.** Along a geodesic segment `γ`
from `x` to `y`, the squared distance `t ↦ d(z, γ t)²` from any point `z` is
`2 d(x, y)²`-strongly convex on `[0, 1]`. -/
theorem IsGeodesicSegment.strongConvexOn_dist_sq (hγ : IsGeodesicSegment γ x y) (z : X) :
    StrongConvexOn (Icc 0 1) (2 * dist x y ^ 2) fun t => dist z (γ t) ^ 2 := by
  rw [strongConvexOn_iff_convex]
  have hcont : ContinuousOn (fun t => dist z (γ t)) (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  refine convexOn_of_midpoint (convex_Icc 0 1)
    ((hcont.pow 2).sub (by fun_prop)).upperSemicontinuousOn
    fun s hs t ht => ?_
  have hm : midpoint ℝ s t = (s + t) / 2 := by
    rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, ← div_eq_inv_mul]
  -- `γ` at the parameter midpoint is a midpoint of `γ s` and `γ t`.
  have hcn := IsCATZeroSpace.dist_sq_le_of_dist_eq_half
    (hγ.dist_apply_apply_midpoint hs ht) (hγ.dist_apply_midpoint_apply hs ht) z
  rw [hγ.dist_eq s hs t ht, mul_pow, sq_abs] at hcn
  simp only [Real.norm_eq_abs, sq_abs, hm] at hcn ⊢
  linarith

/-- **The CAT(0) comparison inequality along a geodesic segment.** If `γ` is a geodesic segment
from `x` to `y` in a CAT(0) space, then for every `z` and `t ∈ [0, 1]`,
`d(z, γ t)² ≤ (1 - t) d(z, x)² + t d(z, y)² - t (1 - t) d(x, y)²`. -/
theorem IsGeodesicSegment.dist_sq_le (hγ : IsGeodesicSegment γ x y) (z : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (γ t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have h := (hγ.strongConvexOn_dist_sq z).2 (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_sub, norm_neg, norm_one, one_pow,
    hγ.source, hγ.target] at h
  linarith

/-- The weighted form of Reshetnyak's inequality. In a CAT(0) space, any four points and any
`t ∈ [0, 1]` satisfy `t (1 - t) (d(x₁, x₃)² + d(x₂, x₄)²) ≤
t (1 - t) (d(x₂, x₃)² + d(x₄, x₁)²) + (1 - t)² d(x₁, x₂)² + t² d(x₃, x₄)²`. -/
private theorem IsCATZeroSpace.mul_dist_sq_add_dist_sq_le (x₁ x₂ x₃ x₄ : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    t * (1 - t) * (dist x₁ x₃ ^ 2 + dist x₂ x₄ ^ 2) ≤
      t * (1 - t) * (dist x₂ x₃ ^ 2 + dist x₄ x₁ ^ 2) + (1 - t) ^ 2 * dist x₁ x₂ ^ 2 +
        t ^ 2 * dist x₃ x₄ ^ 2 := by
  -- Take `σ t` on a geodesic segment `σ` from `x₂` to `x₄`, `u = d(x₁, σ t)`,
  -- `v = d(x₃, σ t)` and use `(1 - t) u² + t v² - t (1 - t) (u + v)² = ((1 - t) u - t v)²`.
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x₂ x₄
  have hu := mul_le_mul_of_nonneg_left (hσ.dist_sq_le x₁ ht) (sub_nonneg.2 ht.2)
  have hv := mul_le_mul_of_nonneg_left (hσ.dist_sq_le x₃ ht) ht.1
  rw [dist_comm x₁ x₄] at hu
  rw [dist_comm x₃ x₂] at hv
  have h13 : dist x₁ x₃ ≤ dist x₁ (σ t) + dist x₃ (σ t) :=
    (dist_triangle x₁ (σ t) x₃).trans_eq (by rw [dist_comm (σ t) x₃])
  have h13' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h13 2)
    (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
  nlinarith [sq_nonneg ((1 - t) * dist x₁ (σ t) - t * dist x₃ (σ t))]

/-- **Reshetnyak's quadruple inequality.** In a CAT(0) space, any four points satisfy
`d(x₁, x₃)² + d(x₂, x₄)² ≤ d(x₂, x₃)² + d(x₄, x₁)² + 2 d(x₁, x₂) d(x₃, x₄)`
(Sturm, Prop 2.4). -/
theorem IsCATZeroSpace.dist_sq_add_dist_sq_le (x₁ x₂ x₃ x₄ : X) :
    dist x₁ x₃ ^ 2 + dist x₂ x₄ ^ 2 ≤
      dist x₂ x₃ ^ 2 + dist x₄ x₁ ^ 2 + 2 * dist x₁ x₂ * dist x₃ x₄ := by
  rcases (dist_nonneg (x := x₁) (y := x₂)).eq_or_lt with ha | ha
  · -- If `d(x₁, x₂) = 0`, then `x₁` and `x₂` have the same distances to `x₃` and `x₄`.
    have h13 : dist x₁ x₃ = dist x₂ x₃ := (dist_comm _ _).trans
      ((PseudoMetricSpace.dist_eq_of_dist_zero x₃ ha.symm).trans (dist_comm _ _))
    have h41 : dist x₄ x₁ = dist x₂ x₄ :=
      (PseudoMetricSpace.dist_eq_of_dist_zero x₄ ha.symm).trans (dist_comm _ _)
    rw [h13, h41, ← ha]
    linarith
  rcases (dist_nonneg (x := x₃) (y := x₄)).eq_or_lt with hb | hb
  · -- If `d(x₃, x₄) = 0`, then `x₃` and `x₄` have the same distances to `x₁` and `x₂`.
    have h24 : dist x₂ x₄ = dist x₂ x₃ := (PseudoMetricSpace.dist_eq_of_dist_zero x₂ hb.symm).symm
    have h41 : dist x₄ x₁ = dist x₁ x₃ :=
      (dist_comm _ _).trans (PseudoMetricSpace.dist_eq_of_dist_zero x₁ hb.symm).symm
    rw [h24, h41, ← hb]
    linarith
  set a := dist x₁ x₂
  set b := dist x₃ x₄
  -- Otherwise apply the weighted form at `t = a / (a + b)`, where its three weights are
  -- `a b`, `b²` and `a²` up to the common factor `(a + b)²`.
  have hs : 0 < a + b := add_pos ha hb
  set t := a / (a + b) with htdef
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.le hs.le, (div_le_one hs).2 (le_add_of_nonneg_right hb.le)⟩
  have hw := IsCATZeroSpace.mul_dist_sq_add_dist_sq_le x₁ x₂ x₃ x₄ ht
  have h := mul_le_mul_of_nonneg_left hw (sq_nonneg (a + b))
  have e1 : t * (1 - t) * (a + b) ^ 2 = a * b := by rw [htdef]; field_simp; ring
  have e2 : (1 - t) ^ 2 * (a + b) ^ 2 = b ^ 2 := by rw [htdef]; field_simp; ring
  have e3 : t ^ 2 * (a + b) ^ 2 = a ^ 2 := by rw [htdef]; field_simp
  have key : a * b * (dist x₁ x₃ ^ 2 + dist x₂ x₄ ^ 2) ≤
      a * b * (dist x₂ x₃ ^ 2 + dist x₄ x₁ ^ 2 + 2 * a * b) := by
    calc a * b * (dist x₁ x₃ ^ 2 + dist x₂ x₄ ^ 2)
        = (a + b) ^ 2 * (t * (1 - t) * (dist x₁ x₃ ^ 2 + dist x₂ x₄ ^ 2)) := by
          rw [← e1]; ring
      _ ≤ _ := h
      _ = t * (1 - t) * (a + b) ^ 2 * (dist x₂ x₃ ^ 2 + dist x₄ x₁ ^ 2) +
          (1 - t) ^ 2 * (a + b) ^ 2 * a ^ 2 + t ^ 2 * (a + b) ^ 2 * b ^ 2 := by ring
      _ = _ := by rw [e1, e2, e3]; ring
  linarith [le_of_mul_le_mul_left key (mul_pos ha hb)]

/-- A geodesic space that embeds isometrically in a CAT(0) space is CAT(0): the CN inequality only
involves distances, and an isometry sends midpoints to midpoints. The embedding need not be onto,
and its image need not be a geodesically convex subset of `X`; the geodesics of `Y` are assumed. -/
theorem IsCATZeroSpace.of_isometry {Y : Type*} [PseudoMetricSpace Y] [IsGeodesicSpace Y]
    {f : Y → X} (hf : Isometry f) : IsCATZeroSpace Y where
  toIsGeodesicSpace := ‹_›
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    simpa only [hf.dist_eq] using IsCATZeroSpace.dist_sq_le_of_dist_eq_half (x := f x)
      (y := f y) (m := f m) (by simpa only [hf.dist_eq] using hx)
      (by simpa only [hf.dist_eq] using hy) (f z)

/-- A Euclidean affine space, a metric torsor over a real inner product space, is CAT(0): the CN
inequality is Apollonius's theorem. This is a theorem rather than an instance because the acting
space `V` cannot be found from the torsor; see `TauCeti.instIsCATZeroSpace` for the case of an
inner product space acting on itself. -/
theorem IsCATZeroSpace.of_normedAddTorsor {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] : IsCATZeroSpace P where
  toIsGeodesicSpace := IsGeodesicSpace.of_normedAddTorsor (V := V)
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    obtain rfl := eq_midpoint_of_dist_eq_half hx hy
    have := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      z x y
    linarith

/-- A real inner product space is CAT(0). -/
instance instIsCATZeroSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsCATZeroSpace E :=
  IsCATZeroSpace.of_normedAddTorsor (V := E)

end TauCeti
