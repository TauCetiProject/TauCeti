/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero
public import TauCeti.Topology.MetricSpace.Length.Minimizer

/-!
# Weighted barycenters of finite families in CAT(0) spaces

For points `x i` of a CAT(0) space and nonnegative weights `w i`, indexed by a finite set `s`, a
*weighted barycenter* of the family is a minimizer of `y ↦ ∑ i ∈ s, w i * d(y, x i)²`. This is the
quadratic Fréchet barycenter of the finite measure `∑ i ∈ s, w i δ_(x i)`. In a real inner
product space with positive total weight it is the weighted mean of the points.

Summing the CN inequalities of the points `x i` shows that this function is midpoint strongly
convex, with modulus the total weight `∑ i ∈ s, w i`. The variance inequality of
`TauCeti.Topology.MetricSpace.Length.Minimizer` and Reshetnyak's quadruple inequality then show
that weighted barycenters depend Lipschitz-continuously on the points: moving each `x i` to `x' i`
moves the barycenter by at most the weighted mean of the displacements `d(x i, x' i)`. The
barycenters may be taken in any geodesically convex set `C`, and no completeness is assumed. For a
single point with weight `1` the minimizers on `C` are the nearest points of `C`, and the bound is
the `1`-Lipschitz bound for nearest points, `IsMinOn.dist_le_dist_of_isMinOn`.

## Main results

* `TauCeti.sum_mul_dist_sq_le_of_dist_sq_le`: the weighted CN inequality in a pseudometric space,
  from the CN inequalities of the points `x i`.
* `TauCeti.IsCATZeroSpace.sum_mul_dist_sq_le_of_dist_eq_half`: the weighted CN inequality, that
  is midpoint `(∑ i ∈ s, w i)`-strong convexity of `y ↦ ∑ i ∈ s, w i * d(y, x i)²`.
* `TauCeti.IsCATZeroSpace.existsUnique_isMinOn_sum_mul_dist_sq`: existence and uniqueness on a
  nonempty complete geodesically convex set for positive total weight.
* `IsMinOn.sum_mul_dist_le_of_isMinOn`: if `b` minimizes `∑ i ∈ s, w i * d(·, x i)²` and `b'`
  minimizes `∑ i ∈ s, w i * d(·, x' i)²` on a geodesically convex set containing both, then
  `(∑ i ∈ s, w i) * d(b, b') ≤ ∑ i ∈ s, w i * d(x i, x' i)`.

## References

* J. Jost, *Nonpositive Curvature: Geometric and Analytic Aspects*, 1997, Thm 3.2.1, p. 65.
* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat
  Kernels and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003),
  357--390; Thm 6.3, p. 25 (page numbers of the author's preprint on his web page), which proves
  the Lipschitz bound for measures on complete spaces through Jensen's inequality.
-/

public section

open Finset

variable {ι X : Type*} [PseudoMetricSpace X] {s : Finset ι} {w : ι → ℝ}

namespace TauCeti

/-- **Summing CN inequalities.** In a pseudometric space, let `w i ≥ 0` be weights on points `x i`
indexed by a finite set `s`, and suppose that `m` satisfies the CN inequality for `q, q'` at every
point `x i`. Then
`∑ wᵢ d(m, xᵢ)² ≤ (∑ wᵢ d(q, xᵢ)²)/2 + (∑ wᵢ d(q', xᵢ)²)/2 - ((∑ wᵢ)/4) d(q, q')²`. -/
theorem sum_mul_dist_sq_le_of_dist_sq_le (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → X) {q q' m : X}
    (hm : ∀ i ∈ s, dist (x i) m ^ 2 ≤
      (dist (x i) q ^ 2 + dist (x i) q' ^ 2) / 2 - dist q q' ^ 2 / 4) :
    ∑ i ∈ s, w i * dist m (x i) ^ 2 ≤ (∑ i ∈ s, w i * dist q (x i) ^ 2) / 2 +
      (∑ i ∈ s, w i * dist q' (x i) ^ 2) / 2 - (∑ i ∈ s, w i) / 4 * dist q q' ^ 2 := by
  have key : ∀ i ∈ s, w i * dist m (x i) ^ 2 ≤
      w i * dist q (x i) ^ 2 / 2 + w i * dist q' (x i) ^ 2 / 2 - w i / 4 * dist q q' ^ 2 := by
    intro i hi
    have h := hm i hi
    rw [dist_comm (x i) m, dist_comm (x i) q, dist_comm (x i) q'] at h
    nlinarith [hw i hi]
  refine (sum_le_sum key).trans_eq ?_
  simp only [sum_sub_distrib, sum_add_distrib, sum_div, sum_mul]

variable [IsCATZeroSpace X]

/-- **The weighted CN inequality.** In a CAT(0) space, let `m` be a metric midpoint of `q, q'`,
and let `w i ≥ 0` be weights on points `x i` indexed by a finite set `s`. Then
`∑ wᵢ d(m, xᵢ)² ≤ (∑ wᵢ d(q, xᵢ)²)/2 + (∑ wᵢ d(q', xᵢ)²)/2 - ((∑ wᵢ)/4) d(q, q')²`: the function
`y ↦ ∑ wᵢ d(y, xᵢ)²` is midpoint `(∑ wᵢ)`-strongly convex. -/
theorem IsCATZeroSpace.sum_mul_dist_sq_le_of_dist_eq_half (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → X)
    {q q' m : X} (h₁ : dist q m = dist q q' / 2) (h₂ : dist m q' = dist q q' / 2) :
    ∑ i ∈ s, w i * dist m (x i) ^ 2 ≤ (∑ i ∈ s, w i * dist q (x i) ^ 2) / 2 +
      (∑ i ∈ s, w i * dist q' (x i) ^ 2) / 2 - (∑ i ∈ s, w i) / 4 * dist q q' ^ 2 :=
  sum_mul_dist_sq_le_of_dist_sq_le hw x fun i _ ↦
    IsCATZeroSpace.dist_sq_le_of_dist_eq_half h₁ h₂ (x i)

/-- **Existence and uniqueness of weighted barycenters.** In a CAT(0) space, let `w i ≥ 0` be
weights with positive sum on points `x i`, indexed by a finite set `s`. Then
`y ↦ ∑ wᵢ d(y, xᵢ)²` has exactly one minimizer on every nonempty, complete and geodesically convex
set `C`. The points `x i` need not belong to `C`. -/
theorem IsCATZeroSpace.existsUnique_isMinOn_sum_mul_dist_sq {ι X : Type*} [MetricSpace X]
    [IsCATZeroSpace X] {C : Set X} (hC : IsComplete C) (hne : C.Nonempty)
    (hconv : IsGeodesicallyConvexSet C) {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : 0 < ∑ i ∈ s, w i) (x : ι → X) :
    ∃! b, b ∈ C ∧ IsMinOn (fun y ↦ ∑ i ∈ s, w i * dist y (x i) ^ 2) C b :=
  existsUnique_isMinOn_of_midpoint hC hne hconv
    (ContinuousOn.lowerSemicontinuousOn (by fun_prop)) hpos
    fun _ _ _ _ _ _ h₁ h₂ ↦ sum_mul_dist_sq_le_of_dist_eq_half hw x h₁ h₂

end TauCeti

open TauCeti

variable [IsCATZeroSpace X]

/-- **Weighted barycenters are Lipschitz in the points.** In a CAT(0) space, let `w i ≥ 0` be
weights indexed by a finite set `s`, and let `C` be a geodesically convex set. If `b ∈ C`
minimizes `y ↦ ∑ wᵢ d(y, xᵢ)²` on `C` and `b' ∈ C` minimizes `y ↦ ∑ wᵢ d(y, x'ᵢ)²` on `C`, then
`(∑ wᵢ) d(b, b') ≤ ∑ wᵢ d(xᵢ, x'ᵢ)`. No completeness is assumed. This is the finite case of
Sturm, Thm 6.3. -/
theorem IsMinOn.sum_mul_dist_le_of_isMinOn {C : Set X} {x x' : ι → X} {b b' : X}
    (hb : IsMinOn (fun y ↦ ∑ i ∈ s, w i * dist y (x i) ^ 2) C b)
    (hb' : IsMinOn (fun y ↦ ∑ i ∈ s, w i * dist y (x' i) ^ 2) C b')
    (hw : ∀ i ∈ s, 0 ≤ w i) (hconv : IsGeodesicallyConvexSet C) (hbC : b ∈ C) (hb'C : b' ∈ C) :
    (∑ i ∈ s, w i) * dist b b' ≤ ∑ i ∈ s, w i * dist (x i) (x' i) := by
  -- The variance inequalities at `b` and `b'` give
  -- `2 (∑ wᵢ) d(b, b')² ≤ ∑ wᵢ (d(b', xᵢ)² + d(b, x'ᵢ)² - d(b, xᵢ)² - d(b', x'ᵢ)²)`, and
  -- Reshetnyak's inequality for `(b', b, xᵢ, x'ᵢ)` bounds each bracket by `2 d(b, b') d(xᵢ, x'ᵢ)`.
  have h₁ := hb.add_mul_dist_sq_le hconv
    (fun _ _ _ _ _ _ h₁ h₂ ↦ IsCATZeroSpace.sum_mul_dist_sq_le_of_dist_eq_half hw x h₁ h₂) hbC hb'C
  have h₂ := hb'.add_mul_dist_sq_le hconv
    (fun _ _ _ _ _ _ h₁ h₂ ↦ IsCATZeroSpace.sum_mul_dist_sq_le_of_dist_eq_half hw x' h₁ h₂) hb'C hbC
  have h₃ : ∑ i ∈ s, w i * (dist b' (x i) ^ 2 + dist b (x' i) ^ 2) ≤
      ∑ i ∈ s, w i * (dist b (x i) ^ 2 + dist b' (x' i) ^ 2 +
        2 * dist b b' * dist (x i) (x' i)) := by
    refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i hi)
    have h := IsCATZeroSpace.dist_sq_add_dist_sq_le b' b (x i) (x' i)
    rw [dist_comm (x' i) b', dist_comm b' b] at h
    exact h
  simp only [mul_add, sum_add_distrib] at h₃
  rw [dist_comm b' b] at h₁
  have h₄ : ∑ i ∈ s, w i * (2 * dist b b' * dist (x i) (x' i)) =
      2 * dist b b' * ∑ i ∈ s, w i * dist (x i) (x' i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have hS : 0 ≤ ∑ i ∈ s, w i * dist (x i) (x' i) :=
    sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) dist_nonneg
  -- So `d (∑ wᵢ) d ≤ d ∑ wᵢ d(xᵢ, x'ᵢ)` with `d = d(b, b')`; divide by `d` when it is positive.
  have h₅ : dist b b' * ((∑ i ∈ s, w i) * dist b b') ≤
      dist b b' * ∑ i ∈ s, w i * dist (x i) (x' i) := by
    linarith
  rcases (dist_nonneg (x := b) (y := b')).eq_or_lt with hd | hd
  · rw [← hd, mul_zero]
    exact hS
  · exact le_of_mul_le_mul_left h₅ hd
