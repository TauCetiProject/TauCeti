/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import TauCeti.Topology.MetricSpace.CATZero

/-!
# CAT(0) normed spaces

A real normed space is CAT(0) exactly when its norm satisfies the parallelogram identity, that is,
when the norm comes from an inner product.

## Main results

* `TauCeti.IsCATZeroSpace.norm_add_sq_add_norm_sub_sq_le`: in a CAT(0) seminormed group,
  `‖x + y‖² + ‖x - y‖² ≤ 2 ‖x‖² + 2 ‖y‖²`.
* `TauCeti.isCATZeroSpace_iff_innerProductSpaceable`: a real normed space is CAT(0) if and only if
  it is `InnerProductSpaceable`.

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat Kernels
  and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003), 357--390;
  page numbers are those of the author's preprint on his web page. Prop 3.5 (ii), p. 10,
  for Banach spaces and with its proof on p. 11.
-/

public section

namespace TauCeti

/-- In a CAT(0) seminormed group, `‖x + y‖² + ‖x - y‖² ≤ 2 ‖x‖² + 2 ‖y‖²`. -/
theorem IsCATZeroSpace.norm_add_sq_add_norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [IsCATZeroSpace E] (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  obtain ⟨m, hxm, hmy⟩ := IsGeodesicSpace.exists_dist_eq_dist_sub (x := x) (y := y)
    (r := dist x y / 2) (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
  rw [sub_half] at hmy
  -- The reflection `x + y - m` of `m` is a second midpoint of `x` and `y`.
  have hxm' : dist x (x + y - m) = dist x y / 2 := by
    rw [← hmy, dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  have hmy' : dist (x + y - m) y = dist x y / 2 := by
    rw [← hxm, dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  have h₁ := IsCATZeroSpace.dist_sq_le_of_dist_eq_half hxm hmy 0
  have h₂ := IsCATZeroSpace.dist_sq_le_of_dist_eq_half hxm' hmy' 0
  rw [dist_comm 0, dist_comm 0, dist_comm 0, dist_zero_right, dist_zero_right, dist_zero_right,
    dist_eq_norm] at h₁ h₂
  have ht : ‖x + y‖ ≤ ‖m‖ + ‖x + y - m‖ := by
    simpa only [add_sub_cancel] using norm_add_le m (x + y - m)
  nlinarith [mul_self_le_mul_self (norm_nonneg _) ht, sq_nonneg (‖m‖ - ‖x + y - m‖)]

/-- A real normed space is CAT(0) if and only if its norm satisfies the parallelogram identity. -/
theorem isCATZeroSpace_iff_innerProductSpaceable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsCATZeroSpace E ↔ InnerProductSpaceable E := by
  refine ⟨fun _ ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ ?_⟩
  · have h₁ := IsCATZeroSpace.norm_add_sq_add_norm_sub_sq_le x y
    have h₂ := IsCATZeroSpace.norm_add_sq_add_norm_sub_sq_le (x + y) (x - y)
    rw [add_add_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ x, ← two_smul ℝ y, norm_smul,
      norm_smul, Real.norm_two] at h₂
    nlinarith
  · obtain ⟨_⟩ := nonempty_innerProductSpace ℝ E
    exact instIsCATZeroSpace

/-- The plane `ℝ × ℝ` with the sup norm is not CAT(0): the parallelogram identity fails at
`(1, 0)` and `(0, 1)`. -/
example : ¬ IsCATZeroSpace (ℝ × ℝ) := by
  rw [isCATZeroSpace_iff_innerProductSpaceable]
  intro h
  have := h.parallelogram_identity (1, 0) (0, 1)
  norm_num [Prod.norm_def] at this

end TauCeti
