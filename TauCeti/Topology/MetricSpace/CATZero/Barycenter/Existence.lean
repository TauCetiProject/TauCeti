/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero.Barycenter

/-!
# Existence of weighted barycenters in CAT(0) spaces

For points `x i` of a CAT(0) space and weights `w i ≥ 0` with positive sum, indexed by a finite
set, the function `y ↦ ∑ i, w i * d(y, x i)²` has exactly one minimizer on every complete nonempty
geodesically convex set `C`. By the weighted CN inequality
(`TauCeti.IsCATZeroSpace.sum_mul_dist_sq_le_of_dist_eq_half`) this function is midpoint strongly
convex, so a minimizing sequence is Cauchy and a minimizer is unique
(`TauCeti.existsUnique_isMinOn_of_midpoint`).

## Main results

* `TauCeti.IsCATZeroSpace.existsUnique_isMinOn_sum_mul_dist_sq`: existence and uniqueness of the
  weighted barycenter on a complete geodesically convex set.

## References

* J. Jost, *Nonpositive Curvature: Geometric and Analytic Aspects*, Birkhäuser, 1997, Thm 3.2.1,
  p. 65.
-/

public section

open Finset

namespace TauCeti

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
