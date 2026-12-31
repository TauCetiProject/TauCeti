/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.IsometricSMul

import TauCeti.Topology.MetricSpace.HausdorffDistance.Image2

/-!
# Distances to products and sums of sets

When left and right translations are isometries, as in every seminormed commutative group, the
extended distance from `x + y` to a Minkowski sum `s + t` is at most `infEDist x s + infEDist y t`,
and the Hausdorff extended distance between Minkowski sums `s₁ + s₂` and `t₁ + t₂` is at most
`hausdorffEDist s₁ t₁ + hausdorffEDist s₂ t₂`. These are cases of the bounds for maps that are
`1`-Lipschitz in each variable, in `TauCeti.Topology.MetricSpace.HausdorffDistance.Image2`. Hence
the distance to a set closed under addition is subadditive. All results are stated for a
multiplication, with additive versions.

## Main results

* `Metric.infEDist_mul_mul_le`, `Metric.infEDist_add_add_le`: the extended distance from a product
  or sum of points to the product or sum of two sets.
* `Metric.hausdorffEDist_mul_mul_le`, `Metric.hausdorffEDist_add_add_le`: the Hausdorff extended
  distance between products or sums of sets.
* `MulMemClass.infDist_mul_le`, `AddMemClass.infDist_add_le`: the distance to a set closed under
  multiplication satisfies `infDist (x * y) C ≤ infDist x C + infDist y C`, and likewise for
  addition. This includes the empty set, since `infDist x ∅ = 0`.

## References

The additive Hausdorff bound with one summand fixed is `lipschitzWith_add_right_convexBody`, for
convex bodies, in the lean-MSSS project (`https://github.com/bjbraams/lean-MSSS`, file
`MSSS/StochasticGeometry/IntegralGeometry.lean`).
-/

public section

open Metric Set
open scoped Pointwise

namespace Metric

variable {E : Type*} [Mul E] [PseudoEMetricSpace E] [IsIsometricSMul E E] [IsIsometricSMul Eᵐᵒᵖ E]

/-- When left and right multiplications are isometries, the extended distance from `x * y` to the
pointwise product `s * t` is at most the sum of the extended distances from `x` to `s` and from
`y` to `t`. -/
@[to_additive
/-- When left and right translations are isometries, the extended distance from `x + y` to the
Minkowski sum `s + t` is at most the sum of the extended distances from `x` to `s` and from `y`
to `t`. -/]
theorem infEDist_mul_mul_le (x y : E) (s t : Set E) :
    infEDist (x * y) (s * t) ≤ infEDist x s + infEDist y t := by
  rw [← image2_mul]
  exact infEDist_image2_le (fun b ↦ (isometry_mul_right b).lipschitzWith)
    (fun a ↦ (isometry_mul_left a).lipschitzWith) x y s t

/-- When left and right multiplications are isometries, the Hausdorff extended distance between
pointwise products is at most the sum of the Hausdorff extended distances of the factors. -/
@[to_additive
/-- When left and right translations are isometries, the Hausdorff extended distance between
Minkowski sums is at most the sum of the Hausdorff extended distances of the summands. -/]
theorem hausdorffEDist_mul_mul_le (s₁ s₂ t₁ t₂ : Set E) :
    hausdorffEDist (s₁ * s₂) (t₁ * t₂) ≤ hausdorffEDist s₁ t₁ + hausdorffEDist s₂ t₂ := by
  simp only [← image2_mul]
  exact hausdorffEDist_image2_le (fun b ↦ (isometry_mul_right b).lipschitzWith)
    (fun a ↦ (isometry_mul_left a).lipschitzWith) s₁ t₁ s₂ t₂

end Metric

/-- **The distance to a set closed under multiplication is subadditive on products**, when left and
right multiplications are isometries: `infDist (x * y) C ≤ infDist x C + infDist y C`. -/
@[to_additive
/-- **The distance to a set closed under addition is subadditive**, when left and right
translations are isometries: `infDist (x + y) C ≤ infDist x C + infDist y C`. This applies to
additive submonoids of a seminormed commutative group, and so to pointed cones. -/]
theorem MulMemClass.infDist_mul_le {E T : Type*} [Mul E] [PseudoMetricSpace E]
    [IsIsometricSMul E E] [IsIsometricSMul Eᵐᵒᵖ E] [SetLike T E] [MulMemClass T E]
    (C : T) (x y : E) :
    infDist (x * y) (C : Set E) ≤ infDist x (C : Set E) + infDist y (C : Set E) := by
  simp only [infDist]
  refine ENNReal.toReal_le_add_of_top_imp_top
    ((infEDist_anti (Set.mul_subset_iff.2 fun _ ha _ hb ↦ mul_mem ha hb)).trans
      (infEDist_mul_mul_le x y C C)) ?_ ?_ <;>
  simp only [infEDist_eq_top_iff, imp_self]
