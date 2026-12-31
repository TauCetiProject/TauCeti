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

/-!
# Distances to products and sums of sets

For a map `f` that is `1`-Lipschitz in each of its two variables, the extended distance from
`f x y` to `Set.image2 f s t` is at most `infEDist x s + infEDist y t`, and the Hausdorff extended
distance between two such images is at most the sum of those of the factors.

When left and right translations are isometries, as in every seminormed commutative group, this
applies to addition: the extended distance from `x + y` to a Minkowski sum `s + t` is at most
`infEDist x s + infEDist y t`, and the Hausdorff extended distance between Minkowski sums `s₁ + s₂`
and `t₁ + t₂` is at most `hausdorffEDist s₁ t₁ + hausdorffEDist s₂ t₂`. Hence the distance to a set
closed under addition is subadditive. These results are stated for a multiplication, with additive
versions.

These bounds are kept apart from `TauCeti.Topology.MetricSpace.HausdorffDistance`, which many files
import, because they need the theory of isometric actions and of pointwise operations on sets.

## Main results

* `Metric.infEDist_image2_le`, `Metric.hausdorffEDist_image2_le`: the bounds for the image of a
  product under a map that is `1`-Lipschitz in each variable.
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

section Image2

variable {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]
  {f : α → β → γ}

/-- If `f` is `1`-Lipschitz in each variable, the extended distance from `f x y` to the image of
`s × t` under `f` is at most the sum of the extended distances from `x` to `s` and from `y` to
`t`. -/
theorem infEDist_image2_le (hf₁ : ∀ b, LipschitzWith 1 (f · b)) (hf₂ : ∀ a, LipschitzWith 1 (f a))
    (x : α) (y : β) (s : Set α) (t : Set β) :
    infEDist (f x y) (image2 f s t) ≤ infEDist x s + infEDist y t := by
  simp only [infEDist]
  refine ENNReal.le_iInf₂_add_iInf₂ fun a ha b hb ↦ ?_
  refine (iInf₂_le (f a b) (mem_image2_of_mem ha hb)).trans ((edist_triangle _ (f a y) _).trans ?_)
  simpa only [ENNReal.coe_one, one_mul] using add_le_add (hf₁ y x a) (hf₂ a y b)

/-- If `f` is `1`-Lipschitz in each variable, the Hausdorff extended distance between the images of
`s₁ × s₂` and `t₁ × t₂` under `f` is at most the sum of the Hausdorff extended distances of the
factors. -/
theorem hausdorffEDist_image2_le (hf₁ : ∀ b, LipschitzWith 1 (f · b))
    (hf₂ : ∀ a, LipschitzWith 1 (f a)) (s₁ t₁ : Set α) (s₂ t₂ : Set β) :
    hausdorffEDist (image2 f s₁ s₂) (image2 f t₁ t₂) ≤
      hausdorffEDist s₁ t₁ + hausdorffEDist s₂ t₂ := by
  refine hausdorffEDist_le_of_infEDist ?_ ?_ <;> refine forall_mem_image2.2 fun x hx y hy ↦ ?_
  · exact (infEDist_image2_le hf₁ hf₂ x y t₁ t₂).trans
      (add_le_add (infEDist_le_hausdorffEDist_of_mem hx) (infEDist_le_hausdorffEDist_of_mem hy))
  · rw [hausdorffEDist_comm (s := s₁), hausdorffEDist_comm (s := s₂)]
    exact (infEDist_image2_le hf₁ hf₂ x y s₁ s₂).trans
      (add_le_add (infEDist_le_hausdorffEDist_of_mem hx) (infEDist_le_hausdorffEDist_of_mem hy))

end Image2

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
