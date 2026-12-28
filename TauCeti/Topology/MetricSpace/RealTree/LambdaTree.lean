/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LambdaTree.MetricSpace
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.GroupTheory.LambdaTree.GromovProduct
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# Real trees are the `Λ`-trees for `Λ = ℝ`

There are two definitions of a tree with real distances. Real trees (`TauCeti.IsRealTree`), as
defined by Le Gall but without the compactness clause, are nonempty metric spaces in which any two
points are joined by a unique isometry from an interval, whose range is also the range of every
injective path between them. The `Λ`-trees of group theory (`TauCeti.LambdaMetric.IsTree`), for
`Λ = ℝ`, are nonempty geodesic metric spaces in which

* (T2) two segments meeting only in a common endpoint have a segment as their union, and
* (T3) two segments with a common endpoint intersect in a segment.

This file proves that they are the same metric spaces, with the same segments. The first
definition involves the topology, through injective paths, and the second does not, so the
comparison makes the results on groups acting on `Λ`-trees available for real trees.

## Main results

* `TauCeti.isRealTree_iff_isTree_ofDist`: a metric space is a real tree if and only if its
  distance makes it a `Λ`-tree for `Λ = ℝ`.
* `TauCeti.isRealTree_iff_lambdaTree_axioms`: a nonempty metric space is a real tree if and only
  if it is geodesic and satisfies (T2) and (T3), with the ends of the union and of the
  intersection identified.
* `TauCeti.LambdaMetric.IsTree.segment_ofDist` and `TauCeti.IsRealTree.isSegment_ofDist_iff`: the
  segment from `a` to `b` is `treeSegment a b` for both definitions.

## Implementation notes

A nonempty geodesic space is a tree, in either sense, if and only if it satisfies the four-point
condition: for real trees this is `TauCeti.isRealTree_iff_fourPointCondition`, and for `Λ`-trees
`TauCeti.LambdaMetric.isTree_iff_four_point`, whose condition that the Gromov products lie in `Λ`
holds for `Λ = ℝ`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311,
  Definition 2.1, without the compactness clause, for real trees.
* I. Chiswell, *Introduction to Λ-trees*, World Scientific, 2001, §2.1, for `Λ`-trees and the
  four-point condition (Theorem 2.1.6).
-/

public section

open Set

namespace TauCeti

variable {T : Type*} [MetricSpace T]

/-- **Real trees are the `Λ`-trees for `Λ = ℝ`.** A metric space is a real tree if and only if
its distance makes it a `Λ`-tree for `Λ = ℝ`. -/
theorem isRealTree_iff_isTree_ofDist : IsRealTree T ↔ (LambdaMetric.ofDist T).IsTree := by
  refine ⟨fun hT => ?_, fun hT => ?_⟩
  · have := hT.nonempty
    exact LambdaMetric.isTree_of_four_point
      (LambdaMetric.isGeodesic_ofDist_iff.2 hT.isGeodesicSpace)
      (fun _ _ _ => Even.all _)
      (by simpa only [LambdaMetric.ofDist_apply] using hT.fourPointCondition.dist_add_dist_le_max)
  · have := hT.nonempty
    have := LambdaMetric.isGeodesic_ofDist_iff.1 hT.isGeodesic
    exact isRealTree_iff_fourPointCondition.2
      ⟨by simpa only [LambdaMetric.ofDist_apply] using hT.four_point⟩

/-- **The axioms of a `Λ`-tree for real trees.** A nonempty metric space is a real tree if and
only if any two points are joined by a segment, (T2) a segment from `x` to `y` and a segment from
`y` to `z` meeting only in `y` have a segment from `x` to `z` as union, and (T3) a segment from `x`
to `y` and a segment from `x` to `z` intersect in a segment from `x`. By
`TauCeti.LambdaMetric.isSegment_ofDist_iff`, a segment from `x` to `y` is the range of an isometry
`[0, d(x, y)] → T` sending `0` to `x` and `d(x, y)` to `y`. -/
theorem isRealTree_iff_lambdaTree_axioms [Nonempty T] :
    IsRealTree T ↔ (∀ x y : T, ∃ S, (LambdaMetric.ofDist T).IsSegment S x y) ∧
      (∀ (x y z : T) (S S' : Set T), (LambdaMetric.ofDist T).IsSegment S x y →
        (LambdaMetric.ofDist T).IsSegment S' y z → S ∩ S' = {y} →
          (LambdaMetric.ofDist T).IsSegment (S ∪ S') x z) ∧
      ∀ (x y z : T) (S S' : Set T), (LambdaMetric.ofDist T).IsSegment S x y →
        (LambdaMetric.ofDist T).IsSegment S' x z →
          ∃ w, (LambdaMetric.ofDist T).IsSegment (S ∩ S') x w := by
  rw [isRealTree_iff_isTree_ofDist, LambdaMetric.isTree_iff_isSegment_union_inter,
    LambdaMetric.isGeodesic_iff, and_iff_right ‹_›]

/-- If the distance of `T` makes it a `Λ`-tree for `Λ = ℝ`, then the segment from `a` to `b` is
`treeSegment a b`, the set of points between `a` and `b`. -/
@[simp]
theorem LambdaMetric.IsTree.segment_ofDist (hT : (LambdaMetric.ofDist T).IsTree) (a b : T) :
    hT.segment a b = treeSegment a b := by
  ext x
  rw [hT.mem_segment_iff, mem_treeSegment]
  simp only [LambdaMetric.ofDist_apply]

/-- In a real tree, the only segment from `a` to `b` is `treeSegment a b`. -/
theorem IsRealTree.isSegment_ofDist_iff (hT : IsRealTree T) {S : Set T} {a b : T} :
    (LambdaMetric.ofDist T).IsSegment S a b ↔ S = treeSegment a b := by
  have hT' := isRealTree_iff_isTree_ofDist.1 hT
  rw [hT'.isSegment_iff_eq_segment, hT'.segment_ofDist]

end TauCeti
