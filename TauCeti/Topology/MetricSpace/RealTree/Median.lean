/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Topology.MetricSpace.GromovProduct

/-!
# The median of three points of a real tree

Three points `x, y, z` of a real tree have a unique *median*: the only point that lies on the three
segments `[[x, y]]`, `[[x, z]]` and `[[y, z]]`. In the tree rooted at `ρ`, the median of `ρ, a, b`
is the most recent common ancestor of `a` and `b`, the point `c` with
`[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`. So a most recent common ancestor is recognized by three equalities
between distances, in which `ρ`, `a` and `b` play the same role: `c` is also the most recent common
ancestor of `ρ` and `a` when the tree is rooted at `b`.

## Main results

* `TauCeti.dist_eq_gromovProduct_of_mem_treeSegment`: in every metric space, a point common to
  `[[x, y]]`, `[[x, z]]` and `[[y, z]]` is at distance `(y | z)_x` from `x`.
* `TauCeti.FourPointCondition.mem_treeSegment_of_mem_of_mem`: under the four-point condition, a
  point common to `[[ρ, a]]` and `[[ρ, b]]` lies on `[[ρ, p]]` for every `p` on `[[a, b]]`.
* `TauCeti.FourPointCondition.treeSegment_inter_treeSegment_eq`: under the four-point condition, if
  `c` lies on `[[ρ, a]]`, `[[ρ, b]]` and `[[a, b]]`, then `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`.
* `TauCeti.IsRealTree.treeSegment_inter_treeSegment_eq_iff`: in a real tree, this is an equivalence.
* `TauCeti.IsRealTree.existsUnique_mem_treeSegment_inter_inter`: three points of a real tree have a
  unique median.
* `TauCeti.IsRealTree.infDist_treeSegment`: in a real tree, the distance from `x` to the segment
  `[[y, z]]` is the Gromov product `(y | z)_x`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311, p. 270,
  for most recent common ancestors.
-/

public section

open Set Metric

namespace TauCeti

variable {T : Type*} [MetricSpace T]

/-- In every metric space, a point `c` common to the segments `[[x, y]]`, `[[x, z]]` and `[[y, z]]`
is at distance `(y | z)_x` from `x`, where `(y | z)_x` is the Gromov product. -/
theorem dist_eq_gromovProduct_of_mem_treeSegment {x y z c : T} (hxy : c ∈ treeSegment x y)
    (hxz : c ∈ treeSegment x z) (hyz : c ∈ treeSegment y z) :
    dist x c = gromovProduct x y z := by
  rw [mem_treeSegment] at hxy hxz hyz
  rw [gromovProduct_eq]
  linarith [dist_comm y c]

namespace FourPointCondition

variable (h : FourPointCondition T)
include h

/-- Under the four-point condition, a point `c` common to `[[ρ, a]]` and `[[ρ, b]]` lies on
`[[ρ, p]]` for every point `p` of `[[a, b]]`: in the tree rooted at `ρ`, a common ancestor of `a`
and `b` is an ancestor of every point between them. -/
theorem mem_treeSegment_of_mem_of_mem {ρ a b c p : T} (ha : c ∈ treeSegment ρ a)
    (hb : c ∈ treeSegment ρ b) (hp : p ∈ treeSegment a b) : c ∈ treeSegment ρ p := by
  have h4 := h.dist_add_dist_le_max c p a b
  rw [mem_treeSegment] at ha hb hp ⊢
  -- by the four-point condition, `p` lies on `[[c, a]]` or on `[[c, b]]`
  rcases le_max_iff.1 h4 with h' | h' <;>
    linarith [dist_triangle ρ c p, dist_triangle ρ p a, dist_triangle ρ p b, dist_comm a p]

/-- Under the four-point condition, if `c` lies on `[[ρ, a]]`, `[[ρ, b]]` and `[[a, b]]`, then
`[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`: in the tree rooted at `ρ`, the most recent common ancestor of `a`
and `b` is `c`. -/
theorem treeSegment_inter_treeSegment_eq {ρ a b c : T} (ha : c ∈ treeSegment ρ a)
    (hb : c ∈ treeSegment ρ b) (hab : c ∈ treeSegment a b) :
    treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ c :=
  Subset.antisymm (fun _ hx ↦ h.mem_treeSegment_of_mem_of_mem hx.1 hx.2 hab)
    (subset_inter (treeSegment_subset_treeSegment_right ha)
      (treeSegment_subset_treeSegment_right hb))

end FourPointCondition

namespace IsRealTree

variable (hT : IsRealTree T)
include hT

/-- **Most recent common ancestors are medians.** In a real tree rooted at `ρ`, the point `c` is the
most recent common ancestor of `a` and `b`, that is, `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`, if and only
if `c` lies on the three segments `[[ρ, a]]`, `[[ρ, b]]` and `[[a, b]]`. -/
theorem treeSegment_inter_treeSegment_eq_iff {ρ a b c : T} :
    treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ c ↔
      c ∈ treeSegment ρ a ∩ treeSegment ρ b ∩ treeSegment a b := by
  refine ⟨fun h ↦ ⟨?_, hT.mem_treeSegment_of_treeSegment_inter_eq h⟩, fun ⟨⟨ha, hb⟩, hab⟩ ↦
    hT.fourPointCondition.treeSegment_inter_treeSegment_eq ha hb hab⟩
  rw [h]
  exact right_mem_treeSegment ρ c

/-- **The median of three points.** Three points `x, y, z` of a real tree have a unique median, a
point common to the segments `[[x, y]]`, `[[x, z]]` and `[[y, z]]`. -/
theorem existsUnique_mem_treeSegment_inter_inter (x y z : T) :
    ∃! c, c ∈ treeSegment x y ∩ treeSegment x z ∩ treeSegment y z := by
  simpa only [hT.treeSegment_inter_treeSegment_eq_iff] using hT.existsUnique_treeSegment_inter x y z

/-- In a real tree, the distance from `x` to the segment `[[y, z]]` is the Gromov product
`(y | z)_x`. By `TauCeti.dist_eq_gromovProduct_of_mem_treeSegment`, this is also the distance from
`x` to the median of `x`, `y` and `z`. -/
theorem infDist_treeSegment (x y z : T) :
    infDist x (treeSegment y z) = gromovProduct x y z := by
  refine le_antisymm ?_ <| (le_infDist ⟨y, left_mem_treeSegment y z⟩).2 fun p hp ↦
    gromovProduct_le_dist_of_dist_add_dist_eq (mem_treeSegment.1 hp) x
  obtain ⟨c, ⟨⟨hy, hz⟩, hyz⟩, -⟩ := hT.existsUnique_mem_treeSegment_inter_inter x y z
  rw [← dist_eq_gromovProduct_of_mem_treeSegment hy hz hyz]
  exact infDist_le_dist_of_mem hyz

end IsRealTree

end TauCeti
