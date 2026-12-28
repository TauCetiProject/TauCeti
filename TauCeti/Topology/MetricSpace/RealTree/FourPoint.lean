/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.GroupTheory.LambdaTree.GromovProduct

/-!
# The four-point characterization of real trees

A metric space is a real tree if and only if it is connected and satisfies the four-point condition
`d(x, y) + d(z, w) ≤ max (d(x, z) + d(y, w)) (d(x, w) + d(y, z))`. Real trees satisfy it by
`TauCeti.IsRealTree.fourPointCondition`; this file proves the converse. This is the criterion by
which a space given by a distance formula, such as the tree coded by a continuous function, is shown
to be a real tree: the four-point condition is checked on the formula, and no segment has to be
constructed. The space need not be complete.

## Main results

* `TauCeti.FourPointCondition.range_eq_treeSegment`: under the four-point condition, the range of
  an isometry from `[0, d(a, b)]` sending `0` to `a` and `d(a, b)` to `b` is `treeSegment a b`.
* `TauCeti.FourPointCondition.range_eq_treeSegment_of_injective`: under the four-point condition,
  every injective path from `a` to `b` has range `treeSegment a b`.
* `TauCeti.FourPointCondition.isGeodesicSpace`: a preconnected pseudometric space with the
  four-point condition is a geodesic space.
* `TauCeti.FourPointCondition.isRealTree` and
  `TauCeti.isRealTree_iff_connectedSpace_and_fourPointCondition`: a metric space is a real tree if
  and only if it is connected and satisfies the four-point condition. For a nonempty geodesic space,
  which is connected, this is `TauCeti.isRealTree_iff_fourPointCondition`.
* `TauCeti.IsRealTree.subtype`: a nonempty preconnected subset of a real tree is a real tree, with
  `TauCeti.IsRealTree.subtype_of_isClosed` for compact real trees.
* `TauCeti.fourPointCondition_real`, `TauCeti.isRealTree_real` and `TauCeti.isRealTree_Icc`: `ℝ`
  and its nonempty closed intervals are real trees.

## Implementation notes

Under the four-point condition, the points of `treeSegment a b` are determined by their distances to
`a` (`TauCeti.FourPointCondition.eq_of_mem_treeSegment`). This gives the uniqueness of segments and
identifies the range of each segment with `treeSegment a b`. In a connected space all distances in
`[0, d(a, b)]` occur
(`TauCeti.FourPointCondition.exists_mem_treeSegment_dist_eq_of_isPreconnected`), which gives the
existence of segments. An injective path `q` from `a` to `b` contains `treeSegment a b`, since
preconnected sets contain the segments between their points
(`TauCeti.FourPointCondition.treeSegment_subset_of_isPreconnected`). Conversely, if `q` passed
through a point `p` off `treeSegment a b`, the point `c` of `treeSegment a b` at distance
`(p | b)_a` from `a` would lie on `treeSegment a p` and on `treeSegment p b` by the four-point
condition at `a, b, c, p`, so `q` would pass through `c ≠ p` both before and after `p`.

## References

* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.ContinuumTrees.RealTree`, theorem `isRealTree_of_fourPoint`: an earlier
  formalization of a four-point criterion for real trees, for complete spaces with midpoints and
  paths on `[0, 1]`. The converse here assumes a connected space instead.
* S. Janson, *Real trees*, arXiv:2303.07920v1 (2023), Theorem 6.1, p. 8: the characterization by
  connectedness and the four-point condition. The proof there embeds the space in a real tree; here
  the segments are found directly in the space.
* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), Remark 3.4.
* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov-Hausdorff-Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), equation (7):
  the characterization among complete spaces.
-/

public section

open Set Metric

namespace TauCeti

variable {T : Type*} [MetricSpace T]

namespace FourPointCondition

/-- **A preconnected space with the four-point condition is a geodesic space.** This holds for
pseudometric spaces. The space may be empty, and it need not be complete. -/
theorem isGeodesicSpace {X : Type*} [PseudoMetricSpace X] [PreconnectedSpace X]
    (h : FourPointCondition X) : IsGeodesicSpace X where
  exists_isGeodesicSegment a b := by
    -- the points are found in the metric space of classes of points at distance `0`
    let π : X → SeparationQuotient X := SeparationQuotient.mk
    have h' : FourPointCondition (SeparationQuotient X) :=
      ⟨by simpa [SeparationQuotient.surjective_mk.forall, SeparationQuotient.dist_mk] using
        h.dist_add_dist_le_max⟩
    have key (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ c, π c ∈ treeSegment (π a) (π b) ∧
        dist a c = s * dist a b ∧ (s = 0 → c = a) ∧ (s = 1 → c = b) := by
      rcases eq_or_ne s 0 with rfl | hs0
      · exact ⟨a, by simp⟩
      rcases eq_or_ne s 1 with rfl | hs1
      · exact ⟨b, by simp⟩
      obtain ⟨_, ⟨c, rfl⟩, hc, hd⟩ := h'.exists_mem_treeSegment_dist_eq_of_isPreconnected
        (isPreconnected_range SeparationQuotient.continuous_mk)
        (mem_range_self a) (mem_range_self b)
        ⟨mul_nonneg hs.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hs.2⟩
      exact ⟨c, hc, hd, by simp [hs0], by simp [hs1]⟩
    have : Nonempty X := ⟨a⟩
    choose! γ hγ hd h0 h1 using key
    refine ⟨γ, h0 0 (by simp) rfl, h1 1 (by simp) rfl, fun s hs t ht ↦ ?_⟩
    have hst : dist (γ s) (γ t) = |dist a (γ s) - dist a (γ t)| :=
      h'.dist_eq_abs_sub_of_mem_treeSegment (hγ s hs) (hγ t ht)
    rw [hst, hd s hs, hd t ht, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]

variable (h : FourPointCondition T)
include h

/-- Under the four-point condition, the range of an isometry `f : [0, d(a, b)] → T` from `a` to
`b` is `treeSegment a b`. -/
theorem range_eq_treeSegment {a b : T} {f : Icc (0 : ℝ) (dist a b) → T} (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) :
    range f = treeSegment a b := by
  refine Subset.antisymm (hf.range_subset_treeSegment hf0 hf1) fun x hx => ?_
  let s : Icc (0 : ℝ) (dist a b) := ⟨dist a x, dist_nonneg, dist_le_of_mem_treeSegment hx⟩
  exact ⟨s, h.eq_of_mem_treeSegment (hf.range_subset_treeSegment hf0 hf1 (mem_range_self s)) hx
    (hf.dist_apply_of_apply_zero hf0 s)⟩

/-- Under the four-point condition, every injective path from `a` to `b` has range
`treeSegment a b`. -/
theorem range_eq_treeSegment_of_injective {a b : T} (q : Path a b)
    (hq : Function.Injective q) : range q = treeSegment a b := by
  have hqc := isPreconnected_range q.continuous
  refine Subset.antisymm ?_
    (h.treeSegment_subset_of_isPreconnected hqc ⟨0, q.source⟩ ⟨1, q.target⟩)
  rintro _ ⟨s, rfl⟩
  by_contra hp
  -- the point `c` of `[[a, b]]` at distance `(q s | b)_a` from `a`
  obtain ⟨c, -, hab, hac⟩ := h.exists_mem_treeSegment_dist_eq_of_isPreconnected hqc
    ⟨0, q.source⟩ ⟨1, q.target⟩
    ⟨gromovProduct_nonneg a (q s) b, gromovProduct_le_dist_right a (q s) b⟩
  rw [gromovProduct_eq] at hac
  have hcb := mem_treeSegment.1 hab
  -- the four-point condition at `a, b, c, q s` puts `c` on `[[a, q s]]` and on `[[q s, b]]`
  have h4 := h.dist_add_dist_le_max a b c (q s)
  have hc : c ∈ treeSegment a (q s) ∧ c ∈ treeSegment (q s) b := by
    rw [mem_treeSegment, mem_treeSegment]
    rcases le_max_iff.1 h4 with h' | h' <;>
      constructor <;>
        linarith [dist_triangle a c (q s), dist_triangle (q s) c b, dist_comm b (q s),
          dist_comm b c, dist_comm (q s) c]
  have hcs : c ≠ q s := by
    rintro rfl
    exact hp hab
  -- so `q` passes through `c` before and after time `s`, contradicting injectivity
  obtain ⟨s₁, hs₁, hq₁⟩ := h.treeSegment_subset_of_isPreconnected
    ((isPreconnected_Icc (a := 0) (b := s)).image _ q.continuous.continuousOn)
    ⟨0, left_mem_Icc.2 (unitInterval.nonneg s), q.source⟩
    (mem_image_of_mem q (right_mem_Icc.2 (unitInterval.nonneg s))) hc.1
  obtain ⟨s₂, hs₂, hq₂⟩ := h.treeSegment_subset_of_isPreconnected
    ((isPreconnected_Icc (a := s) (b := 1)).image _ q.continuous.continuousOn)
    (mem_image_of_mem q (left_mem_Icc.2 (unitInterval.le_one s)))
    ⟨1, right_mem_Icc.2 (unitInterval.le_one s), q.target⟩ hc.2
  have h₁₂ : s₁ = s₂ := hq (hq₁.trans hq₂.symm)
  have hs : s₁ = s := le_antisymm hs₁.2 (h₁₂ ▸ hs₂.1)
  exact hcs (hq₁.symm.trans (congrArg q hs))

/-- **The four-point condition gives a real tree.** A connected metric space satisfying the
four-point condition is a real tree. -/
theorem isRealTree [ConnectedSpace T] : IsRealTree T where
  nonempty := inferInstance
  existsUnique_isometry _ _ :=
    have := h.isGeodesicSpace
    InjOn.existsUnique_isometry_of_treeSegment fun _ hx _ hy => h.eq_of_mem_treeSegment hx hy
  range_eq_of_injective a b q hq f hf hf0 hf1 := by
    rw [h.range_eq_treeSegment_of_injective q hq, h.range_eq_treeSegment hf hf0 hf1]

end FourPointCondition

/-- **The four-point characterization of real trees** (Janson, Theorem 6.1). A metric space is a
real tree if and only if it is connected and satisfies the four-point condition. A connected space
is nonempty here; completeness is not needed. -/
theorem isRealTree_iff_connectedSpace_and_fourPointCondition :
    IsRealTree T ↔ ConnectedSpace T ∧ FourPointCondition T :=
  ⟨fun hT => have := hT.pathConnectedSpace; ⟨inferInstance, hT.fourPointCondition⟩,
    fun ⟨_, h⟩ => h.isRealTree⟩

/-- **The four-point characterization of real trees among geodesic spaces.** A nonempty geodesic
space is a real tree if and only if it satisfies the four-point condition. -/
theorem isRealTree_iff_fourPointCondition [Nonempty T] [IsGeodesicSpace T] :
    IsRealTree T ↔ FourPointCondition T :=
  have : PathConnectedSpace T := IsLengthSpace.pathConnectedSpace
  isRealTree_iff_connectedSpace_and_fourPointCondition.trans (and_iff_right inferInstance)

/-! ### Connected subsets -/

namespace IsRealTree

variable (hT : IsRealTree T)
include hT

/-- **Subtrees.** A nonempty preconnected subset of a real tree, with the restricted metric, is a
real tree. -/
theorem subtype {S : Set T} (hS : IsPreconnected S) (hne : S.Nonempty) : IsRealTree S :=
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 ⟨hne, hS⟩
  (hT.fourPointCondition.of_isometry isometry_subtypeVal).isRealTree

/-- A nonempty closed connected subset of a compact real tree is a compact real tree. -/
theorem subtype_of_isClosed [CompactSpace T] {S : Set T} (hS : IsClosed S)
    (hconn : IsConnected S) : IsRealTree S ∧ CompactSpace S :=
  ⟨hT.subtype hconn.isPreconnected hconn.nonempty, isCompact_iff_compactSpace.1 hS.isCompact⟩

end IsRealTree

/-! ### The real line -/

/-- The real line satisfies the four-point condition. -/
theorem fourPointCondition_real : FourPointCondition ℝ where
  dist_add_dist_le_max x y z w := by
    simpa only [LambdaMetric.self_apply, Real.dist_eq] using
      (LambdaMetric.isTree_self (Λ := ℝ)).four_point x y z w

/-- The real line is a real tree. -/
theorem isRealTree_real : IsRealTree ℝ :=
  fourPointCondition_real.isRealTree

/-- A nonempty closed interval of `ℝ` is a real tree. -/
theorem isRealTree_Icc {a b : ℝ} (hab : a ≤ b) : IsRealTree (Icc a b) :=
  isRealTree_real.subtype isPreconnected_Icc (nonempty_Icc.2 hab)

end TauCeti
