/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Basic

/-!
# The four-point characterization of real trees

A nonempty geodesic metric space is a real tree if and only if it satisfies the four-point
condition `d(x, y) + d(z, w) ≤ max (d(x, z) + d(y, w)) (d(x, w) + d(y, z))`. Real trees satisfy it
by `TauCeti.IsRealTree.fourPointCondition`; this file proves the converse. This is the criterion
by which a space given by a distance formula, such as the tree coded by a continuous function, is
shown to be a real tree: the four-point condition is checked on the formula, and the segments are
constructed directly.

## Main results

* `TauCeti.FourPointCondition.eq_of_mem_treeSegment`: under the four-point condition, two points of
  `treeSegment a b` at the same distance from `a` coincide.
* `TauCeti.FourPointCondition.range_eq_treeSegment`: under the four-point condition, the range of
  an isometry from `[0, d(a, b)]` sending `0` to `a` and `d(a, b)` to `b` is `treeSegment a b`.
* `TauCeti.FourPointCondition.range_eq_treeSegment_of_injective`: in a geodesic space with the
  four-point condition, every injective path from `a` to `b` has range `treeSegment a b`.
* `TauCeti.FourPointCondition.isRealTree` and `TauCeti.isRealTree_iff_fourPointCondition`: a
  nonempty geodesic space is a real tree if and only if it satisfies the four-point condition.
* `TauCeti.fourPointCondition_real`, `TauCeti.isRealTree_real` and `TauCeti.isRealTree_Icc`: `ℝ`
  and its nonempty closed intervals are real trees.

## Implementation notes

The four-point condition at `x, y, a, b`, for two points `x, y` of `treeSegment a b` at the same
distance from `a`, gives `d(x, y) ≤ 0`. This gives the uniqueness of segments and identifies the
range of each segment with `treeSegment a b`. An injective path `q` from `a` to `b` contains
`treeSegment a b`, since preconnected sets contain the segments between their points
(`TauCeti.FourPointCondition.treeSegment_subset_of_isPreconnected`). Conversely, if `q` passed
through a point `p` off `treeSegment a b`, the point `c` of `treeSegment a b` at distance
`(p | b)_a` from `a` would lie on `treeSegment a p` and on `treeSegment p b` by the four-point
condition at `a, b, c, p`, so `q` would pass through `c ≠ p` both before and after `p`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), Remark 3.4.
* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov-Hausdorff-Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), equation (7).
-/

public section

open Set Metric

namespace TauCeti

variable {T : Type*} [MetricSpace T]

namespace FourPointCondition

variable (h : FourPointCondition T)
include h

/-- Under the four-point condition, two points of `treeSegment a b` at the same distance from `a`
coincide. -/
theorem eq_of_mem_treeSegment {a b x y : T} (hx : x ∈ treeSegment a b)
    (hy : y ∈ treeSegment a b) (hxy : dist a x = dist a y) : x = y := by
  have h4 := h.dist_add_dist_le_max x y a b
  rw [mem_treeSegment] at hx hy
  rw [← dist_le_zero]
  rcases le_max_iff.1 h4 with h' | h' <;> linarith [dist_comm x a, dist_comm y a]

omit h in
/-- An isometry `f : [0, d(a, b)] → T` from `a` to `b` sends `s` to the point of
`treeSegment a b` at distance `s` from `a`. -/
private theorem dist_apply_of_isometry {a b : T} {f : Icc (0 : ℝ) (dist a b) → T}
    (hf : Isometry f) (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) (s : Icc (0 : ℝ) (dist a b)) :
    dist a (f s) = s ∧ f s ∈ treeSegment a b := by
  have h₁ : dist a (f s) = s := by
    simpa [hf0, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg s.property.1] using
      hf.dist_eq ⟨0, left_mem_Icc.2 dist_nonneg⟩ s
  have h₂ : dist (f s) b = dist a b - s := by
    simpa [hf1, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 s.property.2)] using
      hf.dist_eq s ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩
  refine ⟨h₁, ?_⟩
  rw [mem_treeSegment, h₁, h₂]
  ring

/-- Under the four-point condition, the range of an isometry `f : [0, d(a, b)] → T` from `a` to
`b` is `treeSegment a b`. -/
theorem range_eq_treeSegment {a b : T} {f : Icc (0 : ℝ) (dist a b) → T} (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) :
    range f = treeSegment a b := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨s, rfl⟩
    exact (dist_apply_of_isometry hf hf0 hf1 s).2
  · let s : Icc (0 : ℝ) (dist a b) := ⟨dist a x, dist_nonneg, dist_le_of_mem_treeSegment hx⟩
    have hs := dist_apply_of_isometry hf hf0 hf1 s
    exact ⟨s, h.eq_of_mem_treeSegment hs.2 hx hs.1⟩

/-- In a geodesic space with the four-point condition, every injective path from `a` to `b` has
range `treeSegment a b`. -/
theorem range_eq_treeSegment_of_injective [IsGeodesicSpace T] {a b : T} (q : Path a b)
    (hq : Function.Injective q) : range q = treeSegment a b := by
  refine Subset.antisymm ?_ (h.treeSegment_subset_of_isPreconnected
    (isPreconnected_range q.continuous) ⟨0, q.source⟩ ⟨1, q.target⟩)
  rintro _ ⟨s, rfl⟩
  by_contra hp
  -- the point `c` of `[[a, b]]` at distance `(q s | b)_a` from `a`
  obtain ⟨c, hac, hcb⟩ := IsGeodesicSpace.exists_dist_eq_dist_sub (x := a) (y := b)
    (r := (dist a (q s) + dist a b - dist (q s) b) / 2)
    (by linarith [dist_triangle (q s) a b, dist_comm a (q s)])
    (by linarith [dist_triangle a b (q s), dist_comm b (q s)])
  -- the four-point condition at `a, b, c, q s` puts `c` on `[[a, q s]]` and on `[[q s, b]]`
  have h4 := h.dist_add_dist_le_max a b c (q s)
  have hc : c ∈ treeSegment a (q s) ∧ c ∈ treeSegment (q s) b := by
    rw [mem_treeSegment, mem_treeSegment]
    rcases le_max_iff.1 h4 with h' | h' <;>
      constructor <;>
        linarith [dist_triangle a c (q s), dist_triangle (q s) c b, dist_comm b (q s),
          dist_comm b c, dist_comm (q s) c]
  have hcs : c ≠ q s := by
    intro hcs
    apply hp
    rw [← hcs, mem_treeSegment, hac, hcb]
    ring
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

/-- **The four-point condition gives a real tree.** A nonempty geodesic space satisfying the
four-point condition is a real tree. -/
theorem isRealTree [Nonempty T] [IsGeodesicSpace T] : IsRealTree T where
  nonempty := ‹_›
  existsUnique_isometry a b := by
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a b
    have hf : Isometry fun s : Icc (0 : ℝ) (dist a b) => γ (s / dist a b) :=
      Isometry.of_dist_eq fun s t => by
        rw [hγ.dist_apply_div s.property t.property, Subtype.dist_eq, Real.dist_eq]
    have hf0 : γ ((0 : ℝ) / dist a b) = a := by rw [zero_div, hγ.source]
    have hf1 : γ (dist a b / dist a b) = b := by
      rcases eq_or_ne a b with rfl | hab
      · rw [dist_self, div_zero, hγ.source]
      · rw [div_self (dist_ne_zero.2 hab), hγ.target]
    refine ⟨_, ⟨hf, hf0, hf1⟩, fun f ⟨hf', hf0', hf1'⟩ => funext fun s => ?_⟩
    have h₁ := dist_apply_of_isometry hf' hf0' hf1' s
    have h₂ := dist_apply_of_isometry hf hf0 hf1 s
    exact h.eq_of_mem_treeSegment h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)
  range_eq_of_injective a b q hq f hf hf0 hf1 := by
    rw [h.range_eq_treeSegment_of_injective q hq, h.range_eq_treeSegment hf hf0 hf1]

end FourPointCondition

/-- **The four-point characterization of real trees.** A nonempty geodesic space is a real tree
if and only if it satisfies the four-point condition. -/
theorem isRealTree_iff_fourPointCondition [Nonempty T] [IsGeodesicSpace T] :
    IsRealTree T ↔ FourPointCondition T :=
  ⟨IsRealTree.fourPointCondition, fun h => h.isRealTree⟩

/-! ### The real line -/

/-- The real line satisfies the four-point condition. -/
theorem fourPointCondition_real : FourPointCondition ℝ where
  dist_add_dist_le_max x y z w := by
    simp only [Real.dist_eq]
    by_contra hc
    rw [not_le, max_lt_iff] at hc
    obtain ⟨h₁, h₂⟩ := hc
    rcases abs_cases (x - y) with ⟨e₁, s₁⟩ | ⟨e₁, s₁⟩ <;>
    rcases abs_cases (z - w) with ⟨e₂, s₂⟩ | ⟨e₂, s₂⟩ <;>
    rcases abs_cases (x - z) with ⟨e₃, s₃⟩ | ⟨e₃, s₃⟩ <;>
    rcases abs_cases (y - w) with ⟨e₄, s₄⟩ | ⟨e₄, s₄⟩ <;>
    rcases abs_cases (x - w) with ⟨e₅, s₅⟩ | ⟨e₅, s₅⟩ <;>
    rcases abs_cases (y - z) with ⟨e₆, s₆⟩ | ⟨e₆, s₆⟩ <;>
    linarith

/-- The real line is a real tree. -/
theorem isRealTree_real : IsRealTree ℝ :=
  fourPointCondition_real.isRealTree

/-- A nonempty closed interval of `ℝ` is a real tree. -/
theorem isRealTree_Icc {a b : ℝ} (hab : a ≤ b) : IsRealTree (Icc a b) :=
  isRealTree_real.subtype isPreconnected_Icc (nonempty_Icc.2 hab)

end TauCeti
