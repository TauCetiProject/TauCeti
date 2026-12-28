/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CodedTree
public import TauCeti.Topology.MetricSpace.RealTree.FourPoint
import TauCeti.Topology.UnitInterval

/-!
# Trees coded by continuous functions are real trees

The tree `T_g` coded by a continuous function `g` on `I = [0, 1]` (`TauCeti.CodedTree g`) is a
compact real tree. Distances in `T_g` are `d_g(s, t) = g s + g t - 2 m_g(s, t)`, with `m_g(s, t)`
the minimum of `g` between `s` and `t`, and the minima of `g` between four times satisfy the
four-point inequality (`TauCeti.min_codingMin_add_codingMin_le`), so `T_g` satisfies the four-point
condition. It is connected, as a continuous image of `[0, 1]`, and a connected space with the
four-point condition is a real tree
(`TauCeti.isRealTree_iff_connectedSpace_and_fourPointCondition`). This holds for every continuous
`g`; no sign or boundary condition is needed.

When `g` is smallest at `0`, as for an excursion (`g ≥ 0` and `g 0 = 0`), the genealogy of the tree
rooted at `p_g(0)` is read from `g`: `p_g(s)` is an ancestor of `p_g(t)` exactly when `g` does not
go below `g s` between `s` and `t`, and the most recent common ancestor of `p_g(s)` and `p_g(t)` is
`p_g(r)` for any time `r` between `s` and `t` at which `g` attains its minimum there.

Conversely, a continuous path `P` in a real tree is described by its distance `h` to a point `ρ`, in
the sense that `d_h(s, t) = d(P s, P t)`, exactly when between the times `s` and `t` it comes no
closer to `ρ` than the segment from `P s` to `P t` does.

## Main statements

* `TauCeti.CodedTree.fourPointCondition`: `T_g` satisfies the four-point condition.
* `TauCeti.isRealTree_codedTree`: `T_g` is a real tree, for every continuous `g`.
* `TauCeti.IsRealTree.codingDist_eq_dist_iff`: the criterion above for a path in a real tree to be
  coded by its distance to a point.
* `TauCeti.CodedTree.proj_interpolate_mem_treeSegment`: for the linear interpolation of finitely
  many values, a point coded by a time between two times of the same grid interval is on the segment
  between the points coded by these two times.
* `TauCeti.exists_codingDist_interpolate_le`: for such a function `g`, every time is at most as far
  from a given time, for `d_g`, as some grid point.
* `TauCeti.CodedTree.isAncestor_proj_iff`: when `g` is smallest at `0`, `p_g(s)` is an ancestor of
  `p_g(t)` exactly when `m_g(s, t) = g s`.
* `TauCeti.CodedTree.treeSegment_inter_treeSegment`: when `g` is smallest at `0`,
  `[[ρ, p_g(s)]] ∩ [[ρ, p_g(t)]] = [[ρ, p_g(r)]]` for every time `r` between `s` and `t` with
  `g r = m_g(s, t)`; so `p_g(r)` is the most recent common ancestor of `p_g(s)` and `p_g(t)`.

## References

* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.ContinuumTrees.CodingRealTree`, theorems `Coding.isRealTree`, `Coding.fourPoint`
  and `Coding.hasMidpoints`: an earlier formalization that coded trees are real trees for every
  continuous `g`, from a four-point inequality and midpoints. Here the four-point inequality is
  reduced to sorted times, and connectedness replaces midpoints.
* S. Janson, *Real trees*, arXiv:2303.07920v1 (2023), Example 10.6, pp. 13–14, for the proof from
  connectedness and the four-point condition.
* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311,
  Theorem 2.2, p. 272, and its proof, pp. 274–275.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, Theorem 3.1, p. 17, and Remark 3.4, p. 19,
  for the route through the four-point condition.
-/

public section

open Set unitInterval

namespace TauCeti

namespace CodedTree

/-- **The four-point condition for coded trees.** For every continuous `g`, the tree `T_g`
satisfies the four-point condition. -/
theorem fourPointCondition (g : C(I, ℝ)) : FourPointCondition (CodedTree g) where
  dist_add_dist_le_max x y z w := by
    obtain ⟨s, rfl⟩ := surjective_proj g x
    obtain ⟨t, rfl⟩ := surjective_proj g y
    obtain ⟨u, rfl⟩ := surjective_proj g z
    obtain ⟨v, rfl⟩ := surjective_proj g w
    simp only [dist_proj, codingDist_def]
    rcases min_le_iff.1 (min_codingMin_add_codingMin_le g s t u v) with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

end CodedTree

/-- **Coded trees are real trees** (Le Gall, Theorem 2.2; Le Gall and Miermont, Theorem 3.1).
For every continuous `g` on `[0, 1]`, the tree `T_g` coded by `g` is a real tree. -/
theorem isRealTree_codedTree (g : C(I, ℝ)) : IsRealTree (CodedTree g) :=
  have := (CodedTree.surjective_proj g).connectedSpace (CodedTree.continuous_proj g)
  (CodedTree.fourPointCondition g).isRealTree

/-- **Paths coded by their distance to a point.** Let `P` be a path in a real tree, continuous
between the times `s` and `t`, and `h` its distance to a point `ρ`. Then `d_h(s, t) = d(P s, P t)`
exactly when, between the times `s` and `t`, the path is nowhere closer to `ρ` than the Gromov
product of `P s` and `P t` at `ρ`, which is the distance from `ρ` to the segment
`[[P s, P t]]`. -/
theorem IsRealTree.codingDist_eq_dist_iff {T : Type*} [MetricSpace T] (hT : IsRealTree T) {ρ : T}
    {P : I → T} {h : C(I, ℝ)} {s t : I} (hP : ContinuousOn P (uIcc s t))
    (hh : ∀ r ∈ uIcc s t, h r = dist ρ (P r)) :
    codingDist h s t = dist (P s) (P t) ↔
      ∀ r ∈ uIcc s t, Metric.gromovProduct ρ (P s) (P t) ≤ dist ρ (P r) := by
  rw [codingDist_def, hh s left_mem_uIcc, hh t right_mem_uIcc]
  refine ⟨fun hd r hr ↦ ?_, fun hle ↦ ?_⟩
  · rw [Metric.gromovProduct_eq, ← hd, ← hh r hr]
    linarith [codingMin_le h hr]
  obtain ⟨c, hc, -⟩ := hT.existsUnique_treeSegment_inter ρ (P s) (P t)
  have hd := hT.dist_eq_of_treeSegment_inter_eq hc
  -- the point `c` of the segment from `P s` to `P t` that is closest to `ρ` is on the path
  have hc' : c ∈ treeSegment ρ (P s) ∩ treeSegment ρ (P t) := hc ▸ right_mem_treeSegment ρ c
  have hcs := mem_treeSegment.1 hc'.1
  have hct := mem_treeSegment.1 hc'.2
  have hcst : c ∈ treeSegment (P s) (P t) := by
    rw [mem_treeSegment, dist_comm (P s) c]
    linarith
  obtain ⟨r, hr, rfl⟩ := hT.fourPointCondition.treeSegment_subset_of_isPreconnected
    (isPreconnected_uIcc.image P hP) (mem_image_of_mem P left_mem_uIcc)
    (mem_image_of_mem P right_mem_uIcc) hcst
  have hmin : IsMinOn h (uIcc s t) r := isMinOn_iff.2 fun q hq ↦ by
    rw [hh r hr, hh q hq]
    linarith [hle q hq, Metric.gromovProduct_eq ρ (P s) (P t)]
  rw [hmin.codingMin_eq hr, hh r hr, hd]

namespace CodedTree

/-- **Coded points between two times in the same grid interval.** For the linear interpolation `g`
of `f 0, …, f n`, a point `p_g(r)`, with `r` between two times `s` and `t` of the grid interval
`[k / n, (k + 1) / n]`, is on the segment between `p_g(s)` and `p_g(t)`. (For `n = 0` the function
is constant, and all these points are the same.) -/
theorem proj_interpolate_mem_treeSegment {n k : ℕ} (f : ℕ → ℝ) {r s t : I}
    (hs : (n : ℝ) * s ∈ Icc (k : ℝ) (k + 1)) (ht : (n : ℝ) * t ∈ Icc (k : ℝ) (k + 1))
    (hr : (n : ℝ) * r ∈ uIcc ((n : ℝ) * s) (n * t)) :
    proj (interpolate n f) r ∈
      treeSegment (proj (interpolate n f) s) (proj (interpolate n f) t) := by
  have hr' := uIcc_subset_Icc hs ht hr
  have hadd : |(n : ℝ) * s - n * r| + |(n : ℝ) * r - n * t| = |(n : ℝ) * s - n * t| := by
    simpa only [mem_treeSegment, Real.dist_eq] using (Real.treeSegment_eq_uIcc _ _).ge hr
  simp only [mem_treeSegment, dist_proj]
  rw [codingDist_interpolate_of_mem_Icc f hs hr', codingDist_interpolate_of_mem_Icc f hr' ht,
    codingDist_interpolate_of_mem_Icc f hs ht, ← add_mul, hadd]

/-- **The ancestral order of a coded tree.** When `g` is smallest at `0`, `p_g(s)` is an ancestor
of `p_g(t)` in `T_g` rooted at `p_g(0)` exactly when `m_g(s, t) = g s`, that is, when `g` does not
go below `g s` between `s` and `t`. -/
theorem isAncestor_proj_iff {g : C(I, ℝ)} (h : ∀ u, g 0 ≤ g u) (s t : I) :
    RealTree.IsAncestor (root g) (proj g s) (proj g t) ↔ codingMin g s t = g s := by
  rw [RealTree.isAncestor_iff, mem_treeSegment, dist_root_proj h, dist_root_proj h, dist_proj,
    codingDist_def]
  constructor <;> intro <;> linarith

/-- If `r` is a time between `s` and `t` at which `g` attains its minimum there, and `g` does not go
below `g u` between `u` and `r`, then `g` does not go below `g u` between `u` and `s`. -/
private theorem codingMin_eq_of_codingMin_eq {g : C(I, ℝ)} {s t r u : I} (hr : r ∈ uIcc s t)
    (hgr : g r = codingMin g s t) (hur : codingMin g u r = g u) : codingMin g u s = g u := by
  have hrs : codingMin g r s = g r := le_antisymm (codingMin_le g left_mem_uIcc)
    (hgr ▸ codingMin_le_codingMin g (uIcc_subset_uIcc hr left_mem_uIcc))
  have hmin := min_codingMin_le_codingMin g u r s
  rw [hur, hrs, min_eq_left (hur ▸ codingMin_le g right_mem_uIcc)] at hmin
  exact le_antisymm (codingMin_le g left_mem_uIcc) hmin

/-- **Most recent common ancestors in a coded tree.** When `g` is smallest at `0`, and `r` is a time
between `s` and `t` at which `g` attains its minimum there, the segments from the root `ρ = p_g(0)`
satisfy `[[ρ, p_g(s)]] ∩ [[ρ, p_g(t)]] = [[ρ, p_g(r)]]`: `p_g(r)` is the most recent common
ancestor of `p_g(s)` and `p_g(t)`. -/
theorem treeSegment_inter_treeSegment {g : C(I, ℝ)} (h : ∀ u, g 0 ≤ g u) {s t r : I}
    (hr : r ∈ uIcc s t) (hgr : g r = codingMin g s t) :
    treeSegment (root g) (proj g s) ∩ treeSegment (root g) (proj g t) =
      treeSegment (root g) (proj g r) := by
  ext x
  obtain ⟨u, rfl⟩ := surjective_proj g x
  simp only [mem_inter_iff, ← RealTree.isAncestor_iff, isAncestor_proj_iff h]
  refine ⟨fun ⟨hs, ht⟩ ↦ ?_, fun hu ↦ ⟨codingMin_eq_of_codingMin_eq hr hgr hu,
    codingMin_eq_of_codingMin_eq (uIcc_comm s t ▸ hr) (codingMin_comm g s t ▸ hgr) hu⟩⟩
  -- `r` lies between `u` and `s` or between `u` and `t`, where `g` does not go below `g u`
  refine le_antisymm (codingMin_le g left_mem_uIcc) ?_
  rcases uIcc_subset_uIcc_union_uIcc hr with hr' | hr'
  · exact hs ▸ codingMin_le_codingMin g (uIcc_subset_uIcc left_mem_uIcc (uIcc_comm s u ▸ hr'))
  · exact ht ▸ codingMin_le_codingMin g (uIcc_subset_uIcc left_mem_uIcc hr')

end CodedTree

/-- **Distances to grid points.** For the linear interpolation `g` of `f 0, …, f n`, every time `s`
is at most as far from a given time `r`, for `d_g`, as some grid point `k / n`: one of the two ends
of the grid interval that contains `s`. (For `n = 0` the function is constant, all distances are `0`
and the only grid point is `0`.) -/
theorem exists_codingDist_interpolate_le {n : ℕ} (f : ℕ → ℝ) (s r : I) :
    ∃ k ≤ n, codingDist (interpolate n f) s r ≤
      codingDist (interpolate n f) (projIcc 0 1 zero_le_one ((k : ℝ) / n)) r := by
  have hsn : (n : ℝ) * s ≤ n := mul_le_of_le_one_right n.cast_nonneg s.property.2
  obtain ⟨hle, hlt⟩ := natCast_mul_mem_Ico_floor n s
  -- The time `s` is in the grid interval from `k` to `j`; if `s = 1`, both are `n`.
  set k := ⌊(n : ℝ) * s⌋₊
  set j := min (k + 1) n
  have hkn : k ≤ n := Nat.floor_le_of_le hsn
  have hjn : j ≤ n := min_le_right _ _
  have hsj : (n : ℝ) * s ≤ j := by simpa [j] using ⟨hlt.le, hsn⟩
  have hjk : (j : ℝ) ≤ k + 1 := by exact_mod_cast min_le_left (k + 1) n
  -- The point coded by `s` is on the segment between the points coded by the two ends.
  have hmem : CodedTree.proj (interpolate n f) s ∈
      treeSegment (CodedTree.proj _ (projIcc 0 1 zero_le_one ((k : ℝ) / n)))
        (CodedTree.proj _ (projIcc 0 1 zero_le_one ((j : ℝ) / n))) := by
    apply CodedTree.proj_interpolate_mem_treeSegment (k := k) <;>
      simp only [natCast_mul_projIcc_div hkn, natCast_mul_projIcc_div hjn]
    · simp
    · exact ⟨hle.trans hsj, hjk⟩
    · exact Icc_subset_uIcc ⟨hle, hsj⟩
  have h := (CodedTree.fourPointCondition _).dist_le_max_of_mem_treeSegment hmem
    (CodedTree.proj _ r)
  simp only [CodedTree.dist_proj, le_max_iff] at h
  exact h.elim (⟨k, hkn, ·⟩) (⟨j, hjn, ·⟩)

end TauCeti
