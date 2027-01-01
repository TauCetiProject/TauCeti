/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CodedTree
import TauCeti.Topology.MetricSpace.Dilation
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter

/-!
# Gromov–Hausdorff distances between coded trees

For `a ≥ 0`, the tree `T_{a g}` coded by `a g` is the tree `T_g` with all distances multiplied by
`a` (a point for `a = 0`), since `d_{a g} = a d_g`. So the trees coded by two nonnegative multiples
of one function are at Gromov–Hausdorff distance exactly `|a - b| * diam T_g / 2`
(`ContinuousMap.ghDist_codedTree_smul_smul`), where `diam T_g` is the largest value of `d_g`
(`TauCeti.CodedTree.diam_univ`).

For two functions `g` and `h`, the form without roots of Le Gall's bound,
`TauCeti.ghDist_codedTree_le`, is `d_GH(T_g, T_h) ≤ 2 ‖g - h‖`. Adding a constant to `g` does not
change `T_g`, so the bound holds with `g + c - h` in place of `g - h`
(`ContinuousMap.ghDist_codedTree_le_two_mul_norm_add_const_sub`). When `g ≤ h`, the choice
`c = ‖h - g‖ / 2` halves the bound (`TauCeti.ghDist_codedTree_le_norm_sub_of_le`). In particular the
trees coded by `a g` and `b g`, for `g ≥ 0`, are at distance at most `|a - b| ‖g‖`
(`TauCeti.ghDist_codedTree_smul_smul_le`).

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311, Lemma 2.4,
  p. 276, for the bound `2 ‖g - h‖`, which he proves for the distance between rooted trees.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.MetricMeasure.ScaledGHDist`, theorem `ghDist_scaledMetric_scaledMetric_le_half`: an
  earlier formalization of the upper bound `|a - b| * diam X / 2` for two rescalings of a compact
  space `X` by positive factors.
-/

public section

open GromovHausdorff Set
open scoped unitInterval

namespace TauCeti

/-- **The Gromov–Hausdorff distance between multiples of a coded tree.** For `a, b ≥ 0`,
`d_GH(T_{a g}, T_{b g}) = |a - b| * diam T_g / 2`. -/
theorem _root_.ContinuousMap.ghDist_codedTree_smul_smul (g : C(I, ℝ)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ghDist (CodedTree (a • g)) (CodedTree (b • g)) =
      |a - b| * Metric.diam (univ : Set (CodedTree g)) / 2 := by
  -- a tree `T_h` with `d_h = c d_g` is parametrized by `[0, 1]` with the pseudometric `d_g`
  let P (h : C(I, ℝ)) (s : CodingPseudo g) : CodedTree h :=
    CodedTree.proj h ((CodingPseudo.equiv g).symm s)
  have hP (h : C(I, ℝ)) : DenseRange (P h) :=
    ((CodedTree.surjective_proj h).comp (CodingPseudo.equiv g).symm.surjective).denseRange
  have hdist {h : C(I, ℝ)} {c : ℝ} (hc : ∀ s t, codingDist h s t = c * codingDist g s t)
      (s t : CodingPseudo g) : dist (P h s) (P h t) = c * dist s t := by
    rw [CodedTree.dist_proj, hc, ← CodingPseudo.dist_equiv, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  rw [(hP g).diam_univ_eq_mul_of_dist_eq_mul (hdist fun _ _ ↦ (one_mul _).symm), one_mul]
  exact (hP _).ghDist_eq_abs_sub_mul_diam_div_two (hP _) (hdist (codingDist_smul ha g))
    (hdist (codingDist_smul hb g))

/-- **The bound without roots for comparable functions.** If `g ≤ h`, then
`d_GH(T_g, T_h) ≤ ‖h - g‖`, half of the bound for arbitrary functions. -/
theorem ghDist_codedTree_le_norm_sub_of_le {g h : C(I, ℝ)} (hgh : g ≤ h) :
    ghDist (CodedTree g) (CodedTree h) ≤ ‖h - g‖ := by
  have hnorm : ‖g + .const I (‖h - g‖ / 2) - h‖ ≤ ‖h - g‖ / 2 :=
    (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ by
      have h₁ := (h - g).apply_le_norm s
      have h₂ := ContinuousMap.le_def.1 hgh s
      rw [sub_apply] at h₁
      rw [Real.norm_eq_abs, abs_le, sub_apply, add_apply, ContinuousMap.const_apply]
      constructor <;> linarith
  linarith [g.ghDist_codedTree_le_two_mul_norm_add_const_sub h (‖h - g‖ / 2)]

/-- For a nonnegative function `g` and any factors `a` and `b`,
`d_GH(T_{a g}, T_{b g}) ≤ |a - b| * ‖g‖`. -/
theorem ghDist_codedTree_smul_smul_le {g : C(I, ℝ)} (hg : 0 ≤ g) (a b : ℝ) :
    ghDist (CodedTree (a • g)) (CodedTree (b • g)) ≤ |a - b| * ‖g‖ := by
  wlog hab : a ≤ b generalizing a b
  · rw [ghDist_comm, abs_sub_comm]
    exact this b a (le_of_not_ge hab)
  have hle : a • g ≤ b • g := ContinuousMap.le_def.2 fun s ↦ by
    simpa only [smul_apply] using smul_le_smul_of_nonneg_right hab (ContinuousMap.le_def.1 hg s)
  have h := ghDist_codedTree_le_norm_sub_of_le hle
  rwa [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm] at h

end TauCeti
