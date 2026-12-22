/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.CodedTree
public import TauCeti.Topology.UnitInterval.Rotate
import TauCeti.MeasureTheory.Constructions.UnitInterval.Rotate

/-!
# Re-rooting coded trees

Let `g` be a continuous function on `I = [0, 1]` that is smallest at `0` and takes the same value at
`1`, such as an excursion (`g ≥ 0` and `g 0 = g 1 = 0`). Equivalently, `d_g(0, 1) = 0`: the
projection `p_g : I → T_g` onto the tree coded by `g` is a loop. Starting this loop at a time `u`
instead of `0`, and recording the distance to the new starting point `p_g(u)`, gives the function
`g'(s) = d_g(u, {u + s}) = g u + g {u + s} - 2 m_g(u, {u + s})`, where `{x}` is the fractional part.
It is a nonnegative continuous function vanishing at `0` and `1`, and
`d_{g'}(s, t) = d_g({u + s}, {u + t})`. So `p_{g'}(s) ↦ p_g({u + s})` is an isometry of `T_{g'}`
onto `T_g` that sends the root of `T_{g'}` to `p_g(u)`, and it sends the mass measure to the mass
measure because rotations of `[0, 1]` preserve Lebesgue measure. Every point of `T_g` can therefore
be made the root of a tree coded by an excursion.

## Main declarations

* `TauCeti.reroot g hg u`: the coding function `s ↦ d_g(u, {u + s})` of the re-rooted tree.
* `TauCeti.codingDist_reroot`: `d_{g'}(s, t) = d_g({u + s}, {u + t})`.
* `TauCeti.reroot_reroot`: re-rooting twice is re-rooting once, at the sum of the two times.
* `TauCeti.CodedTree.rerootIsometryEquiv g hg u`: the isometry of `T_{g'}` onto `T_g`, with
  `TauCeti.CodedTree.rerootIsometryEquiv_root` for the root and
  `TauCeti.CodedTree.measurePreserving_rerootIsometryEquiv` for the mass measure.

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311,
  Lemma 2.3, p. 273.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, Lemma 3.3, p. 18.
-/

public section

open MeasureTheory Set unitInterval

namespace TauCeti

variable {g : C(I, ℝ)}

/-- When `d_g(0, 1) = 0`, the projection `p_g` is a loop. -/
theorem CodedTree.proj_zero_eq_proj_one (hg : codingDist g 0 1 = 0) : proj g 0 = proj g 1 :=
  (proj_eq_proj_iff g 0 1).2 hg

/-- When `d_g(0, 1) = 0`, the projection `p_g` started at the time `u` is continuous. -/
theorem CodedTree.continuous_proj_rotate (hg : codingDist g 0 1 = 0) (u : I) :
    Continuous fun s ↦ proj g (rotate u s) :=
  (Continuous.comp_rotate (f := fun _ : I ↦ proj g) ((continuous_proj g).comp continuous_snd)
    fun _ ↦ proj_zero_eq_proj_one hg).comp (f := fun s ↦ (u, u, s)) (by fun_prop)

/-- The coding function of the tree `T_g` re-rooted at `p_g(u)`: the distance
`s ↦ d_g(u, {u + s})` to the time `u` along the rotation by `u`. The hypothesis `d_g(0, 1) = 0`
says that `g` is smallest at `0` and that `g 0 = g 1`
(`TauCeti.codingDist_zero_one_eq_zero_iff`). -/
noncomputable def reroot (g : C(I, ℝ)) (hg : codingDist g 0 1 = 0) (u : I) : C(I, ℝ) where
  toFun s := codingDist g u (rotate u s)
  continuous_toFun := by
    simp only [← CodedTree.dist_proj]
    exact continuous_const.dist (CodedTree.continuous_proj_rotate hg u)

/-- The values of the coding function of the re-rooted tree. -/
theorem reroot_apply (hg : codingDist g 0 1 = 0) (u s : I) :
    reroot g hg u s = codingDist g u (rotate u s) :=
  (rfl)

/-- The coding function of the re-rooted tree is nonnegative. -/
theorem reroot_nonneg (hg : codingDist g 0 1 = 0) (u s : I) : 0 ≤ reroot g hg u s := by
  rw [reroot_apply]
  exact codingDist_nonneg g _ _

/-- The coding function of the re-rooted tree vanishes at `0`. -/
@[simp]
theorem reroot_apply_zero (hg : codingDist g 0 1 = 0) (u : I) : reroot g hg u 0 = 0 := by
  rw [reroot_apply, ← CodedTree.dist_proj,
    apply_rotate_zero_right (CodedTree.proj_zero_eq_proj_one hg), dist_self]

/-- The coding function of the re-rooted tree vanishes at `1`. -/
@[simp]
theorem reroot_apply_one (hg : codingDist g 0 1 = 0) (u : I) : reroot g hg u 1 = 0 := by
  rw [reroot_apply, ← CodedTree.dist_proj,
    apply_rotate_one_right (CodedTree.proj_zero_eq_proj_one hg), dist_self]

/-- Re-rooting at the root only subtracts `g 0`, so a coding function with `g 0 = 0` is
unchanged. -/
theorem reroot_zero_apply (hg : codingDist g 0 1 = 0) (s : I) :
    reroot g hg 0 s = g s - g 0 := by
  rw [reroot_apply, ← CodedTree.dist_proj,
    apply_rotate_zero_left (CodedTree.proj_zero_eq_proj_one hg), ← CodedTree.root_def,
    CodedTree.dist_root_proj ((codingDist_zero_one_eq_zero_iff g).1 hg).1]

/-- Between the times `s` and `t`, the projection started at the time `u` is nowhere closer to
`p_g(u)` than the Gromov product at `p_g(u)` of its values at `s` and `t`. -/
private theorem gromovProduct_proj_rotate_le (hg : codingDist g 0 1 = 0) (u : I) {s r t : I}
    (hsr : s ≤ r) (hrt : r ≤ t) :
    Metric.gromovProduct (CodedTree.proj g u) (CodedTree.proj g (rotate u s))
        (CodedTree.proj g (rotate u t)) ≤
      dist (CodedTree.proj g u) (CodedTree.proj g (rotate u r)) := by
  -- `p_g({u + a})` is the image of `u + a` or, after the time `1`, of `u + a - 1`
  have hrep (a : I) : ∃ x : I, CodedTree.proj g (rotate u a) = CodedTree.proj g x ∧
      ((u : ℝ) + a ≤ 1 ∧ (x : ℝ) = u + a ∨ 1 < (u : ℝ) + a ∧ (x : ℝ) = u + a - 1) := by
    have hloop := CodedTree.proj_zero_eq_proj_one hg
    rcases le_or_gt ((u : ℝ) + a) 1 with ha | ha
    · exact ⟨_, apply_rotate_of_add_le_one hloop ha, .inl ⟨ha, rfl⟩⟩
    · exact ⟨_, apply_rotate_of_one_le_add hloop ha.le, .inr ⟨ha, rfl⟩⟩
  obtain ⟨x, hx, hx'⟩ := hrep s
  obtain ⟨z, hz, hz'⟩ := hrep r
  obtain ⟨y, hy, hy'⟩ := hrep t
  simp only [hx, hy, hz, Metric.gromovProduct_eq, CodedTree.dist_proj]
  -- the times `u, x, z, y` are in this cyclic order, so `u` and `z` are paired across `x` and `y`
  have h : (u ≤ x ∧ x ≤ z ∧ z ≤ y) ∨ (y ≤ u ∧ u ≤ x ∧ x ≤ z) ∨ (z ≤ y ∧ y ≤ u ∧ u ≤ x) ∨
      (x ≤ z ∧ z ≤ y ∧ y ≤ u) := by
    have hs := nonneg s
    have ht := le_one t
    simp only [← Subtype.coe_le_coe] at hsr hrt ⊢
    rcases hx' with ⟨_, hx'⟩ | ⟨_, hx'⟩ <;> rcases hz' with ⟨_, hz'⟩ | ⟨_, hz'⟩ <;>
      rcases hy' with ⟨_, hy'⟩ | ⟨_, hy'⟩ <;> rw [hx', hz', hy']
    · left; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · right; left; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · linarith
    · right; right; left; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · linarith
    · linarith
    · linarith
    · right; right; right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have htri := codingDist_triangle g x z y
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    have hmax := codingDist_add_codingDist_eq_max_of_le g h₁ h₂ h₃ <;>
    have hle₁ := hmax.ge.trans' (le_max_left _ _) <;>
    have hle₂ := hmax.ge.trans' (le_max_right _ _) <;>
    linarith [codingDist_comm g u x, codingDist_comm g u y, codingDist_comm g u z,
      codingDist_comm g x y, codingDist_comm g x z, codingDist_comm g y z]

/-- **The distance of the re-rooted tree** (Le Gall, Lemma 2.3): with `g' = reroot g hg u`,
`d_{g'}(s, t) = d_g({u + s}, {u + t})`. -/
theorem codingDist_reroot (hg : codingDist g 0 1 = 0) (u s t : I) :
    codingDist (reroot g hg u) s t = codingDist g (rotate u s) (rotate u t) := by
  wlog hst : s ≤ t generalizing s t
  · rw [codingDist_comm, this t s (le_of_not_ge hst), codingDist_comm]
  rw [← CodedTree.dist_proj g]
  refine ((isRealTree_codedTree g).codingDist_eq_dist_iff (ρ := CodedTree.proj g u)
    (CodedTree.continuous_proj_rotate hg u).continuousOn
    fun r _ ↦ by rw [reroot_apply, CodedTree.dist_proj]).2 fun r hr ↦ ?_
  rw [uIcc_of_le hst] at hr
  exact gromovProduct_proj_rotate_le hg u hr.1 hr.2

/-- The re-rooted coding function satisfies the hypothesis under which it can be re-rooted. -/
@[simp]
theorem codingDist_reroot_zero_one (hg : codingDist g 0 1 = 0) (u : I) :
    codingDist (reroot g hg u) 0 1 = 0 :=
  (codingDist_zero_one_eq_zero_iff _).2 ⟨fun s ↦ by simpa using reroot_nonneg hg u s, by simp⟩

/-- Re-rooting at the time `u`, and then at the time `v` of the new tree, is re-rooting at the time
`{u + v}`. -/
theorem reroot_reroot (hg : codingDist g 0 1 = 0) (u v : I) :
    reroot (reroot g hg u) (codingDist_reroot_zero_one hg u) v = reroot g hg (rotate u v) := by
  ext s
  rw [reroot_apply, codingDist_reroot, reroot_apply, rotate_assoc]

namespace CodedTree

/-- **Re-rooting a coded tree** (Le Gall, Lemma 2.3): the isometry `p_{g'}(s) ↦ p_g({u + s})` of the
tree coded by `g' = reroot g hg u` onto `T_g`. -/
noncomputable def rerootIsometryEquiv (g : C(I, ℝ)) (hg : codingDist g 0 1 = 0) (u : I) :
    CodedTree (reroot g hg u) ≃ᵢ CodedTree g :=
  isometryEquiv _ (fun s ↦ proj g (rotate u s))
    (fun s t ↦ by rw [dist_proj, codingDist_reroot])
    (range_eq_univ.1 ((range_comp_rotate (proj_zero_eq_proj_one hg) u).trans
      (surjective_proj g).range_eq))

/-- The re-rooting isometry sends `p_{g'}(s)` to `p_g({u + s})`. -/
@[simp]
theorem rerootIsometryEquiv_proj (hg : codingDist g 0 1 = 0) (u s : I) :
    rerootIsometryEquiv g hg u (proj _ s) = proj g (rotate u s) :=
  isometryEquiv_proj ..

/-- The re-rooting isometry sends the root to `p_g(u)`. -/
@[simp]
theorem rerootIsometryEquiv_root (hg : codingDist g 0 1 = 0) (u : I) :
    rerootIsometryEquiv g hg u (root _) = proj g u :=
  (isometryEquiv_root ..).trans (apply_rotate_zero_right (proj_zero_eq_proj_one hg) u)

/-- The re-rooting isometry sends the mass measure to the mass measure. -/
theorem measurePreserving_rerootIsometryEquiv (hg : codingDist g 0 1 = 0) (u : I) :
    MeasurePreserving (rerootIsometryEquiv g hg u) (mass (reroot g hg u) : Measure _)
      (mass g : Measure _) := by
  have he := (rerootIsometryEquiv g hg u).continuous.measurable
  refine ⟨he, ?_⟩
  have hcomp : rerootIsometryEquiv g hg u ∘ proj (reroot g hg u) = proj g ∘ rotate u :=
    funext fun s ↦ rerootIsometryEquiv_proj hg u s
  rw [coe_mass, coe_mass, Measure.map_map he (continuous_proj _).measurable, hcomp,
    ← Measure.map_map (continuous_proj g).measurable (measurable_rotate u),
    (measurePreserving_rotate u).map_eq]

end CodedTree

end TauCeti
