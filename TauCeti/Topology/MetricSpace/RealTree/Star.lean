/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.MetricSpace.Length.Dyadic
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# Star trees

The star tree with arms of lengths `ℓ i ≥ 0`, `i : ι`, is made of the segments `[0, ℓ i]` glued at
their origins, with the length metric: two points at distances `s` and `t` from the centre are at
distance `|s - t|` if they lie on the same arm and `s + t` otherwise. It is realized in the space
`ℓ¹(ι)`, as the set of points with at most one nonzero coordinate, the `i`-th one lying in
`[0, ℓ i]`. There may be infinitely many arms, or none, in which case only the centre remains.

Star trees are the simplest real trees with a branch point, and give explicit examples of trees, in
which the ends of two different arms `i` and `j` are at distance `ℓ i + ℓ j`.

## Main definitions

* `TauCeti.StarTree ℓ`: the star tree with arms of lengths `ℓ`.
* `TauCeti.StarTree.center ℓ`: its centre.
* `TauCeti.StarTree.arm i t`: the point of the arm `i` at distance `t` from the centre.
* `TauCeti.StarTree.leaf ℓ i`: the end of the arm `i`. It is the centre when `ℓ i = 0`.

## Main results

* `TauCeti.StarTree.dist_arm_arm` and `TauCeti.StarTree.dist_arm_arm_of_ne`: the distances. With
  `TauCeti.StarTree.exists_arm_eq`, which says that every point lies on an arm if there is one, they
  describe the metric space completely.
* `TauCeti.StarTree.center_mem_treeSegment_arm_arm`: the centre lies between any two points of
  different arms.
* `TauCeti.isRealTree_starTree`: a star tree is a real tree.
* `TauCeti.StarTree.instCompleteSpace`, and `TauCeti.StarTree.instCompactSpace` for finitely many
  arms.
-/

public section

noncomputable section

open Set Metric
open scoped NNReal

namespace TauCeti

variable {ι : Type*}

/-- The points of `ℓ¹(ι)` with at most one nonzero coordinate, the `i`-th one lying in
`[0, ℓ i]`. -/
private def carrier (ℓ : ι → ℝ≥0) : Set (lp (fun _ : ι ↦ ℝ) 1) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) (ℓ i)) ∧ Pairwise fun i j ↦ x i = 0 ∨ x j = 0}

/-- The **star tree** with arms of lengths `ℓ i`, `i : ι`: the points of `ℓ¹(ι)` with at most one
nonzero coordinate, the `i`-th one lying in `[0, ℓ i]`. It carries the distance of `ℓ¹(ι)`, which is
the length metric of the segments `[0, ℓ i]` glued at their origins. -/
def StarTree (ℓ : ι → ℝ≥0) : Type _ :=
  carrier ℓ

namespace StarTree

variable {ℓ : ι → ℝ≥0}

@[no_expose] instance : MetricSpace (StarTree ℓ) :=
  inferInstanceAs (MetricSpace (carrier ℓ))

instance : MeasurableSpace (StarTree ℓ) :=
  borel _

instance : BorelSpace (StarTree ℓ) :=
  ⟨rfl⟩

variable (ℓ) in
/-- The centre of a star tree, the common origin of its arms. -/
def center : StarTree ℓ :=
  ⟨0, fun i ↦ by simp, fun i j _ ↦ by simp⟩

instance : Nonempty (StarTree ℓ) :=
  ⟨center ℓ⟩

open Classical in
/-- The point of the arm `i` of a star tree at distance `t` from the centre. -/
def arm (i : ι) (t : Icc (0 : ℝ) (ℓ i)) : StarTree ℓ :=
  ⟨lp.single 1 i (t : ℝ), fun j ↦ by
    obtain rfl | h := eq_or_ne j i
    · simp
    · simp [h], fun j k hjk ↦ by
    obtain rfl | h := eq_or_ne j i
    · exact .inr (by simp [hjk.symm])
    · exact .inl (by simp [h])⟩

variable (ℓ) in
/-- The end of the arm `i` of a star tree. It is the centre when the arm has length `0`. -/
def leaf (i : ι) : StarTree ℓ :=
  arm i ⟨ℓ i, right_mem_Icc.2 (ℓ i).coe_nonneg⟩

/-- The defining formula for `leaf`. -/
theorem leaf_def (i : ι) : leaf ℓ i = arm i ⟨ℓ i, right_mem_Icc.2 (ℓ i).coe_nonneg⟩ :=
  (rfl)

/-- The distance of a star tree is the norm of the difference in `ℓ¹(ι)`. -/
private theorem dist_eq_norm_sub (x y : StarTree ℓ) : dist x y = ‖x.val - y.val‖ :=
  (Subtype.dist_eq x y).trans (dist_eq_norm _ _)

/-- Every arm starts at the centre. -/
@[simp]
theorem arm_zero (i : ι) (h : (0 : ℝ) ∈ Icc (0 : ℝ) (ℓ i)) : arm i ⟨0, h⟩ = center ℓ := by
  classical
  exact Subtype.ext (lp.single_zero _ _)

/-- Every point of a star tree with at least one arm lies on an arm. -/
theorem exists_arm_eq [Nonempty ι] (x : StarTree ℓ) : ∃ i t, arm i t = x := by
  classical
  obtain ⟨x, hx, h⟩ := x
  by_cases h0 : ∃ i, x i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    refine ⟨i, ⟨x i, hx i⟩, Subtype.ext <| lp.ext <| funext fun j ↦ ?_⟩
    obtain rfl | hj := eq_or_ne j i
    · simp [arm]
    · simp [arm, hj, (h hj).resolve_right hi]
  · push Not at h0
    refine ⟨Classical.arbitrary ι, ⟨0, by simp⟩, Subtype.ext <| lp.ext <| funext fun j ↦ ?_⟩
    simp [arm, h0 j]

/-- A star tree without arms is reduced to its centre. -/
instance [IsEmpty ι] : Subsingleton (StarTree ℓ) :=
  ⟨fun _ _ ↦ Subtype.ext <| lp.ext <| funext isEmptyElim⟩

/-- Two points of one arm are at distance the difference of their distances from the centre. -/
@[simp]
theorem dist_arm_arm (i : ι) (s t : Icc (0 : ℝ) (ℓ i)) :
    dist (arm i s) (arm i t) = |(s : ℝ) - t| := by
  classical
  rw [dist_eq_norm_sub, arm, arm, ← lp.single_sub, lp.norm_single one_pos, Real.norm_eq_abs]

/-- Each arm is embedded isometrically. -/
theorem isometry_arm (i : ι) : Isometry (arm (ℓ := ℓ) i) :=
  .of_dist_eq fun s t ↦ by rw [dist_arm_arm, Subtype.dist_eq, Real.dist_eq]

/-- The path between two points of different arms goes through the centre. -/
theorem dist_arm_arm_of_ne {i j : ι} (h : i ≠ j) (s : Icc (0 : ℝ) (ℓ i)) (t : Icc (0 : ℝ) (ℓ j)) :
    dist (arm i s) (arm j t) = s + t := by
  classical
  rw [dist_eq_norm_sub, arm, arm, lp.norm_single_sub_single_of_ne (by simp) h]
  simp [abs_of_nonneg s.property.1, abs_of_nonneg t.property.1]

/-- The point `arm i t` is at distance `t` from the centre. -/
@[simp]
theorem dist_center_arm (i : ι) (t : Icc (0 : ℝ) (ℓ i)) : dist (center ℓ) (arm i t) = t := by
  rw [← arm_zero i (left_mem_Icc.2 (ℓ i).coe_nonneg), dist_arm_arm, zero_sub, abs_neg,
    abs_of_nonneg t.property.1]

/-- The point `arm i t` is at distance `t` from the centre. -/
@[simp]
theorem dist_arm_center (i : ι) (t : Icc (0 : ℝ) (ℓ i)) : dist (arm i t) (center ℓ) = t := by
  rw [dist_comm, dist_center_arm]

/-- The only point of an arm at the centre is its origin. -/
@[simp]
theorem arm_eq_center_iff {i : ι} {t : Icc (0 : ℝ) (ℓ i)} : arm i t = center ℓ ↔ (t : ℝ) = 0 := by
  rw [← dist_eq_zero, dist_arm_center]

/-- The only point of an arm at its end is the one at the full length of the arm. -/
@[simp]
theorem arm_eq_leaf_iff {i : ι} {t : Icc (0 : ℝ) (ℓ i)} : arm i t = leaf ℓ i ↔ (t : ℝ) = ℓ i := by
  rw [leaf_def, (isometry_arm i).injective.eq_iff, Subtype.ext_iff]

/-- The end of an arm is at distance the length of the arm from the centre. -/
@[simp]
theorem dist_center_leaf (i : ι) : dist (center ℓ) (leaf ℓ i) = ℓ i := by
  rw [leaf_def, dist_center_arm]

/-- The end of an arm is at distance the length of the arm from the centre. -/
@[simp]
theorem dist_leaf_center (i : ι) : dist (leaf ℓ i) (center ℓ) = ℓ i := by
  rw [leaf_def, dist_arm_center]

/-- An arm ends at the centre exactly when it has length `0`. -/
@[simp]
theorem leaf_eq_center_iff {i : ι} : leaf ℓ i = center ℓ ↔ ℓ i = 0 := by
  rw [leaf_def, arm_eq_center_iff, NNReal.coe_eq_zero]

/-- The ends of two different arms are at distance the sum of the lengths of the arms. -/
theorem dist_leaf_leaf {i j : ι} (h : i ≠ j) : dist (leaf ℓ i) (leaf ℓ j) = ℓ i + ℓ j := by
  rw [leaf_def, leaf_def, dist_arm_arm_of_ne h]

/-- The centre of a star tree lies between any two points of different arms. -/
theorem center_mem_treeSegment_arm_arm {i j : ι} (h : i ≠ j) (s : Icc (0 : ℝ) (ℓ i))
    (t : Icc (0 : ℝ) (ℓ j)) : center ℓ ∈ treeSegment (arm i s) (arm j t) := by
  rw [mem_treeSegment, dist_arm_center, dist_center_arm, dist_arm_arm_of_ne h]

/-- The centre of a star tree lies between the ends of two different arms. -/
theorem center_mem_treeSegment_leaf_leaf {i j : ι} (h : i ≠ j) :
    center ℓ ∈ treeSegment (leaf ℓ i) (leaf ℓ j) := by
  rw [leaf_def, leaf_def]
  exact center_mem_treeSegment_arm_arm h _ _

/-- A star tree satisfies the four-point condition. -/
theorem fourPointCondition (ℓ : ι → ℝ≥0) : FourPointCondition (StarTree ℓ) where
  dist_add_dist_le_max x y z w := by
    classical
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [Subsingleton.elim y x, Subsingleton.elim z x, Subsingleton.elim w x]
    have hdist {i j : ι} (s : Icc (0 : ℝ) (ℓ i)) (t : Icc (0 : ℝ) (ℓ j)) :
        dist (arm i s) (arm j t) = if i = j then |(s : ℝ) - t| else s + t := by
      split_ifs with h
      · subst h; exact dist_arm_arm _ _ _
      · exact dist_arm_arm_of_ne h _ _
    obtain ⟨i, ⟨a, ha, -⟩, rfl⟩ := exists_arm_eq x
    obtain ⟨j, ⟨b, hb, -⟩, rfl⟩ := exists_arm_eq y
    obtain ⟨k, ⟨c, hc, -⟩, rfl⟩ := exists_arm_eq z
    obtain ⟨l, ⟨d, hd, -⟩, rfl⟩ := exists_arm_eq w
    simp only [hdist]
    clear hdist
    grind

/-- A star tree is complete. -/
instance instCompleteSpace : CompleteSpace (StarTree ℓ) := by
  have hcont (i : ι) : Continuous fun x : lp (fun _ : ι ↦ ℝ) 1 ↦ x i :=
    (lp.lipschitzWith_one_eval 1 i).continuous
  refine IsClosed.completeSpace_coe (s := carrier ℓ) (hs := ?_)
  simp only [carrier, Pairwise, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (hcont i)).inter <|
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      (isClosed_eq (hcont i) continuous_const).union (isClosed_eq (hcont j) continuous_const)

/-- A star tree with finitely many arms is compact. -/
instance instCompactSpace [Finite ι] : CompactSpace (StarTree ℓ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · infer_instance
  have hcont : Continuous fun p : Σ i, Icc (0 : ℝ) (ℓ i) ↦ arm (ℓ := ℓ) p.1 p.2 :=
    continuous_sigma fun i ↦ (isometry_arm i).continuous
  exact Function.Surjective.compactSpace hcont fun x ↦ Sigma.exists.2 (exists_arm_eq x)

/-- Any two points of a star tree have a midpoint, on the arm of the point farther from the
centre. -/
private theorem exists_midpoint (x y : StarTree ℓ) :
    ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨x, by simp [Subsingleton.elim y x]⟩
  obtain ⟨i, s, rfl⟩ := exists_arm_eq x
  obtain ⟨j, t, rfl⟩ := exists_arm_eq y
  obtain ⟨hs, hs'⟩ := s.property
  obtain ⟨ht, ht'⟩ := t.property
  obtain rfl | h := eq_or_ne i j
  · have h1 : (s : ℝ) - (s + t) / 2 = (s - t) / 2 := by ring
    have h2 : ((s : ℝ) + t) / 2 - t = (s - t) / 2 := by ring
    refine ⟨arm i ⟨(s + t) / 2, by constructor <;> linarith⟩, ?_, ?_⟩
    · rw [dist_arm_arm, dist_arm_arm, h1, abs_div, abs_two]
    · rw [dist_arm_arm, dist_arm_arm, h2, abs_div, abs_two]
  wlog hst : (t : ℝ) ≤ s generalizing i j
  · obtain ⟨m, hm, hm'⟩ := this j t i s ht ht' hs hs' h.symm (le_of_not_ge hst)
    exact ⟨m, by rw [dist_comm, hm', dist_comm], by rw [dist_comm, hm, dist_comm]⟩
  refine ⟨arm i ⟨(s - t) / 2, by constructor <;> linarith⟩, ?_, ?_⟩
  · rw [dist_arm_arm, dist_arm_arm_of_ne h, abs_of_nonneg (by linarith)]
    ring
  · rw [dist_arm_arm_of_ne h, dist_arm_arm_of_ne h]
    ring

/-- A star tree is a geodesic space. -/
instance instIsGeodesicSpace : IsGeodesicSpace (StarTree ℓ) :=
  .of_exists_midpoint exists_midpoint

end StarTree

/-- **Star trees are real trees**, whatever the number and the lengths of the arms. -/
theorem isRealTree_starTree (ℓ : ι → ℝ≥0) : IsRealTree (StarTree ℓ) :=
  isRealTree_iff_fourPointCondition.2 (StarTree.fourPointCondition ℓ)

end TauCeti
