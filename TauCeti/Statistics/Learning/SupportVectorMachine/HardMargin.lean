/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AffineMargin

-- Proof-only: an inner product space is strictly convex, so the midpoint of two distinct vectors
-- of the same norm is shorter; closed half-spaces are convex.
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.InnerProductSpace.HalfSpace

/-!
# The hard-margin support vector machine

Let `x : ι → E` be a finite family of points of a real inner product space, with real labels
`y : ι → ℝ`. A pair `p = (w, b) : E × ℝ` is the affine classifier `z ↦ ⟪w, z⟫ + b`. The
hard-margin problem minimizes `‖w‖` over the pairs with `1 ≤ y i * (⟪w, x i⟫ + b)` for every `i`
(`TauCeti.hardFeasible`); a solution is a feasible pair of least weight norm
(`TauCeti.IsHardMarginSolution`). The points on the margin of `p`, where
`y i * (⟪w, x i⟫ + b) = 1`, form `TauCeti.marginSet x y p`: the support vectors of `p`.

For labels `±1` with both labels present, let `δ = TauCeti.classDistance x y` be the distance
between the convex hulls of the points labelled `1` and `-1`. This file proves that the problem is
feasible exactly when `δ > 0`, that it then has exactly one solution `p`, that `‖p.1‖ = 2 / δ`,
that each class has a point on the margin of `p`, and that among the pairs `(w, b)` with
`‖w‖ ≤ 1` the affine margin `TauCeti.affineMargin x y w b` takes its largest value `δ / 2`
(`TauCeti.isGreatest_affineMargin`) exactly at `p / ‖p.1‖`. So the norm minimization and the
maximum-margin problem have the same solution, up to scaling.

The lower bound `2 ≤ δ * ‖w‖` on the feasible set holds for arbitrary real labels, and any index
type, once both labels `1` and `-1` occur: a feasible `(w, b)` has `w ≠ 0` and satisfies
`2 ≤ ⟪w, u - v⟫` for `u` and `v` in the hulls of the two classes, since each hull lies in a closed
half-space. For a finite family with labels `±1`, a pair of affine margin `δ / 2` with `‖w‖ ≤ 1`
(`TauCeti.isGreatest_affineMargin`), scaled by `2 / δ`, is feasible of weight norm at most
`2 / δ`. The weight vector of a solution is unique for arbitrary real labels, since the feasible
set is convex and the norm of an inner product space is strictly convex. So is the offset when the
weight vector is nonzero: at the midpoint of two solutions with different offsets every constraint
holds strictly, and dividing that midpoint by its affine margin shortens its weight vector. The
same scaling puts a point of each class on the margin of a solution, for labels `±1`: otherwise
shifting the offset towards the class without one makes every constraint strict.

Both labels are needed for the uniqueness: with the single point `1` of `ℝ` labelled `1`, every
`(0, b)` with `1 ≤ b` is a solution.

This is the hard-margin problem of Shalev-Shwartz and Ben-David, *Understanding Machine
Learning*, (15.2) and Lemma 15.2, and of Mohri, Rostamizadeh and Talwalkar, *Foundations of
Machine Learning*, (5.5)–(5.7) and the uniqueness remark on p. 82. The uniqueness of the offset,
the margin points of both classes and the uniqueness of the maximizing pair are proved here.

## Main definitions

* `TauCeti.hardFeasible x y`: the pairs `(w, b)` with `1 ≤ y i * (⟪w, x i⟫ + b)` for every `i`.
* `TauCeti.IsHardMarginSolution x y p`: `p` is feasible and minimizes `‖w‖` on the feasible set.
* `TauCeti.classDistance x y`: the distance between the convex hulls of the points labelled `1`
  and `-1`.
* `TauCeti.marginSet x y p`: the indices `i` with `y i * (⟪w, x i⟫ + b) = 1`.

## Main results

* `TauCeti.convex_hardFeasible`: the feasible set is convex.
* `TauCeti.IsHardMarginSolution.fst_eq`: for arbitrary real labels, all solutions have the same
  weight vector.
* `TauCeti.IsHardMarginSolution.unique`: for arbitrary real labels, a solution with a nonzero
  weight vector is the only solution.
* `TauCeti.one_le_mul_inner_add_of_mem_hardFeasible`: a feasible `(w, b)` has
  `1 ≤ c * (⟪w, u⟫ + b)` for `u` in the convex hull of the points labelled `c`.
* `TauCeti.two_le_inner_of_mem_hardFeasible`: a feasible `(w, b)` has `2 ≤ ⟪w, u - v⟫` for `u`
  and `v` in the convex hulls of the points labelled `1` and `-1`.
* `TauCeti.two_le_classDistance_mul_norm`: if both labels `1` and `-1` occur, every feasible
  `(w, b)` has `2 ≤ δ * ‖w‖`.
* `TauCeti.hardFeasible_nonempty_iff`: for labels `±1`, both present, the problem is feasible
  exactly when `δ > 0`.
* `TauCeti.existsUnique_isHardMarginSolution`: for labels `±1`, both present, and `δ > 0`, the
  problem has exactly one solution.
* `TauCeti.IsHardMarginSolution.norm_fst_eq`: its weight vector has norm `2 / δ`.
* `TauCeti.IsHardMarginSolution.exists_mem_marginSet`: each class has a point on its margin.
* `TauCeti.IsHardMarginSolution.affineMargin_eq_iff`: among the pairs with `‖w‖ ≤ 1`, the affine
  margin is `δ / 2` exactly at the solution divided by its weight norm.
-/

public section

open Finset Metric Set
open scoped Pointwise RealInnerProductSpace

namespace TauCeti

section Seminormed

variable {ι : Type*} {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {y : ι → ℝ} {p q : E × ℝ}

/-! ### The feasible set and its solutions -/

/-- The feasible set of the hard-margin problem: the pairs `(w, b)` with
`1 ≤ y i * (⟪w, x i⟫ + b)` for every `i`. -/
def hardFeasible (x : ι → E) (y : ι → ℝ) : Set (E × ℝ) :=
  {p | ∀ i, 1 ≤ y i * (⟪p.1, x i⟫ + p.2)}

/-- A pair is feasible exactly when every constraint `1 ≤ y i * (⟪w, x i⟫ + b)` holds. -/
@[simp]
theorem mem_hardFeasible : p ∈ hardFeasible x y ↔ ∀ i, 1 ≤ y i * (⟪p.1, x i⟫ + p.2) :=
  Iff.rfl

/-- The feasible set of the hard-margin problem is convex: it is an intersection of closed
half-spaces of `E × ℝ`. -/
theorem convex_hardFeasible (x : ι → E) (y : ι → ℝ) : Convex ℝ (hardFeasible x y) := by
  intro p hp q hq a c ha hc hac
  rw [mem_hardFeasible] at hp hq ⊢
  intro i
  have key : y i * (⟪(a • p + c • q).1, x i⟫ + (a • p + c • q).2) =
      a * (y i * (⟪p.1, x i⟫ + p.2)) + c * (y i * (⟪q.1, x i⟫ + q.2)) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      inner_add_left, real_inner_smul_left]
    ring
  rw [key]
  nlinarith [hp i, hq i]

/-- For a nonempty family, a pair is feasible exactly when its affine margin is at least `1`. -/
theorem mem_hardFeasible_iff_one_le_affineMargin [Fintype ι] [Nonempty ι] :
    p ∈ hardFeasible x y ↔ 1 ≤ affineMargin x y p.1 p.2 := by
  rw [le_affineMargin_iff, mem_hardFeasible]

/-- A feasible pair has a nonzero weight vector as soon as some label is nonpositive and some
label is nonnegative: with `w = 0` the constraints read `1 ≤ y i * b`. -/
theorem fst_ne_zero_of_mem_hardFeasible (hp : p ∈ hardFeasible x y) {i j : ι} (hi : y i ≤ 0)
    (hj : 0 ≤ y j) : p.1 ≠ 0 := by
  intro h0
  have h1 := mem_hardFeasible.1 hp i
  have h2 := mem_hardFeasible.1 hp j
  rw [h0, inner_zero_left, zero_add] at h1 h2
  rcases le_or_gt 0 p.2 with hb | hb
  · linarith [mul_nonpos_of_nonpos_of_nonneg hi hb]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hj hb.le]

/-- A feasible pair has a nonzero weight vector if both labels `1` and `-1` occur. -/
private theorem fst_ne_zero_of_mem_hardFeasible_of_exists (hp : p ∈ hardFeasible x y)
    (hpos : ∃ i, y i = 1) (hneg : ∃ i, y i = -1) : p.1 ≠ 0 :=
  let ⟨_, hi⟩ := hpos
  let ⟨_, hj⟩ := hneg
  fst_ne_zero_of_mem_hardFeasible hp (hj.trans_le (by norm_num)) (zero_le_one.trans_eq hi.symm)

/-- `p` solves the hard-margin problem: it is feasible, and no feasible pair has a weight vector
of smaller norm. -/
def IsHardMarginSolution (x : ι → E) (y : ι → ℝ) (p : E × ℝ) : Prop :=
  p ∈ hardFeasible x y ∧ ∀ q ∈ hardFeasible x y, ‖p.1‖ ≤ ‖q.1‖

/-- The defining property of a hard-margin solution. -/
theorem isHardMarginSolution_iff :
    IsHardMarginSolution x y p ↔ p ∈ hardFeasible x y ∧ ∀ q ∈ hardFeasible x y, ‖p.1‖ ≤ ‖q.1‖ :=
  Iff.rfl

/-- A hard-margin solution is feasible. -/
theorem IsHardMarginSolution.mem_hardFeasible (h : IsHardMarginSolution x y p) :
    p ∈ hardFeasible x y :=
  h.1

/-- A hard-margin solution has a weight vector of norm at most that of every feasible pair. -/
theorem IsHardMarginSolution.norm_le (h : IsHardMarginSolution x y p) (hq : q ∈ hardFeasible x y) :
    ‖p.1‖ ≤ ‖q.1‖ :=
  h.2 q hq

/-- A feasible pair whose weight vector is no longer than that of a solution is a solution. -/
theorem IsHardMarginSolution.of_norm_le (h : IsHardMarginSolution x y p)
    (hq : q ∈ hardFeasible x y) (hle : ‖q.1‖ ≤ ‖p.1‖) : IsHardMarginSolution x y q :=
  ⟨hq, fun _ hr => hle.trans (h.norm_le hr)⟩

/-- The midpoint of two hard-margin solutions is feasible. -/
private theorem IsHardMarginSolution.midpoint_mem_hardFeasible (hp : IsHardMarginSolution x y p)
    (hq : IsHardMarginSolution x y q) : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ hardFeasible x y :=
  convex_hardFeasible x y hp.mem_hardFeasible hq.mem_hardFeasible (by norm_num) (by norm_num)
    (by norm_num)

/-! ### The distance between the classes -/

/-- The distance between the convex hulls `P` and `N` of the points labelled `1` and `-1`, as the
distance from the origin to `P - N`. If a class is absent, its hull is empty and the distance is
`0`. -/
noncomputable def classDistance (x : ι → E) (y : ι → ℝ) : ℝ :=
  infDist 0 (convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1}))

/-- The distance between the classes is the distance from the origin to the difference of the
convex hulls of the points labelled `1` and `-1`. -/
theorem classDistance_def (x : ι → E) (y : ι → ℝ) :
    classDistance x y =
      infDist 0 (convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1})) :=
  (rfl)

/-- The distance between the classes is nonnegative. -/
theorem classDistance_nonneg (x : ι → E) (y : ι → ℝ) : 0 ≤ classDistance x y :=
  infDist_nonneg

/-- **A class hull lies in a constraint half-space.** If `(w, b)` is feasible, then
`1 ≤ c * (⟪w, u⟫ + b)` for every `u` in the convex hull of the points labelled `c`. -/
theorem one_le_mul_inner_add_of_mem_hardFeasible (hp : p ∈ hardFeasible x y) {c : ℝ} {u : E}
    (hu : u ∈ convexHull ℝ (x '' {i | y i = c})) : 1 ≤ c * (⟪p.1, u⟫ + p.2) := by
  -- The points labelled `c` lie in the closed half-space `1 - c * b ≤ ⟪·, c • w⟫`.
  have h : 1 - c * p.2 ≤ ⟪u, c • p.1⟫ := by
    refine convexHull_min ?_ (convex_setOf_le_inner (c • p.1) _) hu
    rintro _ ⟨i, hi : y i = c, rfl⟩
    have hi' := mem_hardFeasible.1 hp i
    rw [Set.mem_ofPred_eq, real_inner_smul_right, real_inner_comm, ← hi]
    linarith
  rw [real_inner_smul_right, real_inner_comm] at h
  linarith

/-- **A feasible pair separates the hulls.** If `(w, b)` is feasible, then `2 ≤ ⟪w, z⟫` for every
`z = u - v` with `u` in the convex hull of the points labelled `1` and `v` in the convex hull of
the points labelled `-1`. The labels are arbitrary real numbers. -/
theorem two_le_inner_of_mem_hardFeasible (hp : p ∈ hardFeasible x y) {z : E}
    (hz : z ∈ convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1})) :
    2 ≤ ⟪p.1, z⟫ := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hz
  have hu' := one_le_mul_inner_add_of_mem_hardFeasible hp hu
  have hv' := one_le_mul_inner_add_of_mem_hardFeasible hp hv
  rw [inner_sub_right]
  linarith

/-! ### Support vectors -/

/-- The support vectors of the pair `p = (w, b)`: the indices `i` on its margin, where
`y i * (⟪w, x i⟫ + b) = 1`. -/
noncomputable def marginSet [Fintype ι] (x : ι → E) (y : ι → ℝ) (p : E × ℝ) : Finset ι :=
  {i | y i * (⟪p.1, x i⟫ + p.2) = 1}

/-- An index lies on the margin of `p = (w, b)` exactly when `y i * (⟪w, x i⟫ + b) = 1`. -/
@[simp]
theorem mem_marginSet [Fintype ι] {i : ι} :
    i ∈ marginSet x y p ↔ y i * (⟪p.1, x i⟫ + p.2) = 1 := by
  simp [marginSet]

end Seminormed

section Normed

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {y : ι → ℝ} {p q : E × ℝ}

/-! ### Uniqueness of the weight vector -/

/-- **Uniqueness of the weight vector.** All hard-margin solutions have the same weight vector,
for arbitrary real labels. -/
theorem IsHardMarginSolution.fst_eq (hp : IsHardMarginSolution x y p)
    (hq : IsHardMarginSolution x y q) : p.1 = q.1 := by
  by_contra hne
  have hle := hp.norm_le (hp.midpoint_mem_hardFeasible hq)
  have hlt := (norm_midpoint_lt_iff (le_antisymm (hp.norm_le hq.mem_hardFeasible)
    (hq.norm_le hp.mem_hardFeasible))).2 hne
  rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, ← smul_add] at hle
  exact hlt.not_ge hle

/-! ### The lower bound on the weight norm -/

/-- **Lower bound on the weight norm.** If both labels `1` and `-1` occur, every feasible pair
`(w, b)` satisfies `2 ≤ δ * ‖w‖`, where `δ` is the distance between the convex hulls of the two
classes. The other labels are arbitrary real numbers. -/
theorem two_le_classDistance_mul_norm (hp : p ∈ hardFeasible x y) (hpos : ∃ i, y i = 1)
    (hneg : ∃ i, y i = -1) : 2 ≤ classDistance x y * ‖p.1‖ := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have hw : 0 < ‖p.1‖ :=
    norm_pos_iff.2 (fst_ne_zero_of_mem_hardFeasible_of_exists hp ⟨i, hi⟩ ⟨j, hj⟩)
  have hne : (convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1})).Nonempty :=
    (Set.Nonempty.convexHull ⟨x i, mem_image_of_mem x hi⟩).sub
      (Set.Nonempty.convexHull ⟨x j, mem_image_of_mem x hj⟩)
  refine (div_le_iff₀ hw).1 ((le_infDist hne).2 fun z hz => ?_)
  rw [dist_zero_left, div_le_iff₀ hw]
  linarith [two_le_inner_of_mem_hardFeasible hp hz, real_inner_le_norm p.1 z]

/-- If both labels `1` and `-1` occur and the hard-margin problem is feasible, the convex hulls
of the two classes are at a positive distance. -/
theorem classDistance_pos_of_mem_hardFeasible (hp : p ∈ hardFeasible x y) (hpos : ∃ i, y i = 1)
    (hneg : ∃ i, y i = -1) : 0 < classDistance x y := by
  have h := two_le_classDistance_mul_norm hp hpos hneg
  refine (classDistance_nonneg x y).lt_of_ne fun h0 => ?_
  rw [← h0, zero_mul] at h
  norm_num at h

/-- If both labels `1` and `-1` occur, every feasible pair has a weight vector of norm at least
`2 / δ`, where `δ` is the distance between the convex hulls of the two classes. -/
theorem two_div_classDistance_le_norm (hp : p ∈ hardFeasible x y) (hpos : ∃ i, y i = 1)
    (hneg : ∃ i, y i = -1) : 2 / classDistance x y ≤ ‖p.1‖ := by
  rw [div_le_iff₀ (classDistance_pos_of_mem_hardFeasible hp hpos hneg), mul_comm]
  exact two_le_classDistance_mul_norm hp hpos hneg

/-- For a finite nonempty family, a pair `(w, b)` with `‖w‖ ≤ 1` and affine margin `r / 2 > 0`,
scaled by `2 / r`, is feasible with a weight vector of norm at most `2 / r`. -/
private theorem smul_mem_hardFeasible_and_norm_le [Fintype ι] [Nonempty ι] {w : E} {b r : ℝ}
    (hr : 0 < r) (hm : affineMargin x y w b = r / 2) (hw : ‖w‖ ≤ 1) :
    ((2 / r) • w, 2 / r * b) ∈ hardFeasible x y ∧ ‖(2 / r) • w‖ ≤ 2 / r := by
  have ht : 0 < 2 / r := by positivity
  refine ⟨?_, ?_⟩
  · rw [mem_hardFeasible_iff_one_le_affineMargin, affineMargin_smul_of_nonneg x y w b ht.le, hm]
    exact le_of_eq (by field_simp)
  · rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le hw

section Finite

variable [Finite ι]

/-! ### Existence and uniqueness of the solution -/

/-- For labels `±1` with both labels present and `δ > 0`, some feasible pair has a weight vector
of norm at most `2 / δ`: a pair of affine margin `δ / 2` with `‖w‖ ≤ 1`, scaled by `2 / δ`. -/
private theorem exists_mem_hardFeasible_norm_le (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hpos : ∃ i, y i = 1) (hneg : ∃ i, y i = -1) (hδ : 0 < classDistance x y) :
    ∃ p ∈ hardFeasible x y, ‖p.1‖ ≤ 2 / classDistance x y := by
  have := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := hpos
  have : Nonempty ι := ⟨i⟩
  obtain ⟨u, c, hu, hm⟩ := (isGreatest_affineMargin x y hy ⟨i, hi⟩ hneg).1
  rw [← classDistance_def] at hm
  obtain ⟨hq, hqn⟩ := smul_mem_hardFeasible_and_norm_le hδ hm hu
  exact ⟨_, hq, hqn⟩

/-- **Feasibility of the hard margin.** For labels `±1` with both labels present, the hard-margin
problem is feasible exactly when the convex hulls of the two classes are at a positive
distance. -/
theorem hardFeasible_nonempty_iff (hy : ∀ i, y i = 1 ∨ y i = -1) (hpos : ∃ i, y i = 1)
    (hneg : ∃ i, y i = -1) : (hardFeasible x y).Nonempty ↔ 0 < classDistance x y := by
  refine ⟨fun ⟨p, hp⟩ => classDistance_pos_of_mem_hardFeasible hp hpos hneg, fun hδ => ?_⟩
  obtain ⟨p, hp, -⟩ := exists_mem_hardFeasible_norm_le hy hpos hneg hδ
  exact ⟨p, hp⟩

/-- For labels `±1` with both labels present and the convex hulls of the two classes at a positive
distance, the hard-margin problem has a solution. -/
theorem exists_isHardMarginSolution (hy : ∀ i, y i = 1 ∨ y i = -1) (hpos : ∃ i, y i = 1)
    (hneg : ∃ i, y i = -1) (hδ : 0 < classDistance x y) : ∃ p, IsHardMarginSolution x y p := by
  obtain ⟨p, hp, hle⟩ := exists_mem_hardFeasible_norm_le hy hpos hneg hδ
  exact ⟨p, hp, fun q hq => hle.trans (two_div_classDistance_le_norm hq hpos hneg)⟩

/-- For labels `±1` with both labels present, the weight vector of a hard-margin solution has norm
`2 / δ`, where `δ` is the distance between the convex hulls of the two classes. -/
theorem IsHardMarginSolution.norm_fst_eq (h : IsHardMarginSolution x y p)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hpos : ∃ i, y i = 1) (hneg : ∃ i, y i = -1) :
    ‖p.1‖ = 2 / classDistance x y := by
  obtain ⟨q, hq, hle⟩ := exists_mem_hardFeasible_norm_le hy hpos hneg
    (classDistance_pos_of_mem_hardFeasible h.mem_hardFeasible hpos hneg)
  exact le_antisymm ((h.norm_le hq).trans hle)
    (two_div_classDistance_le_norm h.mem_hardFeasible hpos hneg)

/-- If every constraint holds strictly at a pair `(w, b)` with `w ≠ 0`, then some feasible pair
has a shorter weight vector: the pair divided by its affine margin, or `(0, 0)` for an empty
family. -/
private theorem exists_mem_hardFeasible_norm_lt {w : E} {b : ℝ} (hw : w ≠ 0)
    (h : ∀ i, 1 < y i * (⟪w, x i⟫ + b)) : ∃ q ∈ hardFeasible x y, ‖q.1‖ < ‖w‖ := by
  have := Fintype.ofFinite ι
  cases isEmpty_or_nonempty ι
  · exact ⟨0, fun i => isEmptyElim i, by simpa using hw⟩
  have hm : 1 < affineMargin x y w b := lt_affineMargin_iff.2 h
  have hm0 : 0 < affineMargin x y w b := zero_lt_one.trans hm
  refine ⟨((affineMargin x y w b)⁻¹ • w, (affineMargin x y w b)⁻¹ * b), ?_, ?_⟩
  · rw [mem_hardFeasible_iff_one_le_affineMargin,
      affineMargin_smul_of_nonneg x y w b (inv_nonneg.2 hm0.le), inv_mul_cancel₀ hm0.ne']
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hm0.le]
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 hw) (inv_lt_one_of_one_lt₀ hm)

/-- **Uniqueness of the hard-margin solution.** Two hard-margin solutions with a nonzero weight
vector are equal, for arbitrary real labels. -/
theorem IsHardMarginSolution.unique (hp : IsHardMarginSolution x y p)
    (hq : IsHardMarginSolution x y q) (hw : p.1 ≠ 0) : p = q := by
  have hpq := hp.fst_eq hq
  refine Prod.ext hpq (by_contra fun hne => ?_)
  have hmid := hp.midpoint_mem_hardFeasible hq
  have hmid1 : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q).1 = p.1 := by
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, ← hpq, ← add_smul]
    norm_num
  have hsol := hp.of_norm_le hmid (congrArg norm hmid1).le
  have hstrict : ∀ i, 1 < y i * (⟪((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q).1, x i⟫ +
      ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q).2) := fun i => by
    have h₁ := TauCeti.mem_hardFeasible.1 hp.mem_hardFeasible i
    have h₂ := TauCeti.mem_hardFeasible.1 hq.mem_hardFeasible i
    rw [← hpq] at h₂
    rw [hmid1, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
    -- The two values differ by `y i * (p.2 - q.2)`, which is nonzero: `y i = 0` is infeasible.
    have hyi : y i ≠ 0 := by
      rintro h0
      rw [h0, zero_mul] at h₁
      norm_num at h₁
    have hdiff : y i * (p.2 - q.2) ≠ 0 := mul_ne_zero hyi (sub_ne_zero.2 hne)
    rcases hdiff.lt_or_gt with hlt | hlt <;> nlinarith
  obtain ⟨r, hr, hlt⟩ := exists_mem_hardFeasible_norm_lt (hmid1 ▸ hw) hstrict
  exact hlt.not_ge (hsol.norm_le hr)

/-- **The hard-margin problem has a unique solution.** For labels `±1` with both labels present
and the convex hulls of the two classes at a positive distance, the hard-margin problem has
exactly one solution. -/
theorem existsUnique_isHardMarginSolution (hy : ∀ i, y i = 1 ∨ y i = -1) (hpos : ∃ i, y i = 1)
    (hneg : ∃ i, y i = -1) (hδ : 0 < classDistance x y) : ∃! p, IsHardMarginSolution x y p := by
  obtain ⟨p, hp⟩ := exists_isHardMarginSolution hy hpos hneg hδ
  exact ⟨p, hp, fun _ hq => hq.unique hp
    (fst_ne_zero_of_mem_hardFeasible_of_exists hq.mem_hardFeasible hpos hneg)⟩

end Finite

section Fintype

variable [Fintype ι]

/-! ### Margin points of a solution -/

/-- **Margin points of both classes.** For labels `±1` with both labels present, every class has
a point on the margin of a hard-margin solution: for each index `j` some `i` with the label of `j`
lies in the margin set. -/
theorem IsHardMarginSolution.exists_mem_marginSet (h : IsHardMarginSolution x y p)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hpos : ∃ i, y i = 1) (hneg : ∃ i, y i = -1) (j : ι) :
    ∃ i, y i = y j ∧ i ∈ marginSet x y p := by
  have hw : p.1 ≠ 0 := fst_ne_zero_of_mem_hardFeasible_of_exists h.mem_hardFeasible hpos hneg
  have hfeas := TauCeti.mem_hardFeasible.1 h.mem_hardFeasible
  -- A point `k` of the class of `j` with the least value of `y k * (⟪w, x k⟫ + b)`.
  obtain ⟨k, hk, hmin⟩ := exists_min_image ({i | y i = y j} : Finset ι)
    (fun i => y i * (⟪p.1, x i⟫ + p.2)) ⟨j, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmin
  refine ⟨k, hk, mem_marginSet.2 ((hfeas k).antisymm' ?_)⟩
  by_contra hlt
  rw [not_le] at hlt
  -- Otherwise lowering the offset by `y j * ε / 2` makes every constraint strict.
  set ε := y k * (⟪p.1, x k⟫ + p.2) - 1
  obtain ⟨r, hr, hrlt⟩ := exists_mem_hardFeasible_norm_lt (x := x) (y := y) (b := p.2 - y j * ε / 2)
    hw fun i => by
      have hsplit : y i * (⟪p.1, x i⟫ + (p.2 - y j * ε / 2)) =
          y i * (⟪p.1, x i⟫ + p.2) - y i * y j * ε / 2 := by ring
      rw [hsplit]
      by_cases hij : y i = y j
      · have hyy : y i * y j = 1 := by grind
        rw [hyy]
        linarith [hmin i hij]
      · have hyy : y i * y j = -1 := by grind
        rw [hyy]
        linarith [hfeas i]
  exact hrlt.not_ge (h.norm_le hr)

/-- A hard-margin solution has affine margin `1`, for labels `±1` with both labels present. -/
theorem IsHardMarginSolution.affineMargin_eq_one [Nonempty ι] (h : IsHardMarginSolution x y p)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hpos : ∃ i, y i = 1) (hneg : ∃ i, y i = -1) :
    affineMargin x y p.1 p.2 = 1 := by
  obtain ⟨i, -, hi⟩ := h.exists_mem_marginSet hy hpos hneg (Classical.arbitrary ι)
  exact le_antisymm (mem_marginSet.1 hi ▸ affineMargin_le x y p.1 p.2 i)
    (mem_hardFeasible_iff_one_le_affineMargin.1 h.mem_hardFeasible)

/-- **The hard margin solves the maximum-margin problem.** For labels `±1` with both labels
present, let `p` be the hard-margin solution and `δ` the distance between the convex hulls of the
two classes. Among the pairs `(w, b)` with `‖w‖ ≤ 1`, whose affine margins are at most `δ / 2`
(`TauCeti.isGreatest_affineMargin`), the affine margin equals `δ / 2` exactly at `p / ‖p.1‖`. -/
theorem IsHardMarginSolution.affineMargin_eq_iff [Nonempty ι] (h : IsHardMarginSolution x y p)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hpos : ∃ i, y i = 1) (hneg : ∃ i, y i = -1) {w : E} {b : ℝ}
    (hw : ‖w‖ ≤ 1) :
    affineMargin x y w b = classDistance x y / 2 ↔ w = ‖p.1‖⁻¹ • p.1 ∧ b = ‖p.1‖⁻¹ * p.2 := by
  have hδ := classDistance_pos_of_mem_hardFeasible h.mem_hardFeasible hpos hneg
  have hn := h.norm_fst_eq hy hpos hneg
  have hinv : ‖p.1‖⁻¹ = classDistance x y / 2 := by rw [hn, inv_div]
  refine ⟨fun hm => ?_, ?_⟩
  · -- Scaled by `2 / δ`, the pair `(w, b)` is feasible with weight norm at most `2 / δ`, so it is
    -- a solution, hence the solution `p`.
    obtain ⟨hq, hqn⟩ := smul_mem_hardFeasible_and_norm_le hδ hm hw
    have hsol := h.of_norm_le hq (hqn.trans_eq hn.symm)
    have hp0 := fst_ne_zero_of_mem_hardFeasible_of_exists h.mem_hardFeasible hpos hneg
    have hc : classDistance x y / 2 * (2 / classDistance x y) = 1 := by field_simp
    rw [hinv, h.unique hsol hp0]
    simp [smul_smul, ← mul_assoc, hc]
  · rintro ⟨rfl, rfl⟩
    rw [affineMargin_smul_of_nonneg x y _ _ (inv_nonneg.2 (norm_nonneg _)),
      h.affineMargin_eq_one hy hpos hneg, mul_one, hinv]

end Fintype

end Normed

end TauCeti
