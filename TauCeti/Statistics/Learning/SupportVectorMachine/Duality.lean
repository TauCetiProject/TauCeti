/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HardMargin
public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic

-- Proof-only: a theorem of the alternative for convex sets, and weighted sums of affine functions.
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.InnerProductSpace.LinearCombination

/-!
# Lagrangian duality for the hard-margin support vector machine

Let `x : ι → E` be a finite family of points of a real inner product space with arbitrary real
labels `y : ι → ℝ`. The hard-margin problem minimizes `‖w‖² / 2` over the pairs `(w, b)` with
`1 ≤ y i * (⟪w, x i⟫ + b)` for every `i` (`TauCeti.hardFeasible`). Its Lagrangian dual maximizes
`∑ i, α i - ‖∑ i, (α i * y i) • x i‖² / 2` (`TauCeti.dualObjective`) over the `α ≥ 0` with
`∑ i, α i * y i = 0` (`TauCeti.dualFeasible`).

Everything rests on one identity: for `∑ i, α i * y i = 0` and any pair `(w, b)`, with
`v = ∑ i, (α i * y i) • x i`,
`‖w‖² / 2 - dualObjective x y α = ‖w - v‖² / 2 + ∑ i, α i * (y i * (⟪w, x i⟫ + b) - 1)`.
For feasible `(w, b)` and `α` both terms on the right are nonnegative, which is weak duality, and
they vanish together exactly when `α` is a multiplier vector of `(w, b)`
(`TauCeti.IsMarginMultiplier`). Since every solution has a multiplier vector, by the support-vector
theorem, there is no duality gap, and the dual maximizers are the multiplier vectors of the
solution.

An infeasible problem has an unbounded dual. By a theorem of the alternative, if no pair is feasible
then `0` is a convex combination of the points `(y i • x i, y i)` of `E × ℝ`; its weights, scaled by
`t ≥ 0`, are dual feasible of dual value `t`. For example, the points `1, 1` of `ℝ` labelled `1, -1`
admit no feasible pair, and `α = (t, t)` has dual value `2 * t`.

## Main definitions

* `TauCeti.dualObjective x y`: the dual objective
  `α ↦ ∑ i, α i - ‖∑ i, (α i * y i) • x i‖ ^ 2 / 2`.
* `TauCeti.dualFeasible y`: the dual feasible set, the `α ≥ 0` with `∑ i, α i * y i = 0`.

## Main results

* `TauCeti.dualObjective_eq_sum_sub_sum_inner`: the dual objective depends on the points only
  through their Gram matrix; `TauCeti.kernelDual_eq_dualObjective` identifies the dual objective of
  the kernel support vector machine with that of the kernel functions at the sample points.
* `TauCeti.norm_sq_div_two_sub_dualObjective`: the duality identity.
* `TauCeti.dualObjective_le_norm_sq_div_two`: weak duality.
* `TauCeti.dualObjective_eq_norm_sq_div_two_iff`: a feasible pair and a dual feasible `α` have
  equal values exactly when `α` is a multiplier vector of the pair.
* `TauCeti.IsHardMarginSolution.isGreatest_dualObjective`: strong duality, the largest dual value is
  `‖w‖² / 2` for every solution `(w, b)`.
* `TauCeti.hardFeasible_eq_empty_iff_exists_mem_dualFeasible`: a theorem of the alternative, the
  constraints are infeasible exactly when some dual feasible `α` with `∑ i, α i = 1` has
  `∑ i, (α i * y i) • x i = 0`.
* `TauCeti.hardFeasible_nonempty_iff_bddAbove_dualObjective`: the hard-margin problem is feasible
  exactly when the dual objective is bounded above on the dual feasible set.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, §5.2.3, (5.12)–(5.14), p. 84, and (5.18)–(5.19), p. 85.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, §15.4, (15.8)–(15.11), pp. 211–212.
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The dual feasible set -/

/-- The dual feasible set of the hard-margin problem: the `α ≥ 0` with `∑ i, α i * y i = 0`. It
depends on the labels only. -/
def dualFeasible (y : ι → ℝ) : Set (ι → ℝ) :=
  {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i * y i = 0}

/-- Membership in the dual feasible set. -/
@[simp]
theorem mem_dualFeasible {y α : ι → ℝ} :
    α ∈ dualFeasible y ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i * y i = 0 :=
  Iff.rfl

/-- The zero vector is dual feasible. -/
theorem zero_mem_dualFeasible (y : ι → ℝ) : 0 ∈ dualFeasible y := by
  simp

/-- A nonnegative multiple of a dual feasible vector is dual feasible. -/
theorem smul_mem_dualFeasible {y α : ι → ℝ} (hα : α ∈ dualFeasible y) {t : ℝ} (ht : 0 ≤ t) :
    t • α ∈ dualFeasible y := by
  rw [mem_dualFeasible] at hα ⊢
  refine ⟨fun i => mul_nonneg ht (hα.1 i), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hα.2, mul_zero]

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {y α : ι → ℝ} {p : E × ℝ}

/-! ### The dual objective -/

/-- The dual objective `∑ i, α i - ‖∑ i, (α i * y i) • x i‖ ^ 2 / 2` of the hard-margin problem. -/
noncomputable def dualObjective (x : ι → E) (y α : ι → ℝ) : ℝ :=
  ∑ i, α i - ‖∑ i, (α i * y i) • x i‖ ^ 2 / 2

/-- Unfolding the dual objective. -/
theorem dualObjective_def (x : ι → E) (y α : ι → ℝ) :
    dualObjective x y α = ∑ i, α i - ‖∑ i, (α i * y i) • x i‖ ^ 2 / 2 :=
  (rfl)

/-- The dual objective vanishes at `0`. -/
@[simp]
theorem dualObjective_zero (x : ι → E) (y : ι → ℝ) : dualObjective x y 0 = 0 := by
  simp [dualObjective_def]

/-- The dual objective in terms of the Gram matrix of the points:
`∑ i, α i - (∑ i, ∑ j, α i * α j * y i * y j * ⟪x i, x j⟫) / 2`. -/
theorem dualObjective_eq_sum_sub_sum_inner (x : ι → E) (y α : ι → ℝ) :
    dualObjective x y α =
      ∑ i, α i - (∑ i, ∑ j, α i * α j * y i * y j * ⟪x i, x j⟫) / 2 := by
  rw [dualObjective_def, ← real_inner_self_eq_norm_sq, inner_sum_smul_sum_smul]
  simp only [star_trivial, mul_assoc, mul_left_comm (y _) (α _)]

/-- The dual objective of the kernel support vector machine is that of the hard-margin problem for
the kernel functions at the sample points. -/
theorem kernelDual_eq_dualObjective {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (S : ι → X × Bool) (α : ι → ℝ) :
    kernelDual H S α =
      dualObjective (fun i => RKHS.kerFun H (S i).1 1) (fun i => labelSign (S i).2) α := by
  rw [kernelDual_eq_sum_sub_norm_sq, kernelExpansion_def, dualObjective_def]

/-! ### Weak duality -/

/-- For `∑ i, α i * y i = 0` the slacks `y i * (⟪w, x i⟫ + b) - 1` weighted by `α` sum to
`⟪w, ∑ i, (α i * y i) • x i⟫ - ∑ i, α i`: the offset `b` drops out. -/
private theorem sum_mul_slack_eq (x : ι → E) (p : E × ℝ) (hα : ∑ i, α i * y i = 0) :
    ∑ i, α i * (y i * (⟪p.1, x i⟫ + p.2) - 1) =
      ⟪p.1, ∑ i, (α i * y i) • x i⟫ - ∑ i, α i := by
  simp only [mul_sub, mul_one, sum_sub_distrib, ← mul_assoc]
  rw [sum_mul_inner_add, hα, mul_zero, add_zero]

/-- **The duality identity.** If `∑ i, α i * y i = 0`, then for every pair `(w, b)`, the gap
`‖w‖² / 2 - dualObjective x y α` is half the squared distance from `w` to
`∑ i, (α i * y i) • x i`, plus the sum of the constraint slacks `y i * (⟪w, x i⟫ + b) - 1` weighted
by `α`. -/
theorem norm_sq_div_two_sub_dualObjective (x : ι → E) (p : E × ℝ)
    (hα : ∑ i, α i * y i = 0) :
    ‖p.1‖ ^ 2 / 2 - dualObjective x y α =
      ‖p.1 - ∑ i, (α i * y i) • x i‖ ^ 2 / 2 + ∑ i, α i * (y i * (⟪p.1, x i⟫ + p.2) - 1) := by
  rw [sum_mul_slack_eq x p hα, norm_sub_sq_real, dualObjective_def]
  ring

omit [Fintype ι] in
/-- Each term of the weighted slack sum in the duality identity is nonnegative for a feasible pair
and `α ≥ 0`. -/
private theorem mul_slack_nonneg (hp : p ∈ hardFeasible x y) (hα : ∀ i, 0 ≤ α i) (i : ι) :
    0 ≤ α i * (y i * (⟪p.1, x i⟫ + p.2) - 1) :=
  mul_nonneg (hα i) (sub_nonneg.2 (mem_hardFeasible.1 hp i))

/-- **Weak duality.** The dual objective at a dual feasible vector is at most `‖w‖² / 2` for every
feasible pair `(w, b)`. -/
theorem dualObjective_le_norm_sq_div_two (hp : p ∈ hardFeasible x y) (hα : α ∈ dualFeasible y) :
    dualObjective x y α ≤ ‖p.1‖ ^ 2 / 2 := by
  rw [mem_dualFeasible] at hα
  rw [← sub_nonneg, norm_sq_div_two_sub_dualObjective x p hα.2]
  exact add_nonneg (by positivity) (sum_nonneg fun i _ => mul_slack_nonneg hp hα.1 i)

/-! ### Feasibility and the bounded dual -/

/-- If no pair `(w, b)` satisfies the hard-margin constraints, then some dual feasible `α` with
`∑ i, α i = 1` has `‖∑ i, (α i * y i) • x i‖ = 0`. -/
private theorem exists_mem_dualFeasible_of_hardFeasible_eq_empty (h : hardFeasible x y = ∅) :
    ∃ α ∈ dualFeasible y, ∑ i, α i = 1 ∧ ‖∑ i, (α i * y i) • x i‖ = 0 := by
  -- The vectors `1 - y i * (⟪w, x i⟫ + b)` form a convex set, and each has a positive coordinate.
  let S : Set (ι → ℝ) := Set.range fun (p : E × ℝ) i => 1 - y i * (⟪p.1, x i⟫ + p.2)
  have hS : Convex ℝ S := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a c - - hac
    refine ⟨a • p + c • q, funext fun i => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
    linear_combination -hac
  have hN : ∀ v ∈ S, ∃ i, 0 ≤ v i := by
    rintro _ ⟨p, rfl⟩
    by_contra! hlt
    exact Set.eq_empty_iff_forall_notMem.1 h p
      (mem_hardFeasible.2 fun i => (sub_neg.1 (hlt i)).le)
  obtain ⟨β, hβ, hpos, hle⟩ :=
    hS.exists_nonneg_weights_of_forall_exists_nonneg (Set.range_nonempty _) hN
  set v := ∑ i, (β i * y i) • x i with hv
  set s := ∑ i, β i * y i
  have hbound (p : E × ℝ) : ⟪p.1, v⟫ + p.2 * s ≤ ∑ i, β i := by
    have := hle _ ⟨p, rfl⟩
    simp only [mul_sub, mul_one, sum_sub_distrib, ← mul_assoc] at this
    rwa [sum_mul_inner_add, sub_nonneg] at this
  -- The linear functional `(w, b) ↦ ⟪w, v⟫ + b * s` is bounded above, so it vanishes.
  have hzero : ‖v‖ ^ 2 + s ^ 2 = 0 := by
    by_contra hne
    have hb := hbound (((∑ i, β i + 1) / (‖v‖ ^ 2 + s ^ 2)) • (v, s))
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_self_eq_norm_sq,
      smul_eq_mul, mul_assoc, ← pow_two, ← mul_add, div_mul_cancel₀ _ hne] at hb
    linarith
  obtain ⟨hv0, hs0⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).1 hzero
  have hinv : 0 ≤ (∑ i, β i)⁻¹ := inv_nonneg.2 hpos.le
  refine ⟨(∑ i, β i)⁻¹ • β,
    smul_mem_dualFeasible (mem_dualFeasible.2 ⟨hβ, sq_eq_zero_iff.1 hs0⟩) hinv, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hpos.ne']
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← smul_smul (∑ i, β i)⁻¹, ← smul_sum]
    rw [← hv, norm_smul, sq_eq_zero_iff.1 hv0, mul_zero]

/-- **The primal is feasible exactly when the dual is bounded.** Some pair satisfies the hard-margin
constraints if and only if the dual objective is bounded above on the dual feasible set. The labels
are arbitrary real numbers. -/
theorem hardFeasible_nonempty_iff_bddAbove_dualObjective (x : ι → E) (y : ι → ℝ) :
    (hardFeasible x y).Nonempty ↔ BddAbove (dualObjective x y '' dualFeasible y) := by
  refine ⟨fun ⟨p, hp⟩ => ⟨‖p.1‖ ^ 2 / 2, ?_⟩, fun ⟨C, hC⟩ => ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    exact dualObjective_le_norm_sq_div_two hp hα
  · by_contra hne
    obtain ⟨α, hα, hsum, hzero⟩ :=
      exists_mem_dualFeasible_of_hardFeasible_eq_empty (Set.not_nonempty_iff_eq_empty.1 hne)
    -- Scaled by `t = |C| + 1`, this `α` has dual value `t`, larger than `C`.
    have hle := hC ⟨_, smul_mem_dualFeasible hα (by positivity : 0 ≤ |C| + 1), rfl⟩
    have hval : dualObjective x y ((|C| + 1) • α) = |C| + 1 := by
      simp only [dualObjective_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← smul_smul (|C| + 1),
        ← smul_sum, ← mul_sum, hsum, norm_smul, hzero]
      ring
    rw [hval] at hle
    linarith [le_abs_self C]

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {y α : ι → ℝ} {p : E × ℝ}

/-! ### Strong duality -/

/-- A multiplier vector is dual feasible. -/
theorem IsMarginMultiplier.mem_dualFeasible (h : IsMarginMultiplier x y p α) :
    α ∈ dualFeasible y :=
  have h := isMarginMultiplier_iff.1 h
  TauCeti.mem_dualFeasible.2 ⟨h.1, h.2.2.1⟩

/-- A multiplier vector of a pair `(w, b)` has dual value `‖w‖² / 2`. The pair need not be
feasible. -/
theorem IsMarginMultiplier.dualObjective_eq (h : IsMarginMultiplier x y p α) :
    dualObjective x y α = ‖p.1‖ ^ 2 / 2 := by
  obtain ⟨-, hm, hy, hw⟩ := isMarginMultiplier_iff.1 h
  have hgap := norm_sq_div_two_sub_dualObjective x p hy
  rw [← hw, sub_self, norm_zero, sum_eq_zero fun i _ => ?_] at hgap
  · linarith
  · rcases eq_or_ne (α i) 0 with h0 | h0
    · rw [h0, zero_mul]
    · rw [mem_marginSet.1 (hm i h0), sub_self, mul_zero]

/-- The entries of a multiplier vector of a pair `(w, b)` sum to `‖w‖²`. -/
theorem IsMarginMultiplier.sum_eq_norm_sq (h : IsMarginMultiplier x y p α) :
    ∑ i, α i = ‖p.1‖ ^ 2 := by
  have hd := h.dualObjective_eq
  rw [dualObjective_def, ← (isMarginMultiplier_iff.1 h).2.2.2] at hd
  linarith

/-- **Zero duality gap.** A feasible pair `(w, b)` and a dual feasible vector `α` have equal values
`‖w‖² / 2` and `dualObjective x y α` exactly when `α` is a multiplier vector of `(w, b)`. In
particular the dual maximizers are the multiplier vectors of a solution. -/
theorem dualObjective_eq_norm_sq_div_two_iff (hp : p ∈ hardFeasible x y)
    (hα : α ∈ dualFeasible y) :
    dualObjective x y α = ‖p.1‖ ^ 2 / 2 ↔ IsMarginMultiplier x y p α := by
  refine ⟨fun h => ?_, IsMarginMultiplier.dualObjective_eq⟩
  rw [mem_dualFeasible] at hα
  have hslack := fun i (_ : i ∈ univ) => mul_slack_nonneg hp hα.1 i
  have hgap := norm_sq_div_two_sub_dualObjective x p hα.2
  rw [h, sub_self, eq_comm, add_eq_zero_iff_of_nonneg_left (by positivity) (sum_nonneg hslack),
    sum_eq_zero_iff_of_nonneg hslack] at hgap
  refine isMarginMultiplier_iff.2 ⟨hα.1, fun i hi => ?_, hα.2, ?_⟩
  · exact mem_marginSet.2 (sub_eq_zero.1 ((mul_eq_zero.1 (hgap.2 i (mem_univ i))).resolve_left hi))
  · simpa [sub_eq_zero] using hgap.1

/-- **Strong duality for the hard margin.** For every solution `(w, b)` of the hard-margin problem,
`‖w‖² / 2` is the largest value of the dual objective on the dual feasible set. The labels are
arbitrary real numbers. -/
theorem IsHardMarginSolution.isGreatest_dualObjective (h : IsHardMarginSolution x y p) :
    IsGreatest (dualObjective x y '' dualFeasible y) (‖p.1‖ ^ 2 / 2) := by
  obtain ⟨α, hα⟩ := h.exists_isMarginMultiplier
  refine ⟨⟨α, hα.mem_dualFeasible, hα.dualObjective_eq⟩, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  exact dualObjective_le_norm_sq_div_two (isHardMarginSolution_iff.1 h).1 hβ

/-! ### Certificates of infeasibility -/

/-- **Certificates of infeasibility.** No pair `(w, b)` satisfies the hard-margin constraints
exactly when some dual feasible `α` with `∑ i, α i = 1` has `∑ i, (α i * y i) • x i = 0`. The labels
are arbitrary real numbers. For labels `±1`, the weights `2 * α i` on each class then give a common
point of the convex hulls of the two classes. -/
theorem hardFeasible_eq_empty_iff_exists_mem_dualFeasible :
    hardFeasible x y = ∅ ↔
      ∃ α ∈ dualFeasible y, ∑ i, α i = 1 ∧ ∑ i, (α i * y i) • x i = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨α, hα, hsum, hzero⟩ := exists_mem_dualFeasible_of_hardFeasible_eq_empty h
    exact ⟨α, hα, hsum, norm_eq_zero.1 hzero⟩
  · rintro ⟨α, hα, hsum, hzero⟩
    rw [mem_dualFeasible] at hα
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have h := sum_mul_slack_eq x p hα.2
    rw [hsum, hzero, inner_zero_right] at h
    linarith [sum_nonneg fun i (_ : i ∈ univ) => mul_slack_nonneg hp hα.1 i]

end Normed

end TauCeti
