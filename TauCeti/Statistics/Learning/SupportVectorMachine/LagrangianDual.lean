/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HardMargin

-- Proof-only: the convex hull of a finite family as affine combinations, its compactness, the
-- inner product of the `L²` product, the expansion of weighted sums of affine functions, and the
-- maximum homogeneous margin.
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.InnerProductSpace.Margin

/-!
# Lagrangian duality for the hard-margin support vector machine

For a labelled sample `x : ι → E`, `y : ι → ℝ` in a real inner product space, the hard-margin
problem minimizes `‖w‖ ^ 2 / 2` over the pairs `(w, b)` with `1 ≤ y i * (⟪w, x i⟫ + b)`. Its
Lagrangian dual maximizes
`dualObjective x y α = ∑ i, α i - ‖∑ i, (α i * y i) • x i‖ ^ 2 / 2`
over the cone `dualFeasible y` of the nonnegative `α` with `∑ i, α i * y i = 0`.

This file proves strong duality for arbitrary real labels and a space of any dimension. The dual
is bounded above exactly when the primal problem is feasible. For every primal solution `p` the
largest dual value is `‖p.1‖ ^ 2 / 2`, and it is attained at a dual point exactly when that
point is a multiplier vector of `p` in the sense of the support-vector theorem.

Weak duality comes from an identity: for `α` with `∑ i, α i * y i = 0` and `v` its weight
`∑ i, (α i * y i) • x i`, the gap `‖w‖ ^ 2 / 2 - dualObjective x y α` is
`‖w - v‖ ^ 2 / 2 + ∑ i, α i * (y i * (⟪w, x i⟫ + b) - 1)`. Both terms are nonnegative on the
primal and dual feasible sets, and they vanish exactly at a multiplier vector. When the primal
problem is infeasible, the origin lies in the convex hull of the points `(y i • x i, y i)` of the
`L²` product `WithLp 2 (E × ℝ)`, since otherwise the maximum homogeneous margin of these points
is positive and yields a feasible pair. The convex weights expressing the origin then span a ray
in `dualFeasible y` along which the dual objective is unbounded.

## Main definitions

* `TauCeti.dualObjective x y α`: the dual objective `∑ i, α i - ‖∑ i, (α i * y i) • x i‖ ^ 2 / 2`.
* `TauCeti.dualFeasible y`: the nonnegative `α` with `∑ i, α i * y i = 0`.

## Main results

* `TauCeti.norm_sq_div_two_sub_dualObjective`: the duality-gap identity.
* `TauCeti.dualObjective_le_of_mem_hardFeasible`: weak duality.
* `TauCeti.IsMarginMultiplier.sum_eq_norm_sq`: the weights of a multiplier vector of `p` sum to
  `‖p.1‖ ^ 2`.
* `TauCeti.dualObjective_eq_iff_isMarginMultiplier`: at a primal feasible `p`, a dual feasible
  `α` has the value `‖p.1‖ ^ 2 / 2` exactly when it is a multiplier vector of `p`.
* `TauCeti.bddAbove_dualObjective_iff`: the dual objective is bounded above on `dualFeasible y`
  exactly when the hard-margin problem is feasible.
* `TauCeti.IsHardMarginSolution.isGreatest_dualObjective`: for a solution `p` the largest dual
  value is `‖p.1‖ ^ 2 / 2`.
* `TauCeti.IsHardMarginSolution.isMaxOn_dualObjective_iff`: the dual maximizers are exactly the
  multiplier vectors of a solution.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, §5.2.3, (5.12)–(5.14), p. 84, and (5.18)–(5.19), p. 85.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, §15.4, (15.8)–(15.11), pp. 211–212.
-/

public section

noncomputable section

open Finset

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {x : ι → E} {y : ι → ℝ} {α : ι → ℝ} {p : E × ℝ}

/-- The Lagrangian dual objective of the hard-margin problem:
`∑ i, α i - ‖∑ i, (α i * y i) • x i‖ ^ 2 / 2`. -/
def dualObjective (x : ι → E) (y : ι → ℝ) (α : ι → ℝ) : ℝ :=
  ∑ i, α i - ‖∑ i, (α i * y i) • x i‖ ^ 2 / 2

/-- The defining formula of the dual objective. -/
theorem dualObjective_def (x : ι → E) (y : ι → ℝ) (α : ι → ℝ) :
    dualObjective x y α = ∑ i, α i - ‖∑ i, (α i * y i) • x i‖ ^ 2 / 2 :=
  (rfl)

/-- The dual objective vanishes at the origin. -/
@[simp]
theorem dualObjective_zero (x : ι → E) (y : ι → ℝ) : dualObjective x y 0 = 0 := by
  simp [dualObjective_def]

/-- The feasible set of the dual problem: the nonnegative `α` with `∑ i, α i * y i = 0`. -/
def dualFeasible (y : ι → ℝ) : Set (ι → ℝ) :=
  {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i * y i = 0}

/-- Membership in the feasible set of the dual problem. -/
@[simp]
theorem mem_dualFeasible : α ∈ dualFeasible y ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i * y i = 0 :=
  Iff.rfl

/-- The origin is dual feasible. -/
theorem zero_mem_dualFeasible (y : ι → ℝ) : (0 : ι → ℝ) ∈ dualFeasible y := by
  simp

/-- The dual feasible set is closed under scaling by nonnegative reals. -/
theorem smul_mem_dualFeasible (hα : α ∈ dualFeasible y) {t : ℝ} (ht : 0 ≤ t) :
    t • α ∈ dualFeasible y := by
  refine ⟨fun i ↦ mul_nonneg ht (hα.1 i), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hα.2, mul_zero]

/-- With `∑ i, α i * y i = 0`, the `α`-weighted sum of the constraint values
`y i * (⟪w, x i⟫ + b)` of a pair `(w, b)` is `⟪w, ∑ i, (α i * y i) • x i⟫`. -/
private theorem sum_mul_constraint (x : ι → E) (hα : ∑ i, α i * y i = 0) (p : E × ℝ) :
    ∑ i, α i * (y i * (inner ℝ p.1 (x i) + p.2)) = inner ℝ p.1 (∑ i, (α i * y i) • x i) := by
  simp only [← mul_assoc]
  rw [sum_mul_inner_add, hα, mul_zero, add_zero]

/-- **The duality-gap identity.** For `α` with `∑ i, α i * y i = 0` and a pair `p = (w, b)`,
the gap `‖w‖ ^ 2 / 2 - dualObjective x y α` is `‖w - v‖ ^ 2 / 2` plus the `α`-weighted sum of the
constraint slacks `y i * (⟪w, x i⟫ + b) - 1`, where `v = ∑ i, (α i * y i) • x i`. -/
theorem norm_sq_div_two_sub_dualObjective (x : ι → E) (hα : ∑ i, α i * y i = 0) (p : E × ℝ) :
    ‖p.1‖ ^ 2 / 2 - dualObjective x y α =
      ‖p.1 - ∑ i, (α i * y i) • x i‖ ^ 2 / 2 +
        ∑ i, α i * (y i * (inner ℝ p.1 (x i) + p.2) - 1) := by
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_mul_constraint x hα p, dualObjective_def,
    norm_sub_sq_real]
  ring

/-- Both terms of the duality-gap identity are nonnegative on the primal and dual feasible
sets. -/
private theorem slack_nonneg (hp : p ∈ hardFeasible x y) (hα : α ∈ dualFeasible y) (i : ι) :
    0 ≤ α i * (y i * (inner ℝ p.1 (x i) + p.2) - 1) :=
  mul_nonneg (mem_dualFeasible.1 hα |>.1 i) (sub_nonneg.2 (mem_hardFeasible.1 hp i))

/-- **Weak duality.** The dual objective at a dual feasible point is at most `‖w‖ ^ 2 / 2` for
every primal feasible pair `(w, b)`. -/
theorem dualObjective_le_of_mem_hardFeasible (hp : p ∈ hardFeasible x y)
    (hα : α ∈ dualFeasible y) : dualObjective x y α ≤ ‖p.1‖ ^ 2 / 2 := by
  have hid := norm_sq_div_two_sub_dualObjective x hα.2 p
  have hS := sum_nonneg fun i (_ : i ∈ univ) ↦ slack_nonneg hp hα i
  have hN : 0 ≤ ‖p.1 - ∑ i, (α i * y i) • x i‖ ^ 2 / 2 := by positivity
  linarith

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {x : ι → E} {y : ι → ℝ} {α : ι → ℝ} {p : E × ℝ}

/-- A multiplier vector is dual feasible. -/
theorem IsMarginMultiplier.mem_dualFeasible (h : IsMarginMultiplier x y p α) :
    α ∈ dualFeasible y :=
  let ⟨h₀, _, hy, _⟩ := isMarginMultiplier_iff.1 h
  ⟨h₀, hy⟩

/-- The weights of a multiplier vector of `p` sum to `‖p.1‖ ^ 2`. -/
theorem IsMarginMultiplier.sum_eq_norm_sq (h : IsMarginMultiplier x y p α) :
    ∑ i, α i = ‖p.1‖ ^ 2 := by
  obtain ⟨-, hαm, hαy, hw⟩ := isMarginMultiplier_iff.1 h
  have hm (i : ι) : α i * (y i * (inner ℝ p.1 (x i) + p.2)) = α i := by
    rcases eq_or_ne (α i) 0 with h | h
    · rw [h, zero_mul]
    · rw [mem_marginSet.mp (hαm i h), mul_one]
  rw [← real_inner_self_eq_norm_sq, ← sum_congr rfl fun i _ ↦ hm i, sum_mul_constraint x hαy p,
    ← hw]

/-- At a multiplier vector of `p` the dual objective takes the value `‖p.1‖ ^ 2 / 2`. -/
theorem IsMarginMultiplier.dualObjective_eq (h : IsMarginMultiplier x y p α) :
    dualObjective x y α = ‖p.1‖ ^ 2 / 2 := by
  rw [dualObjective_def, h.sum_eq_norm_sq, ← (isMarginMultiplier_iff.1 h).2.2.2]
  ring

/-- At a primal feasible pair `p`, a dual feasible `α` attains the weak-duality bound
`‖p.1‖ ^ 2 / 2` exactly when it is a multiplier vector of `p`. -/
theorem dualObjective_eq_iff_isMarginMultiplier (hp : p ∈ hardFeasible x y)
    (hα : α ∈ dualFeasible y) :
    dualObjective x y α = ‖p.1‖ ^ 2 / 2 ↔ IsMarginMultiplier x y p α := by
  refine ⟨fun h ↦ ?_, IsMarginMultiplier.dualObjective_eq⟩
  have hid := norm_sq_div_two_sub_dualObjective x hα.2 p
  have hterm : ∀ i ∈ univ, 0 ≤ α i * (y i * (inner ℝ p.1 (x i) + p.2) - 1) :=
    fun i _ ↦ slack_nonneg hp hα i
  have hS := sum_nonneg hterm
  have hN : 0 ≤ ‖p.1 - ∑ i, (α i * y i) • x i‖ ^ 2 := by positivity
  rw [h, sub_self] at hid
  have hN0 : ‖p.1 - ∑ i, (α i * y i) • x i‖ ^ 2 = 0 := by linarith
  have hS0 : ∑ i, α i * (y i * (inner ℝ p.1 (x i) + p.2) - 1) = 0 := by linarith
  refine isMarginMultiplier_iff.2 ⟨hα.1, fun i hi ↦ ?_, hα.2,
    sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hN0))⟩
  have := (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hterm).1 hS0 i (mem_univ i))).resolve_left hi
  rw [mem_marginSet]
  linarith

/-- **Strong duality.** For a solution `p` of the hard-margin problem, the largest value of the
dual objective on the dual feasible set is `‖p.1‖ ^ 2 / 2`. -/
theorem IsHardMarginSolution.isGreatest_dualObjective (hp : IsHardMarginSolution x y p) :
    IsGreatest (dualObjective x y '' dualFeasible y) (‖p.1‖ ^ 2 / 2) := by
  obtain ⟨α, hα⟩ := hp.exists_isMarginMultiplier
  exact ⟨⟨α, hα.mem_dualFeasible, hα.dualObjective_eq⟩, Set.forall_mem_image.2 fun _ hβ ↦
    dualObjective_le_of_mem_hardFeasible (isHardMarginSolution_iff.1 hp).1 hβ⟩

/-- **The dual maximizers.** Given a solution `p` of the hard-margin problem, a dual feasible `α`
maximizes the dual objective on the dual feasible set exactly when it is a multiplier vector of
`p`. -/
theorem IsHardMarginSolution.isMaxOn_dualObjective_iff (hp : IsHardMarginSolution x y p)
    (hα : α ∈ dualFeasible y) :
    IsMaxOn (dualObjective x y) (dualFeasible y) α ↔ IsMarginMultiplier x y p α := by
  rw [← dualObjective_eq_iff_isMarginMultiplier (isHardMarginSolution_iff.1 hp).1 hα, isMaxOn_iff]
  obtain ⟨⟨β, hβ, hβeq⟩, hub⟩ := hp.isGreatest_dualObjective
  refine ⟨fun h ↦ le_antisymm (hub ⟨α, hα, rfl⟩) (hβeq ▸ h β hβ), fun h γ hγ ↦ ?_⟩
  rw [h]
  exact hub ⟨γ, hγ, rfl⟩

/-- The label-scaled point `(y i • x i, y i)` of the `L²` product `WithLp 2 (E × ℝ)`; its inner
product with a pair `(w, b)` is the constraint value `y i * (⟪w, x i⟫ + b)`. -/
private def liftedPoint (x : ι → E) (y : ι → ℝ) (i : ι) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (y i • x i, y i)

omit [Fintype ι] in
private theorem inner_liftedPoint (x : ι → E) (y : ι → ℝ) (i : ι) (u : WithLp 2 (E × ℝ)) :
    inner ℝ u (liftedPoint x y i) =
      y i * (inner ℝ (WithLp.ofLp u).1 (x i) + (WithLp.ofLp u).2) := by
  simp only [liftedPoint, WithLp.prod_inner_apply, inner_smul_right, RCLike.inner_apply,
    conj_trivial]
  ring

omit [Fintype ι] in
/-- If the origin is not in the convex hull of the lifted points, the maximum homogeneous margin
of these points is positive, and a direction attaining it, rescaled, is primal feasible. -/
private theorem hardFeasible_nonempty_of_zero_notMem [Finite ι] [Nonempty ι]
    (h : (0 : WithLp 2 (E × ℝ)) ∉ convexHull ℝ (Set.range (liftedPoint x y))) :
    (hardFeasible x y).Nonempty := by
  have := Fintype.ofFinite ι
  set γ := Metric.infDist 0 (convexHull ℝ (Set.range (liftedPoint x y)))
  have hK : IsClosed (convexHull ℝ (Set.range (liftedPoint x y))) :=
    ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hγ := (hK.notMem_iff_infDist_pos (Set.range_nonempty _).convexHull).1 h
  obtain ⟨u, -, hu⟩ := (isGreatest_margin (liftedPoint x y)).1.1
  refine ⟨γ⁻¹ • WithLp.ofLp u, mem_hardFeasible.2 fun i ↦ ?_⟩
  have hi := le_margin_iff.1 hu.ge i
  rw [inner_liftedPoint] at hi
  calc (1 : ℝ) = γ⁻¹ * γ := (inv_mul_cancel₀ hγ.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (inv_nonneg.2 hγ.le)
    _ = _ := by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
      ring

/-- If the origin is in the convex hull of the lifted points, its convex weights give a ray in
the dual feasible set along which the dual objective is unbounded. -/
private theorem not_bddAbove_of_zero_mem
    (h : (0 : WithLp 2 (E × ℝ)) ∈ convexHull ℝ (Set.range (liftedPoint x y))) :
    ¬BddAbove (dualObjective x y '' dualFeasible y) := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s, w, hw₀, hw₁, hs⟩ := h
  rw [Finset.affineCombination_eq_linear_combination s _ w hw₁] at hs
  set l : ι → ℝ := fun i ↦ if i ∈ s then w i else 0 with hl
  have hl₀ : ∀ i, 0 ≤ l i := fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [hl, hi] using hw₀ i hi
    · simp [hl, hi]
  have hl₁ : ∑ i, l i = 1 := by
    rw [hl, sum_ite_mem, univ_inter, hw₁]
  have hla : ∑ i, l i • liftedPoint x y i = 0 := by
    simp only [hl, ite_smul, zero_smul]
    rw [sum_ite_mem, univ_inter, hs]
  have hv : ∑ i, (l i * y i) • x i = 0 := by
    simpa [WithLp.ofLp_sum, Prod.fst_sum, liftedPoint, smul_smul] using
      congrArg (fun z ↦ (WithLp.ofLp z).1) hla
  have hy : ∑ i, l i * y i = 0 := by
    simpa [WithLp.ofLp_sum, Prod.snd_sum, liftedPoint] using
      congrArg (fun z ↦ (WithLp.ofLp z).2) hla
  have hval (t : ℝ) : dualObjective x y (t • l) = t := by
    have hsum : ∑ i, ((t • l) i * y i) • x i = t • ∑ i, (l i * y i) • x i := by
      rw [smul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [dualObjective_def, hsum, hv, smul_zero, norm_zero]
    simp [← mul_sum, hl₁]
  rintro ⟨M, hM⟩
  have ht : 0 ≤ max M 0 + 1 := by positivity
  have := hM ⟨(max M 0 + 1) • l, smul_mem_dualFeasible ⟨hl₀, hy⟩ ht, rfl⟩
  rw [hval] at this
  linarith [le_max_left M 0]

/-- **Feasibility through the dual.** The dual objective is bounded above on the dual feasible
set exactly when the hard-margin problem is feasible. -/
theorem bddAbove_dualObjective_iff :
    BddAbove (dualObjective x y '' dualFeasible y) ↔ (hardFeasible x y).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ ⟨‖p.1‖ ^ 2 / 2,
    Set.forall_mem_image.2 fun _ hα ↦ dualObjective_le_of_mem_hardFeasible hp hα⟩⟩
  cases isEmpty_or_nonempty ι
  · exact ⟨0, mem_hardFeasible.2 fun i ↦ isEmptyElim i⟩
  · by_cases h0 : (0 : WithLp 2 (E × ℝ)) ∈ convexHull ℝ (Set.range (liftedPoint x y))
    · exact absurd h (not_bddAbove_of_zero_mem h0)
    · exact hardFeasible_nonempty_of_zero_notMem h0

end TauCeti
