/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.InnerProductSpace.HardMargin

-- Proof-only: averages as expectations, the orthogonal projection onto the finite-dimensional
-- span of the sample, minimizers of continuous functions on compact sets, and uniqueness of the
-- fitted value of a penalized quadratic objective; weighted sums of affine constraint values.
import Mathlib.Algebra.Order.BigOperators.Expect
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.InnerProductSpace.PenalizedLeastSquares
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# The soft-margin support vector machine

Let `x : ι → E` be a finite family of points of a real inner product space, with real labels
`y : ι → ℝ`, and let `m` be the size of the sample. A pair `p = (w, b) : E × ℝ` is the affine
classifier `z ↦ ⟪w, z⟫ + b`. The soft-margin problem with regularization parameter `λ` minimizes
the regularized average hinge loss
`TauCeti.softObjective x y λ (w, b) = λ ‖w‖² + m⁻¹ ∑ i, max(0, 1 - y i * (⟪w, x i⟫ + b))`
over all pairs (the average is `0` for the empty sample). Equivalently, it minimizes
`TauCeti.slackObjective λ ((w, b), ξ) = λ ‖w‖² + m⁻¹ ∑ i, ξ i` over the pairs `((w, b), ξ)` with
slack variables `ξ i ≥ 0` and `1 - ξ i ≤ y i * (⟪w, x i⟫ + b)` (`TauCeti.slackFeasible x y`); at a
minimizer the slacks are the hinge values.

For `λ > 0` the soft-margin objective has a minimizer, and all its minimizers have the same weight
vector `w`. The offset `b` need not be unique: in `ℝ`, with `1` labelled `1`, `-1` labelled `-1`
and `λ = 1`, the minimizers are the pairs `(1 / 2, b)` with `|b| ≤ 1 / 2`.

The existence proof works for an inner product space of any dimension, complete or not. Replacing
`w` by its orthogonal projection onto the span of the points, a finite-dimensional subspace, keeps
every value `⟪w, x i⟫` and does not increase `‖w‖`. Comparison with the value at `(0, 0)` bounds
the norm of `w`, and for a bounded `w` clamping `b` to a bounded interval does not increase any
hinge value. So the objective attains its infimum on a compact set. Uniqueness of `w` holds
because the average hinge loss is convex in `(w, b)` and the regularizer `λ ‖w‖²` is strictly
convex in `w`: it is the case `A (w, b) = w` of `IsMinOn.map_eq_of_isMinOn`, which says that the
minimizers of a convex penalty plus a positive multiple of `‖A z‖²` all have the same image
under `A`.

For weak regularization the soft margin recovers the hard margin. Let `p = (w⋆, b⋆)` be feasible
for the hard-margin problem with a multiplier vector `α` (`TauCeti.IsMarginMultiplier`), and let
`λ > 0` with `2 λ m α i ≤ 1` for every `i`. Since `max(0, s) ≥ t * s` for `t ∈ [0, 1]`, the
average hinge loss is at least `2 λ ∑ i, α i * (1 - y i * (⟪w, x i⟫ + b))`, which is
`2 λ (‖w⋆‖² - ⟪w, w⋆⟫)` by the multiplier conditions. So every pair `(w, b)` satisfies
`λ ‖w⋆‖² + λ ‖w - w⋆‖² ≤ softObjective x y λ (w, b)`, with equality at `p`, and the soft-margin
minimizers are exactly the hard-margin solutions. In the form `½ ‖w‖² + C ∑ i, ξ i` the condition
reads `C ≥ max α i`, the box constraint of the soft-margin dual. Since the entries of `α` sum to
`‖w⋆‖²`, the condition `2 λ m ‖w⋆‖² ≤ 1` suffices, whatever the multiplier vector: the limit
`λ → 0` of the soft margin is attained.

The kernel machine without offset, `TauCeti.svmObjective`, is treated through its dual in
`TauCeti.Statistics.Learning.SupportVectorMachine.Basic`; here the offset is present, the labels
are arbitrary reals and `E` need not be complete.

## Main definitions

* `TauCeti.softObjective x y λ`: the regularized average hinge loss.
* `TauCeti.slackFeasible x y`: the feasible set of the slack-variable form.
* `TauCeti.slackObjective λ`: the objective of the slack-variable form.

## Main results

* `TauCeti.isMinOn_slackObjective_iff`: for every real `λ`, a feasible `((w, b), ξ)` minimizes the
  slack form exactly when `(w, b)` minimizes the soft-margin objective and each `ξ i` is the hinge
  value `max(0, 1 - y i * (⟪w, x i⟫ + b))`.
* `TauCeti.exists_isMinOn_softObjective`: for `λ > 0` the soft-margin objective has a minimizer.
* `TauCeti.fst_eq_of_isMinOn_softObjective`: for `λ > 0` all minimizers share their weight vector.
* `TauCeti.softObjective_minimizers`: the three statements together.
* `TauCeti.softObjective_eq_mul_norm_sq_iff`: the soft-margin objective of `(w, b)` is `λ ‖w‖²`
  exactly when `(w, b)` is feasible for the hard-margin problem.
* `TauCeti.IsMarginMultiplier.mul_norm_sq_add_mul_norm_sub_sq_le_softObjective`: the lower bound
  `λ ‖w⋆‖² + λ ‖w - w⋆‖² ≤ softObjective x y λ (w, b)` under the box condition.
* `TauCeti.isMinOn_softObjective_iff_isHardMarginSolution`: under the box condition, the
  soft-margin minimizers are exactly the hard-margin solutions.
* `TauCeti.IsHardMarginSolution.isMinOn_softObjective_iff`: the same for every `λ > 0` with
  `2 λ m ‖w⋆‖² ≤ 1`, `w⋆` the weight vector of a hard-margin solution.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, (15.4)–(15.5) and Claim 15.5, p. 207.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, (5.24), p. 88, the uniqueness remark on p. 90, and the box constraint of the dual
  (5.33), p. 91.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators RealInnerProductSpace

namespace TauCeti

section Seminormed

variable {ι : Type*} {E : Type*} [SeminormedAddCommGroup E]

section Objective

variable [Fintype ι]

/-- The objective `λ ‖w‖² + m⁻¹ ∑ i, ξ i` of the slack-variable form of the soft-margin problem,
for a sample of size `m`. -/
def slackObjective (lam : ℝ) (q : (E × ℝ) × (ι → ℝ)) : ℝ :=
  lam * ‖q.1.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ i, q.2 i

/-- Unfolding the objective of the slack-variable form. -/
theorem slackObjective_def (lam : ℝ) (q : (E × ℝ) × (ι → ℝ)) :
    slackObjective lam q = lam * ‖q.1.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ i, q.2 i :=
  (rfl)

/-- The average in the slack objective is the expectation over the sample. -/
private theorem slackObjective_eq_expect (lam : ℝ) (q : (E × ℝ) × (ι → ℝ)) :
    slackObjective lam q = lam * ‖q.1.1‖ ^ 2 + 𝔼 i, q.2 i := by
  rw [slackObjective_def, inv_mul_eq_div, Fintype.expect_eq_sum_div_card]

end Objective

variable [InnerProductSpace ℝ E]

/-- The feasible set of the slack-variable form of the soft-margin problem: the pairs
`((w, b), ξ)` with `0 ≤ ξ i` and `1 - ξ i ≤ y i * (⟪w, x i⟫ + b)` for every `i`. -/
def slackFeasible (x : ι → E) (y : ι → ℝ) : Set ((E × ℝ) × (ι → ℝ)) :=
  {q | ∀ i, 0 ≤ q.2 i ∧ 1 - q.2 i ≤ y i * (⟪q.1.1, x i⟫ + q.1.2)}

/-- Membership in the feasible set of the slack-variable form. -/
@[simp]
theorem mem_slackFeasible {x : ι → E} {y : ι → ℝ} {q : (E × ℝ) × (ι → ℝ)} :
    q ∈ slackFeasible x y ↔ ∀ i, 0 ≤ q.2 i ∧ 1 - q.2 i ≤ y i * (⟪q.1.1, x i⟫ + q.1.2) :=
  Iff.rfl

/-- The pair `p` together with its hinge values `max(0, 1 - y i * (⟪w, x i⟫ + b))` as slacks is
feasible for the slack-variable form. -/
theorem mk_hinge_mem_slackFeasible (x : ι → E) (y : ι → ℝ) (p : E × ℝ) :
    (p, fun i ↦ max 0 (1 - y i * (⟪p.1, x i⟫ + p.2))) ∈ slackFeasible x y :=
  fun i ↦ ⟨le_max_left _ _, by linarith [le_max_right 0 (1 - y i * (⟪p.1, x i⟫ + p.2))]⟩

variable [Fintype ι]

/-- The soft-margin objective `λ ‖w‖² + m⁻¹ ∑ i, max(0, 1 - y i * (⟪w, x i⟫ + b))` of the pair
`p = (w, b)`, for a sample of size `m`: the regularized average hinge loss. For the empty sample
the average is `0`. -/
def softObjective (x : ι → E) (y : ι → ℝ) (lam : ℝ) (p : E × ℝ) : ℝ :=
  lam * ‖p.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - y i * (⟪p.1, x i⟫ + p.2))

/-- Unfolding the soft-margin objective. -/
theorem softObjective_def (x : ι → E) (y : ι → ℝ) (lam : ℝ) (p : E × ℝ) :
    softObjective x y lam p =
      lam * ‖p.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - y i * (⟪p.1, x i⟫ + p.2)) :=
  (rfl)

/-- The average hinge loss in the soft-margin objective is the expectation over the sample. -/
private theorem softObjective_eq_expect (x : ι → E) (y : ι → ℝ) (lam : ℝ) (p : E × ℝ) :
    softObjective x y lam p =
      lam * ‖p.1‖ ^ 2 + 𝔼 i, max 0 (1 - y i * (⟪p.1, x i⟫ + p.2)) := by
  rw [softObjective_def, inv_mul_eq_div, Fintype.expect_eq_sum_div_card]

/-- The soft-margin objective is continuous. -/
theorem continuous_softObjective (x : ι → E) (y : ι → ℝ) (lam : ℝ) :
    Continuous (softObjective x y lam) := by
  rw [funext (softObjective_def x y lam)]
  fun_prop

/-- With the hinge values as slacks, the slack form takes the value of the soft-margin
objective. -/
@[simp]
theorem slackObjective_mk_hinge (x : ι → E) (y : ι → ℝ) (lam : ℝ) (p : E × ℝ) :
    slackObjective lam (p, fun i ↦ max 0 (1 - y i * (⟪p.1, x i⟫ + p.2))) =
      softObjective x y lam p := by
  simp only [slackObjective_def, softObjective_def]

/-- The regularizer `λ ‖w‖²` bounds the soft-margin objective from below: the average hinge loss
is nonnegative. -/
private theorem mul_norm_sq_le_softObjective (x : ι → E) (y : ι → ℝ) (lam : ℝ) (p : E × ℝ) :
    lam * ‖p.1‖ ^ 2 ≤ softObjective x y lam p := by
  rw [softObjective_eq_expect]
  exact le_add_of_nonneg_right (expect_nonneg fun _ _ ↦ le_max_left _ _)

/-- The soft-margin objective is nonnegative for `λ ≥ 0`. -/
theorem softObjective_nonneg (x : ι → E) (y : ι → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (p : E × ℝ) :
    0 ≤ softObjective x y lam p :=
  (mul_nonneg hlam (sq_nonneg _)).trans (mul_norm_sq_le_softObjective x y lam p)

/-- On the feasible set of the slack form, the slack objective is at least the soft-margin
objective of the underlying pair: each slack is at least the hinge value. -/
theorem softObjective_le_slackObjective {x : ι → E} {y : ι → ℝ} (lam : ℝ)
    {q : (E × ℝ) × (ι → ℝ)} (hq : q ∈ slackFeasible x y) :
    softObjective x y lam q.1 ≤ slackObjective lam q := by
  rw [softObjective_eq_expect, slackObjective_eq_expect, add_le_add_iff_left]
  exact expect_le_expect fun i _ ↦ max_le (hq i).1 (by linarith [(hq i).2])

/-- On the feasible set of the slack form, the slack objective equals the soft-margin objective
of the underlying pair exactly when every slack is the hinge value. -/
theorem slackObjective_eq_softObjective_iff {x : ι → E} {y : ι → ℝ} (lam : ℝ)
    {q : (E × ℝ) × (ι → ℝ)} (hq : q ∈ slackFeasible x y) :
    slackObjective lam q = softObjective x y lam q.1 ↔
      ∀ i, q.2 i = max 0 (1 - y i * (⟪q.1.1, x i⟫ + q.1.2)) := by
  have hle : ∀ i ∈ Finset.univ, 0 ≤ q.2 i - max 0 (1 - y i * (⟪q.1.1, x i⟫ + q.1.2)) := fun i _ ↦
    sub_nonneg.2 (max_le (hq i).1 (by linarith [(hq i).2]))
  rw [slackObjective_eq_expect, softObjective_eq_expect, add_right_inj, ← sub_eq_zero,
    ← expect_sub_distrib, expect_eq_zero_iff_of_nonneg hle]
  simp [sub_eq_zero]

/-- The soft-margin objective of `p = (w, b)` is `λ ‖w‖²` exactly when `p` is feasible for the
hard-margin problem: the average hinge loss vanishes exactly when every constraint
`1 ≤ y i * (⟪w, x i⟫ + b)` holds. -/
theorem softObjective_eq_mul_norm_sq_iff {x : ι → E} {y : ι → ℝ} {lam : ℝ} {p : E × ℝ} :
    softObjective x y lam p = lam * ‖p.1‖ ^ 2 ↔ p ∈ hardFeasible x y := by
  rw [softObjective_eq_expect, add_eq_left,
    expect_eq_zero_iff_of_nonneg fun i _ ↦ le_max_left _ _]
  simp

/-- **The slack-variable form of the soft margin.** For every real `λ`, a feasible `((w, b), ξ)`
minimizes the slack objective over the feasible set exactly when `(w, b)` minimizes the
soft-margin objective and each slack `ξ i` is the hinge value `max(0, 1 - y i * (⟪w, x i⟫ + b))`.
-/
theorem isMinOn_slackObjective_iff {x : ι → E} {y : ι → ℝ} (lam : ℝ)
    {q : (E × ℝ) × (ι → ℝ)} (hq : q ∈ slackFeasible x y) :
    IsMinOn (slackObjective lam) (slackFeasible x y) q ↔
      IsMinOn (softObjective x y lam) univ q.1 ∧
        ∀ i, q.2 i = max 0 (1 - y i * (⟪q.1.1, x i⟫ + q.1.2)) := by
  refine ⟨fun h ↦ ?_, fun ⟨h, hξ⟩ ↦ isMinOn_iff.2 fun q' hq' ↦ ?_⟩
  · have hmk (p : E × ℝ) : slackObjective lam q ≤ softObjective x y lam p := by
      rw [← slackObjective_mk_hinge x y lam p]
      exact h (mk_hinge_mem_slackFeasible x y p)
    have hle := softObjective_le_slackObjective lam hq
    exact ⟨fun p _ ↦ hle.trans (hmk p),
      (slackObjective_eq_softObjective_iff lam hq).1 (le_antisymm (hmk q.1) hle)⟩
  · rw [(slackObjective_eq_softObjective_iff lam hq).2 hξ]
    exact (h (mem_univ q'.1)).trans (softObjective_le_slackObjective lam hq')

end Seminormed

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Replacing the weight vector by its orthogonal projection onto a subspace containing the
points does not increase the soft-margin objective, for `λ ≥ 0`. -/
private theorem softObjective_starProjection_le (x : ι → E) (y : ι → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (K : Submodule ℝ E) [K.HasOrthogonalProjection] (hx : ∀ i, x i ∈ K)
    (p : E × ℝ) : softObjective x y lam (K.starProjection p.1, p.2) ≤ softObjective x y lam p := by
  have hinner (i : ι) := Submodule.inner_starProjection_left_of_mem (hx i) p.1
  simp only [softObjective_def, hinner, add_le_add_iff_right]
  gcongr
  exact K.norm_starProjection_apply_le p.1

/-- Clamping the offset to `[-B, B]`, for `B ≥ |c|⁻¹ + T` and `|t| ≤ T`, does not increase the
hinge value `max(0, 1 - c * (t + b))`. -/
private theorem hinge_clamp_le {c t b T B : ℝ} (ht : |t| ≤ T) (hB : |c|⁻¹ + T ≤ B) :
    max 0 (1 - c * (t + max (-B) (min B b))) ≤ max 0 (1 - c * (t + b)) := by
  obtain ⟨htl, htu⟩ := abs_le.1 ht
  have hc₀ := inv_nonneg.2 (abs_nonneg c)
  rcases le_total b B with hbB | hbB
  · rw [min_eq_right hbB]
    rcases le_total (-B) b with hBb | hBb
    · rw [max_eq_right hBb]
    rw [max_eq_left hBb]
    rcases lt_or_ge c 0 with hc | hc
    · -- for `c < 0` the hinge value at `-B` is `0`
      have h := (inv_le_iff_one_le_mul₀' (abs_pos.2 hc.ne)).1
        (show |c|⁻¹ ≤ -(t + -B) by linarith)
      rw [abs_of_neg hc, neg_mul_neg] at h
      exact (max_eq_left (by linarith)).trans_le (le_max_left _ _)
    · exact max_le_max le_rfl (by nlinarith)
  · rw [min_eq_left hbB, max_eq_right (a := -B) (b := B) (by linarith)]
    rcases le_or_gt c 0 with hc | hc
    · exact max_le_max le_rfl (by nlinarith)
    · -- for `c > 0` the hinge value at `B` is `0`
      have h := (inv_le_iff_one_le_mul₀' (abs_pos.2 hc.ne')).1
        (show |c|⁻¹ ≤ t + B by linarith)
      rw [abs_of_pos hc] at h
      exact (max_eq_left (by linarith)).trans_le (le_max_left _ _)

/-- For `‖w‖ ≤ R`, clamping the offset to `[-B, B]`, for `B ≥ |y i|⁻¹ + R * ‖x i‖` for every `i`,
does not increase the soft-margin objective. -/
private theorem softObjective_clamp_le (x : ι → E) (y : ι → ℝ) (lam : ℝ) {w : E} {b R B : ℝ}
    (hw : ‖w‖ ≤ R) (hB : ∀ i, |y i|⁻¹ + R * ‖x i‖ ≤ B) :
    softObjective x y lam (w, max (-B) (min B b)) ≤ softObjective x y lam (w, b) := by
  rw [softObjective_eq_expect, softObjective_eq_expect, add_le_add_iff_left]
  exact expect_le_expect fun i _ ↦ hinge_clamp_le ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) (hB i)

/-- **Existence of a soft-margin minimizer.** For `λ > 0` the soft-margin objective attains its
infimum over all pairs `(w, b)`. -/
theorem exists_isMinOn_softObjective (x : ι → E) (y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ p, IsMinOn (softObjective x y lam) univ p := by
  set K : Submodule ℝ E := Submodule.span ℝ (range x)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (finite_range x)
  have hx (i : ι) : x i ∈ K := Submodule.subset_span (mem_range_self i)
  -- a minimizer is sought among the pairs `(w, b)` with `w ∈ K`, `‖w‖ ≤ R` and `|b| ≤ B`
  set c₀ := softObjective x y lam 0
  have hc₀ : 0 ≤ c₀ := softObjective_nonneg x y hlam.le 0
  set R : ℝ := 1 + c₀ / lam
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg hc₀ hlam.le)
  set B : ℝ := ∑ i, (|y i|⁻¹ + R * ‖x i‖)
  have hB₀' (i : ι) : 0 ≤ |y i|⁻¹ + R * ‖x i‖ :=
    add_nonneg (inv_nonneg.2 (abs_nonneg _)) (mul_nonneg (by linarith) (norm_nonneg _))
  have hB (i : ι) : |y i|⁻¹ + R * ‖x i‖ ≤ B :=
    single_le_sum (f := fun i ↦ |y i|⁻¹ + R * ‖x i‖) (fun j _ ↦ hB₀' j) (Finset.mem_univ i)
  have hB₀ : 0 ≤ B := sum_nonneg fun i _ ↦ hB₀' i
  set s : Set (K × ℝ) := Metric.closedBall 0 R ×ˢ Icc (-B) B
  have h0s : (0 : K × ℝ) ∈ s := ⟨Metric.mem_closedBall_self (by linarith), by simp [hB₀]⟩
  set G : K × ℝ → ℝ := fun q ↦ softObjective x y lam ((q.1 : E), q.2)
  have hG : Continuous G :=
    (continuous_softObjective x y lam).comp (continuous_subtypeVal.prodMap continuous_id)
  obtain ⟨q₀, -, hmin⟩ := ((isCompact_closedBall (0 : K) R).prod isCompact_Icc).exists_isMinOn
    ⟨0, h0s⟩ hG.continuousOn
  refine ⟨((q₀.1 : E), q₀.2), isMinOn_univ_iff.2 fun p ↦ ?_⟩
  let v : K := ⟨K.starProjection p.1, K.starProjection_apply_mem p.1⟩
  have hv : G (v, p.2) ≤ softObjective x y lam p :=
    softObjective_starProjection_le x y hlam.le K hx p
  by_cases hvR : ‖v‖ ≤ R
  · -- a projected pair of bounded weight: clamp the offset into `[-B, B]`
    have hBB : -B ≤ B := by linarith
    have hmem : (v, (projIcc (-B) B hBB p.2 : ℝ)) ∈ s :=
      ⟨mem_closedBall_zero_iff.2 hvR, (projIcc (-B) B hBB p.2).property⟩
    have hclamp := softObjective_clamp_le x y lam (w := (v : E)) (b := p.2)
      (by rwa [Submodule.norm_coe]) hB
    rw [← coe_projIcc (-B) B hBB] at hclamp
    exact (hmin hmem).trans (hclamp.trans hv)
  · -- a projected pair of large weight is worse than `(0, 0)`
    rw [not_le] at hvR
    have hG0 : G 0 = c₀ := by simp [G, c₀, Prod.mk_zero_zero]
    have h0 : G q₀ ≤ c₀ := hG0 ▸ hmin h0s
    have h2 : R ≤ ‖(v : E)‖ ^ 2 := by
      rw [Submodule.norm_coe]
      nlinarith
    have hc : c₀ < lam * ‖(v : E)‖ ^ 2 :=
      calc c₀ = lam * (c₀ / lam) := by field_simp
        _ < lam * R := mul_lt_mul_of_pos_left (by linarith) hlam
        _ ≤ lam * ‖(v : E)‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hlam.le
    have h3 : lam * ‖(v : E)‖ ^ 2 ≤ G (v, p.2) :=
      mul_norm_sq_le_softObjective x y lam ((v : E), p.2)
    linarith

/-- The average hinge loss `p ↦ m⁻¹ ∑ i, max(0, 1 - y i * (⟪w, x i⟫ + b))` is convex in the pair
`p = (w, b)`. -/
private theorem convexOn_hinge (x : ι → E) (y : ι → ℝ) :
    ConvexOn ℝ univ fun p : E × ℝ ↦
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - y i * (⟪p.1, x i⟫ + p.2)) := by
  refine (convexOn_sum convex_univ fun i _ ↦ (convexOn_const 0 convex_univ).sup
    ⟨convex_univ, fun p _ q _ a b _ _ hab ↦ le_of_eq ?_⟩).smul (inv_nonneg.2 (Nat.cast_nonneg _))
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, inner_add_left,
    real_inner_smul_left, smul_eq_mul]
  linear_combination -hab

/-- **Uniqueness of the soft-margin weight vector.** For `λ > 0` all minimizers of the soft-margin
objective have the same weight vector. Their offsets need not agree. -/
theorem fst_eq_of_isMinOn_softObjective {x : ι → E} {y : ι → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {p q : E × ℝ} (hp : IsMinOn (softObjective x y lam) univ p)
    (hq : IsMinOn (softObjective x y lam) univ q) : p.1 = q.1 := by
  -- `softObjective` is `2 λ ‖0 - A p‖² / 2` plus the convex average hinge loss, for `A = fst`
  have h : softObjective x y lam = fun z : E × ℝ ↦ 2 * lam * ‖0 - LinearMap.fst ℝ E ℝ z‖ ^ 2 / 2 +
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - y i * (⟪z.1, x i⟫ + z.2)) := by
    ext z
    rw [softObjective_def, LinearMap.fst_apply, zero_sub, norm_neg]
    ring
  rw [h] at hp hq
  exact hp.map_eq_of_isMinOn (by positivity) (convexOn_hinge x y) hq

/-- **The soft-margin problem.** For every real `λ`, a feasible `((w, b), ξ)` minimizes the
slack-variable form exactly when `(w, b)` minimizes the soft-margin objective and each slack is
the hinge value; and for `λ > 0` there is a weight vector `w` such that the soft-margin objective
has a minimizer `(w, b)` and every minimizer has weight vector `w`. -/
theorem softObjective_minimizers (x : ι → E) (y : ι → ℝ) (lam : ℝ) :
    (∀ q ∈ slackFeasible x y, IsMinOn (slackObjective lam) (slackFeasible x y) q ↔
      IsMinOn (softObjective x y lam) univ q.1 ∧
        ∀ i, q.2 i = max 0 (1 - y i * (⟪q.1.1, x i⟫ + q.1.2))) ∧
    (0 < lam → ∃ w : E, (∃ b, IsMinOn (softObjective x y lam) univ (w, b)) ∧
      ∀ p, IsMinOn (softObjective x y lam) univ p → p.1 = w) := by
  refine ⟨fun q hq ↦ isMinOn_slackObjective_iff lam hq, fun hlam ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_isMinOn_softObjective x y hlam
  exact ⟨p.1, ⟨p.2, hp⟩, fun q hq ↦ fst_eq_of_isMinOn_softObjective hlam hq hp⟩

/-! ### Weak regularization recovers the hard margin -/

section HardMargin

variable {x : ι → E} {y : ι → ℝ} {p : E × ℝ} {α : ι → ℝ} {lam : ℝ}

/-- **The soft-margin objective dominates a multiplier bound.** Let `α` be a multiplier vector of
`p = (w⋆, b⋆)` and `λ ≥ 0` with `2 λ m α i ≤ 1` for every `i`, `m` the sample size. Then every
pair `q = (w, b)` satisfies `λ ‖w⋆‖² + λ ‖w - w⋆‖² ≤ softObjective x y λ q`. The pair `p` need
not be feasible. -/
theorem IsMarginMultiplier.mul_norm_sq_add_mul_norm_sub_sq_le_softObjective
    (hα : IsMarginMultiplier x y p α) (hlam : 0 ≤ lam)
    (hαlam : ∀ i, 2 * lam * Fintype.card ι * α i ≤ 1) (q : E × ℝ) :
    lam * ‖p.1‖ ^ 2 + lam * ‖q.1 - p.1‖ ^ 2 ≤ softObjective x y lam q := by
  have hs := hα.sum_eq_norm_sq
  obtain ⟨hα₀, -, hαy, hw⟩ := isMarginMultiplier_iff.1 hα
  -- the multiplier-weighted constraint slacks sum to `‖w⋆‖² - ⟪w, w⋆⟫`
  have hlin : ∑ i, α i * (1 - y i * (⟪q.1, x i⟫ + q.2)) = ‖p.1‖ ^ 2 - ⟪q.1, p.1⟫ := by
    have h := sum_mul_inner_add univ (fun i ↦ α i * y i) x q.1 q.2
    simp only [mul_assoc] at h
    simp only [mul_sub, mul_one, sum_sub_distrib, hs, h, ← hw, hαy, mul_zero, add_zero]
  -- each hinge value dominates `2 λ m α i` times its slack, since `2 λ m α i ∈ [0, 1]`
  have hkey : 2 * lam * (‖p.1‖ ^ 2 - ⟪q.1, p.1⟫) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - y i * (⟪q.1, x i⟫ + q.2)) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [← hlin]
      simp
    have hm : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [← hlin, mul_sum, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    set s := 1 - y i * (⟪q.1, x i⟫ + q.2)
    have ht₀ : 0 ≤ 2 * lam * Fintype.card ι * α i :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam) (Nat.cast_nonneg _)) (hα₀ i)
    have ht : 2 * lam * Fintype.card ι * α i * s ≤ max 0 s := by
      rcases le_total 0 s with hs | hs
      · exact (mul_le_of_le_one_left hs (hαlam i)).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos ht₀ hs).trans (le_max_left _ _)
    calc 2 * lam * (α i * s) = (Fintype.card ι : ℝ)⁻¹ * (2 * lam * Fintype.card ι * α i * s) := by
          field_simp
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * max 0 s :=
          mul_le_mul_of_nonneg_left ht (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [softObjective_def, norm_sub_sq_real]
  linear_combination hkey

/-- **Weak regularization recovers the hard margin.** Let `p` be feasible for the hard-margin
problem with a multiplier vector `α`, and let `λ > 0` with `2 λ m α i ≤ 1` for every `i`, `m` the
sample size. Then the minimizers of the soft-margin objective are exactly the hard-margin
solutions. In the form `½ ‖w‖² + C ∑ i, ξ i` of the soft margin, the condition reads
`C ≥ max α i`. -/
theorem isMinOn_softObjective_iff_isHardMarginSolution (hp : p ∈ hardFeasible x y)
    (hα : IsMarginMultiplier x y p α) (hlam : 0 < lam)
    (hαlam : ∀ i, 2 * lam * Fintype.card ι * α i ≤ 1) {q : E × ℝ} :
    IsMinOn (softObjective x y lam) univ q ↔ IsHardMarginSolution x y q := by
  have hbound := hα.mul_norm_sq_add_mul_norm_sub_sq_le_softObjective hlam.le hαlam
  have hpval : softObjective x y lam p = lam * ‖p.1‖ ^ 2 := softObjective_eq_mul_norm_sq_iff.2 hp
  have hpsol := (isHardMarginSolution_iff.1 (hα.isHardMarginSolution hp)).2
  constructor
  · intro hq
    have hle : softObjective x y lam q ≤ lam * ‖p.1‖ ^ 2 := hpval ▸ hq (mem_univ p)
    -- a minimizer has weight vector `w⋆`, and hence value `λ ‖w⋆‖²`, so it is feasible
    have hqp : q.1 = p.1 := by
      have h : ‖q.1 - p.1‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith [hbound q]) hlam
      exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
        (le_antisymm h (sq_nonneg _))))
    have hq' := hbound q
    rw [hqp, sub_self, norm_zero] at hq'
    have hqf : q ∈ hardFeasible x y :=
      softObjective_eq_mul_norm_sq_iff.1 (by rw [hqp]; linarith)
    exact isHardMarginSolution_iff.2 ⟨hqf, fun r hr ↦ hqp ▸ hpsol r hr⟩
  · intro hq
    obtain ⟨hqf, hqmin⟩ := isHardMarginSolution_iff.1 hq
    have hqp : ‖q.1‖ ≤ ‖p.1‖ := hqmin p hp
    refine isMinOn_univ_iff.2 fun r ↦ ?_
    rw [softObjective_eq_mul_norm_sq_iff.2 hqf]
    calc lam * ‖q.1‖ ^ 2 ≤ lam * ‖p.1‖ ^ 2 := by gcongr
      _ ≤ softObjective x y lam r := by
          linarith [hbound r, mul_nonneg hlam.le (sq_nonneg ‖r.1 - p.1‖)]

/-- **The soft margin for small regularization.** Let `p = (w⋆, b⋆)` solve the hard-margin
problem, and let `λ > 0` with `2 λ m ‖w⋆‖² ≤ 1`, `m` the sample size. Then the minimizers of the
soft-margin objective are exactly the hard-margin solutions. The labels are arbitrary real
numbers. -/
theorem IsHardMarginSolution.isMinOn_softObjective_iff (hp : IsHardMarginSolution x y p)
    (hlam : 0 < lam) (hle : 2 * lam * Fintype.card ι * ‖p.1‖ ^ 2 ≤ 1) {q : E × ℝ} :
    IsMinOn (softObjective x y lam) univ q ↔ IsHardMarginSolution x y q := by
  obtain ⟨α, hα⟩ := hp.exists_isMarginMultiplier
  have hα₀ := (isMarginMultiplier_iff.1 hα).1
  refine isMinOn_softObjective_iff_isHardMarginSolution (isHardMarginSolution_iff.1 hp).1 hα hlam
    fun i ↦ le_trans ?_ hle
  -- each entry of `α` is at most their sum `‖w⋆‖²`
  rw [← hα.sum_eq_norm_sq]
  have hc : 0 ≤ 2 * lam * Fintype.card ι := by positivity
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ ↦ hα₀ j) (mem_univ i)) hc

end HardMargin

end TauCeti
