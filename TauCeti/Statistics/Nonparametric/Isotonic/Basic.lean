/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.Group.CompleteLattice
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.UnitInterval
import TauCeti.Order.ConditionallyCompleteLattice.Indexed

/-!
# Isotonic least squares

For responses `y : ι → ℝ` and weights `w : ι → ℝ` on a finite linear order `ι` (for instance
`Fin n`), the isotonic least-squares fit is the monotone `θ` minimizing `∑ i, w i * (y i - θ i)²`.
It is defined here by the max–min formula of weighted block averages,

  `isotonicRegression w y i = max_{a ≤ i} min_{b ≥ i} (∑_{j=a}^b w j y j) / (∑_{j=a}^b w j)`.

## Main definitions

* `TauCeti.isotonicRegression w y`: the max–min formula.

## Main results

On a finite linear order:

* `TauCeti.monotone_isotonicRegression`: the fit is monotone, for all weights.
* `TauCeti.sum_mul_sub_isotonicRegression_mul_sub_nonpos`: for nonnegative weights, the
  variational inequality `∑ i, w i (y i - θ̂ i) (φ i - θ̂ i) ≤ 0` for every monotone `φ`.
* `TauCeti.sum_mul_sub_isotonicRegression_sq_lt`: for positive weights, every other monotone
  vector has a strictly larger weighted sum of squares.
* `TauCeti.isotonicRegression_eq_iInf_iSup`: for nonnegative weights, the fit is also given by
  the min–max formula at every index of positive weight.
* `TauCeti.isMinOn_isotonicRegression`: the three statements above together, for positive
  weights.
* `TauCeti.sum_mul_isotonicRegression`: `∑ i, w i θ̂ i = ∑ i, w i y i`, for nonnegative weights.
* `TauCeti.isotonicRegression_mono`: the fit is monotone in `y`, for nonnegative weights.
* `TauCeti.isotonicRegression_add_const`: the fit commutes with adding a constant, for positive
  weights.
* `TauCeti.isotonicRegression_properties`: the last three and the scaling law together, for
  positive weights.

Without finiteness: `TauCeti.isotonicRegression_smul`, the fit commutes with scaling by `c ≥ 0`,
for all weights, and `TauCeti.isotonicRegression_of_monotone`, a monotone `y` is its own fit,
for positive weights.

## Implementation notes

A minimizer exists by compactness: clamping a monotone vector to a box containing `y` does not
increase the loss. Its variational inequality, tested on indicator perturbations, gives a saddle
point of the block averages at each index, which identifies the minimizer with both the max–min
and the min–max formula.

## Attribution

The variational inequality and the identification with the max–min formula are adapted from
B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD),
`CKSD/Nonparametric/IsotonicRegression.lean` (`IsIsotonicRegressionEstimator.sum_mul_sub_nonpos`,
`isIsotonicRegressionEstimator_isotonicLeastSquares`), where the weights are `1` and the index
type is `Fin n`.

## References

* T. Robertson, F. T. Wright, R. L. Dykstra, *Order Restricted Statistical Inference*, Wiley,
  1988, Theorem 1.4.4 and (1.4.3), pp. 23–24.
-/

public section

open Finset

namespace TauCeti

section Definition

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] {w : ι → ℝ}

/-- The isotonic least-squares fit of `y` with weights `w`, by the max–min formula
`max_{a ≤ i} min_{b ≥ i} (∑_{j=a}^b w j y j) / (∑_{j=a}^b w j)`. For positive weights on a finite
linear order it is the monotone vector closest to `y` in the weighted Euclidean norm
(`isMinOn_isotonicRegression`). A block average with vanishing total weight is `0`, and the
supremum or infimum of an unbounded family is `0`. -/
noncomputable def isotonicRegression (w y : ι → ℝ) (i : ι) : ℝ :=
  ⨆ a : {a : ι // a ≤ i}, ⨅ b : {b : ι // i ≤ b},
    (∑ j ∈ Icc a.val b.val, w j * y j) / ∑ j ∈ Icc a.val b.val, w j

/-- The defining max–min formula of the isotonic fit. -/
theorem isotonicRegression_def (w y : ι → ℝ) (i : ι) :
    isotonicRegression w y i = ⨆ a : {a : ι // a ≤ i}, ⨅ b : {b : ι // i ≤ b},
      (∑ j ∈ Icc a.val b.val, w j * y j) / ∑ j ∈ Icc a.val b.val, w j :=
  (rfl)

/-- **The isotonic fit commutes with nonnegative scaling**: `θ̂(c y) = c θ̂(y)` for `0 ≤ c`,
for all weights. -/
theorem isotonicRegression_smul (w y : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    isotonicRegression w (c • y) = c • isotonicRegression w y := by
  funext i
  simp only [isotonicRegression_def, Pi.smul_apply, smul_eq_mul, Real.mul_iSup_of_nonneg hc,
    Real.mul_iInf_of_nonneg hc, ← mul_div_assoc, mul_sum, mul_left_comm c]

section Finite

variable [Finite ι]

/-- **The isotonic fit is monotone in the data**, for nonnegative weights on a finite linear
order. -/
theorem isotonicRegression_mono (hw : ∀ i, 0 ≤ w i) {y y' : ι → ℝ} (h : y ≤ y') :
    isotonicRegression w y ≤ isotonicRegression w y' := by
  intro i
  have : Nonempty {b : ι // i ≤ b} := ⟨⟨i, le_rfl⟩⟩
  simp only [isotonicRegression_def]
  exact ciSup_mono (Set.finite_range _).bddAbove fun a ↦
    ciInf_mono (Set.finite_range _).bddBelow fun b ↦
      div_le_div_of_nonneg_right
        (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (hw j)) (sum_nonneg fun j _ ↦ hw j)

/-- **The isotonic fit commutes with adding a constant**, for positive weights on a finite
linear order. -/
theorem isotonicRegression_add_const (hw : ∀ i, 0 < w i) (y : ι → ℝ) (d : ℝ) :
    isotonicRegression w (fun i ↦ y i + d) = fun i ↦ isotonicRegression w y i + d := by
  funext i
  have : Nonempty {a : ι // a ≤ i} := ⟨⟨i, le_rfl⟩⟩
  have : Nonempty {b : ι // i ≤ b} := ⟨⟨i, le_rfl⟩⟩
  simp only [isotonicRegression_def]
  rw [ciSup_add (Set.finite_range _).bddAbove]
  refine iSup_congr fun a ↦ ?_
  rw [ciInf_add (Set.finite_range _).bddBelow]
  refine iInf_congr fun b ↦ ?_
  have hD : 0 < ∑ j ∈ Icc a.val b.val, w j :=
    sum_pos (fun j _ ↦ hw j) ⟨a.val, left_mem_Icc.2 (a.property.trans b.property)⟩
  rw [div_add' _ _ _ hD.ne', mul_comm d, sum_mul, ← sum_add_distrib]
  simp only [mul_add]

end Finite

end Definition

/-! ### Existence of a minimizer and its variational inequality -/

section Minimizer

variable {ι : Type*} [Preorder ι] [Fintype ι] {w y θ : ι → ℝ}

/-- A weighted least-squares monotone fit exists, for nonnegative weights. -/
private theorem exists_monotone_forall_sum_le (hw : ∀ i, 0 ≤ w i) (y : ι → ℝ) :
    ∃ θ : ι → ℝ, Monotone θ ∧ ∀ φ : ι → ℝ, Monotone φ →
      ∑ i, w i * (y i - θ i) ^ 2 ≤ ∑ i, w i * (y i - φ i) ^ 2 := by
  -- a box containing `y`
  set R : ℝ := ∑ i, |y i|
  have hR : -R ≤ R := neg_le_self (sum_nonneg fun i _ ↦ abs_nonneg (y i))
  have hy (i : ι) : y i ∈ Set.Icc (-R) R :=
    abs_le.1 (single_le_sum (fun j _ ↦ abs_nonneg (y j)) (mem_univ i))
  let K : Set (ι → ℝ) := {θ | Monotone θ} ∩ Set.univ.pi fun _ ↦ Set.Icc (-R) R
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left isClosed_monotone
  obtain ⟨θ, hθK, hθ⟩ := hK.exists_isMinOn (f := fun θ ↦ ∑ i, w i * (y i - θ i) ^ 2)
    ⟨fun _ ↦ -R, monotone_const, fun _ _ ↦ Set.left_mem_Icc.2 hR⟩ (by fun_prop)
  refine ⟨θ, hθK.1, fun φ hφ ↦ ?_⟩
  -- clamping `φ` to the box does not increase the loss
  have hψ : (fun i ↦ (Set.projIcc (-R) R hR (φ i) : ℝ)) ∈ K :=
    ⟨fun i j hij ↦ Set.monotone_projIcc hR (hφ hij),
      fun i _ ↦ (Set.projIcc (-R) R hR (φ i)).property⟩
  refine (hθ hψ).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sq_le_sq.2 ?_) (hw i))
  have h := Set.abs_projIcc_sub_projIcc hR (c := y i) (d := φ i)
  rwa [Set.projIcc_of_mem hR (hy i)] at h

/-- The variational inequality of a least-squares monotone fit `θ`: the weighted residual has
nonpositive inner product with `φ - θ` for every monotone `φ`. The weights are arbitrary. -/
private theorem sum_mul_sub_mul_sub_nonpos_of_forall_sum_le (hθ : Monotone θ)
    (hmin : ∀ φ : ι → ℝ, Monotone φ →
      ∑ i, w i * (y i - θ i) ^ 2 ≤ ∑ i, w i * (y i - φ i) ^ 2)
    {φ : ι → ℝ} (hφ : Monotone φ) : ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0 := by
  set c := ∑ i, w i * (y i - θ i) * (φ i - θ i) with hc
  set W := ∑ i, w i * (φ i - θ i) ^ 2 with hW
  by_contra hpos
  rw [not_le] at hpos
  have hcW : 0 < c + |W| := add_pos_of_pos_of_nonneg hpos (abs_nonneg W)
  set t := c / (c + |W|)
  have ht0 : 0 < t := div_pos hpos hcW
  have ht1 : t ≤ 1 := (div_le_one hcW).2 (le_add_of_nonneg_right (abs_nonneg W))
  have hmono : Monotone fun i ↦ θ i + t * (φ i - θ i) := by
    intro i j hij
    simp only
    nlinarith [hθ hij, hφ hij]
  have hexp : ∑ i, w i * (y i - (θ i + t * (φ i - θ i))) ^ 2 =
      ∑ i, w i * (y i - θ i) ^ 2 - 2 * t * c + t ^ 2 * W := by
    rw [hc, hW, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hmin' := hmin _ hmono
  rw [hexp] at hmin'
  -- `2c ≤ tW ≤ t|W| < c`
  have h1 : 2 * c ≤ t * W := by nlinarith
  have h2 : t * |W| < c := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hcW]
    nlinarith [abs_nonneg W]
  have h3 : t * W ≤ t * |W| := mul_le_mul_of_nonneg_left (le_abs_self W) ht0.le
  linarith

/-! ### Consequences of the variational inequality

In the rest of this section `θ` is a vector satisfying the variational inequality `hvar`. -/

/-- The weighted residual of a vector satisfying the variational inequality has nonpositive
inner product with every monotone `ψ`. -/
private theorem sum_mul_sub_mul_nonpos_of_forall_nonpos
    (hvar : ∀ φ : ι → ℝ, Monotone φ → ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0)
    {ψ : ι → ℝ} (hψ : Monotone ψ) : ∑ i, w i * (y i - θ i) * ψ i ≤ 0 := by
  set P := ∑ i, w i * (y i - θ i) * ψ i with hP
  set T := ∑ i, w i * (y i - θ i) * θ i with hT
  have hT0 : 0 ≤ T := by
    have h := hvar (fun _ ↦ 0) monotone_const
    simp only [zero_sub, mul_neg, sum_neg_distrib] at h
    exact neg_nonpos.1 h
  by_contra hpos
  rw [not_le] at hpos
  -- test the variational inequality on the monotone vector `((T + 1) / P) ψ`
  have h := hvar (fun i ↦ (T + 1) / P * ψ i) (hψ.const_mul (div_nonneg (by linarith) hpos.le))
  have hexp : ∑ i, w i * (y i - θ i) * ((T + 1) / P * ψ i - θ i) = (T + 1) / P * P - T := by
    rw [hP, hT, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hexp, div_mul_cancel₀ _ hpos.ne'] at h
  linarith

/-- The weighted residual of a vector satisfying the variational inequality sums to zero. -/
private theorem sum_mul_sub_eq_zero_of_forall_nonpos
    (hvar : ∀ φ : ι → ℝ, Monotone φ → ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0) :
    ∑ i, w i * (y i - θ i) = 0 := by
  have h1 := sum_mul_sub_mul_nonpos_of_forall_nonpos hvar (ψ := fun _ ↦ 1) monotone_const
  have h2 := sum_mul_sub_mul_nonpos_of_forall_nonpos hvar (ψ := fun _ ↦ -1) monotone_const
  simp only [mul_one] at h1
  simp only [mul_neg, mul_one, sum_neg_distrib] at h2
  linarith

/-- The weighted residual of a vector satisfying the variational inequality has nonpositive sum
over every upper set. -/
private theorem sum_ite_mul_sub_nonpos_of_upper
    (hvar : ∀ φ : ι → ℝ, Monotone φ → ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0)
    (p : ι → Prop) [DecidablePred p] (hp : ∀ i j, i ≤ j → p i → p j) :
    ∑ i, (if p i then w i * (y i - θ i) else 0) ≤ 0 := by
  have hmono : Monotone fun i ↦ if p i then (1 : ℝ) else 0 := by
    intro i j hij
    by_cases hi : p i
    · simp [hi, hp i j hij hi]
    · simp only [hi, ↓reduceIte]
      split_ifs <;> norm_num
  refine (sum_congr rfl fun i _ ↦ ?_).trans_le (sum_mul_sub_mul_nonpos_of_forall_nonpos hvar hmono)
  split_ifs <;> ring

/-- The weighted residual of the fit has nonpositive sum over every set of indices that `θ`
separates strictly from its complement, such as a strict or weak sublevel set of `θ`. -/
private theorem sum_ite_mul_sub_nonpos_of_lt (hθ : Monotone θ)
    (hvar : ∀ φ : ι → ℝ, Monotone φ → ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0)
    (p : ι → Prop) [DecidablePred p] (hp : ∀ i j, p i → ¬ p j → θ i < θ j) :
    ∑ i, (if p i then w i * (y i - θ i) else 0) ≤ 0 := by
  by_cases h1 : ∃ i, p i
  swap
  · simp [not_exists.1 h1]
  by_cases h2 : ∃ j, ¬ p j
  swap
  · simp only [not_exists, not_not] at h2
    simpa [h2] using (sum_mul_sub_eq_zero_of_forall_nonpos hvar).le
  obtain ⟨i₀, hi₀⟩ := h1
  obtain ⟨j₀, hj₀⟩ := h2
  -- the gap between the largest value on `p` and the smallest value off `p`
  obtain ⟨i₁, hi₁, hmax⟩ := exists_max_image (univ.filter p) θ ⟨i₀, by simp [hi₀]⟩
  obtain ⟨j₁, hj₁, hmin⟩ := exists_min_image (univ.filter fun j ↦ ¬ p j) θ ⟨j₀, by simp [hj₀]⟩
  rw [mem_filter] at hi₁ hj₁
  have hg : 0 < θ j₁ - θ i₁ := sub_pos.2 (hp i₁ j₁ hi₁.2 hj₁.2)
  have hmono : Monotone fun i ↦ θ i + if p i then θ j₁ - θ i₁ else 0 := by
    intro i j hij
    have h := hθ hij
    by_cases hi : p i <;> by_cases hj : p j <;> simp only [hi, hj, ↓reduceIte, add_zero]
    · linarith
    · linarith [hmax i (by simp [hi]), hmin j (by simp [hj])]
    · exact absurd (hp j i hj hi) h.not_gt
    · exact h
  have h := hvar _ hmono
  refine nonpos_of_mul_nonpos_right ((le_of_eq ?_).trans h) hg
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

end Minimizer

section Saddle

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] [Fintype ι] {w y θ : ι → ℝ}

/-- At each index `i` there is a block start `a₀ ≤ i` such that the fit at `i` is at most the
weighted average of `y` over `[a₀, b]`, for every `b ≥ i`; stated without division. -/
private theorem exists_le_forall_mul_sum_le (hw : ∀ i, 0 ≤ w i) (hθ : Monotone θ)
    (hvar : ∀ φ : ι → ℝ, Monotone φ → ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0) (i : ι) :
    ∃ a₀ ≤ i, ∀ b, i ≤ b → θ i * ∑ j ∈ Icc a₀ b, w j ≤ ∑ j ∈ Icc a₀ b, w j * y j := by
  classical
  -- `a₀` is the first index of the superlevel set `{j | θ i ≤ θ j}`
  have hi : i ∈ univ.filter fun j ↦ θ i ≤ θ j := by simp
  have ha₀ := (mem_filter.1 (min'_mem _ ⟨i, hi⟩)).2
  have hmem (j : ι) : min' _ ⟨i, hi⟩ ≤ j ↔ θ i ≤ θ j :=
    ⟨fun h ↦ ha₀.trans (hθ h), fun h ↦ min'_le _ j (by simp [h])⟩
  refine ⟨_, min'_le _ i hi, fun b hb ↦ ?_⟩
  have h1 := sum_ite_mul_sub_nonpos_of_lt hθ hvar (fun j ↦ θ j < θ i)
    fun j k hj hk ↦ hj.trans_le (not_lt.1 hk)
  have h2 := sum_ite_mul_sub_nonpos_of_upper hvar (fun j ↦ b < j)
    fun j k hjk hj ↦ hj.trans_le hjk
  have h3 := sum_mul_sub_eq_zero_of_forall_nonpos hvar
  -- the residual over the block is the total minus the parts below `a₀` and above `b`
  have key : ∑ j ∈ Icc (min' _ ⟨i, hi⟩) b, w j * (y j - θ j) = ∑ j, w j * (y j - θ j) -
      ∑ j, (if θ j < θ i then w j * (y j - θ j) else 0) -
      ∑ j, (if b < j then w j * (y j - θ j) else 0) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← Fintype.sum_ite_mem]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [mem_Icc, hmem]
    by_cases hj : θ i ≤ θ j <;> by_cases hjb : j ≤ b
    · simp [hj, hjb, hj.not_gt, hjb.not_gt]
    · simp [hj, hjb, hj.not_gt, not_le.1 hjb]
    · simp [hj, hjb, not_le.1 hj, hjb.not_gt]
    · exact absurd (hθ (hb.trans (not_le.1 hjb).le)) hj
  have h4 : θ i * ∑ j ∈ Icc (min' _ ⟨i, hi⟩) b, w j ≤ ∑ j ∈ Icc (min' _ ⟨i, hi⟩) b, w j * θ j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((hmem j).1 (mem_Icc.1 hj).1) (hw j)
  have h5 : ∑ j ∈ Icc (min' _ ⟨i, hi⟩) b, w j * y j = ∑ j ∈ Icc (min' _ ⟨i, hi⟩) b, w j * θ j +
      ∑ j ∈ Icc (min' _ ⟨i, hi⟩) b, w j * (y j - θ j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  linarith

/-- At each index `i` there is a block end `b₀ ≥ i` such that the fit at `i` is at least the
weighted average of `y` over `[a, b₀]`, for every `a ≤ i`; stated without division. -/
private theorem exists_ge_forall_sum_le_mul (hw : ∀ i, 0 ≤ w i) (hθ : Monotone θ)
    (hvar : ∀ φ : ι → ℝ, Monotone φ → ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0) (i : ι) :
    ∃ b₀, i ≤ b₀ ∧ ∀ a ≤ i, ∑ j ∈ Icc a b₀, w j * y j ≤ θ i * ∑ j ∈ Icc a b₀, w j := by
  classical
  -- `b₀` is the last index of the sublevel set `{j | θ j ≤ θ i}`
  have hi : i ∈ univ.filter fun j ↦ θ j ≤ θ i := by simp
  have hb₀ := (mem_filter.1 (max'_mem _ ⟨i, hi⟩)).2
  have hmem (j : ι) : j ≤ max' _ ⟨i, hi⟩ ↔ θ j ≤ θ i :=
    ⟨fun h ↦ (hθ h).trans hb₀, fun h ↦ le_max' _ j (by simp [h])⟩
  refine ⟨_, le_max' _ i hi, fun a ha ↦ ?_⟩
  have h1 := sum_ite_mul_sub_nonpos_of_lt hθ hvar (fun j ↦ θ j ≤ θ i)
    fun j k hj hk ↦ hj.trans_lt (not_le.1 hk)
  have h2 := sum_ite_mul_sub_nonpos_of_upper hvar (fun j ↦ a ≤ j) fun j k hjk hj ↦ hj.trans hjk
  have h3 := sum_mul_sub_eq_zero_of_forall_nonpos hvar
  -- the residual over the block, by inclusion and exclusion
  have key : ∑ j ∈ Icc a (max' _ ⟨i, hi⟩), w j * (y j - θ j) =
      ∑ j, (if a ≤ j then w j * (y j - θ j) else 0) +
      ∑ j, (if θ j ≤ θ i then w j * (y j - θ j) else 0) - ∑ j, w j * (y j - θ j) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← Fintype.sum_ite_mem]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [mem_Icc, hmem]
    by_cases hj : θ j ≤ θ i <;> by_cases haj : a ≤ j
    · simp [hj, haj]
    · simp [hj, haj]
    · simp [hj, haj]
    · exact absurd (hθ ((not_le.1 haj).le.trans ha)) hj
  have h4 : ∑ j ∈ Icc a (max' _ ⟨i, hi⟩), w j * θ j ≤ θ i * ∑ j ∈ Icc a (max' _ ⟨i, hi⟩), w j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [mul_comm (θ i)]
    exact mul_le_mul_of_nonneg_left ((hmem j).1 (mem_Icc.1 hj).2) (hw j)
  have h5 : ∑ j ∈ Icc a (max' _ ⟨i, hi⟩), w j * y j = ∑ j ∈ Icc a (max' _ ⟨i, hi⟩), w j * θ j +
      ∑ j ∈ Icc a (max' _ ⟨i, hi⟩), w j * (y j - θ j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  linarith

/-- A monotone vector satisfying the variational inequality is given by the max–min formula and
by the min–max formula at every index of positive weight, for nonnegative weights. -/
private theorem isotonicRegression_eq_of_forall_nonpos (hw : ∀ i, 0 ≤ w i) (hθ : Monotone θ)
    (hvar : ∀ φ : ι → ℝ, Monotone φ → ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0)
    {i : ι} (hi : 0 < w i) :
    isotonicRegression w y i = θ i ∧ ⨅ b : {b : ι // i ≤ b}, ⨆ a : {a : ι // a ≤ i},
      (∑ j ∈ Icc a.val b.val, w j * y j) / ∑ j ∈ Icc a.val b.val, w j = θ i := by
  obtain ⟨a₀, ha₀, hlow⟩ := exists_le_forall_mul_sum_le hw hθ hvar i
  obtain ⟨b₀, hb₀, hup⟩ := exists_ge_forall_sum_le_mul hw hθ hvar i
  -- a block containing `i` has positive weight
  have hD (a b : ι) (ha : a ≤ i) (hb : i ≤ b) : 0 < ∑ j ∈ Icc a b, w j :=
    sum_pos' (fun j _ ↦ hw j) ⟨i, mem_Icc.2 ⟨ha, hb⟩, hi⟩
  -- `(a₀, b₀)` is a saddle point of the block averages, with value `θ i`
  have hle (a : {a : ι // a ≤ i}) :
      (∑ j ∈ Icc a.val b₀, w j * y j) / ∑ j ∈ Icc a.val b₀, w j ≤ θ i :=
    (div_le_iff₀ (hD _ _ a.property hb₀)).2 (hup a.val a.property)
  have hge (b : {b : ι // i ≤ b}) :
      θ i ≤ (∑ j ∈ Icc a₀ b.val, w j * y j) / ∑ j ∈ Icc a₀ b.val, w j :=
    (le_div_iff₀ (hD _ _ ha₀ b.property)).2 (hlow b.val b.property)
  exact ⟨ciSup_ciInf_eq_of_forall_le_of_forall_le (i₀ := ⟨a₀, ha₀⟩) (j₀ := ⟨b₀, hb₀⟩)
      (fun _ ↦ (Set.finite_range _).bddBelow) hle hge,
    ciInf_ciSup_eq_of_forall_le_of_forall_le (i₀ := ⟨a₀, ha₀⟩) (j₀ := ⟨b₀, hb₀⟩)
      (fun _ ↦ (Set.finite_range _).bddAbove) hle hge⟩

end Saddle

/-! ### The characterization -/

section Characterization

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] {w y : ι → ℝ}

/-- **The isotonic fit is monotone**, for all weights on a finite linear order: the max–min
formula takes its supremum over more block starts and its infimum over fewer block ends as the
index grows. -/
theorem monotone_isotonicRegression [Finite ι] (w y : ι → ℝ) :
    Monotone (isotonicRegression w y) := by
  intro i i' hii'
  have : Nonempty {a : ι // a ≤ i} := ⟨⟨i, le_rfl⟩⟩
  have : Nonempty {b : ι // i' ≤ b} := ⟨⟨i', le_rfl⟩⟩
  simp only [isotonicRegression_def]
  exact ciSup_le fun a ↦ le_ciSup_of_le (Set.finite_range _).bddAbove
    ⟨a.val, a.property.trans hii'⟩
    (le_ciInf fun b ↦ ciInf_le (Set.finite_range _).bddBelow
      (⟨b.val, hii'.trans b.property⟩ : {b : ι // i ≤ b}))

/-- For nonnegative weights there is a monotone vector satisfying the variational inequality
that agrees with the max–min formula and with the min–max formula at every index of positive
weight. -/
private theorem exists_monotone_forall_nonpos_and_eq [Fintype ι] (hw : ∀ i, 0 ≤ w i)
    (y : ι → ℝ) :
    ∃ θ : ι → ℝ, Monotone θ ∧
      (∀ φ : ι → ℝ, Monotone φ → ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0) ∧
      ∀ i, 0 < w i → isotonicRegression w y i = θ i ∧
        ⨅ b : {b : ι // i ≤ b}, ⨆ a : {a : ι // a ≤ i},
          (∑ j ∈ Icc a.val b.val, w j * y j) / ∑ j ∈ Icc a.val b.val, w j = θ i := by
  obtain ⟨θ, hθ, hmin⟩ := exists_monotone_forall_sum_le hw y
  have hvar (φ : ι → ℝ) (hφ : Monotone φ) : ∑ i, w i * (y i - θ i) * (φ i - θ i) ≤ 0 :=
    sum_mul_sub_mul_sub_nonpos_of_forall_sum_le hθ hmin hφ
  exact ⟨θ, hθ, hvar, fun i hi ↦ isotonicRegression_eq_of_forall_nonpos hw hθ hvar hi⟩

/-- **The variational inequality of the isotonic fit** `θ̂`, for nonnegative weights: the
weighted residual `w (y - θ̂)` has nonpositive inner product with `φ - θ̂` for every monotone
`φ`. -/
theorem sum_mul_sub_isotonicRegression_mul_sub_nonpos [Fintype ι] (hw : ∀ i, 0 ≤ w i)
    (y : ι → ℝ) {φ : ι → ℝ} (hφ : Monotone φ) :
    ∑ i, w i * (y i - isotonicRegression w y i) * (φ i - isotonicRegression w y i) ≤ 0 := by
  obtain ⟨θ, -, hvar, h⟩ := exists_monotone_forall_nonpos_and_eq hw y
  refine (sum_congr rfl fun i _ ↦ ?_).trans_le (hvar φ hφ)
  -- the fit is `θ i` where the weight is positive, and the term vanishes where it is zero
  rcases (hw i).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul, zero_mul, zero_mul]
  · rw [(h i hpos).1]

/-- **The max–min and min–max formulas of the isotonic fit agree** at every index of positive
weight, for nonnegative weights. -/
theorem isotonicRegression_eq_iInf_iSup [Finite ι] (hw : ∀ i, 0 ≤ w i) (y : ι → ℝ) {i : ι}
    (hi : 0 < w i) :
    isotonicRegression w y i = ⨅ b : {b : ι // i ≤ b}, ⨆ a : {a : ι // a ≤ i},
      (∑ j ∈ Icc a.val b.val, w j * y j) / ∑ j ∈ Icc a.val b.val, w j := by
  have := Fintype.ofFinite ι
  obtain ⟨θ, -, -, h⟩ := exists_monotone_forall_nonpos_and_eq hw y
  exact (h i hi).1.trans (h i hi).2.symm

/-- **The isotonic fit is the unique weighted least-squares monotone fit**: for positive
weights, every monotone `θ` other than the fit has a strictly larger weighted sum of squares. -/
theorem sum_mul_sub_isotonicRegression_sq_lt [Fintype ι] (hw : ∀ i, 0 < w i) (y : ι → ℝ) {θ : ι → ℝ}
    (hθ : Monotone θ) (hne : θ ≠ isotonicRegression w y) :
    ∑ i, w i * (y i - isotonicRegression w y i) ^ 2 < ∑ i, w i * (y i - θ i) ^ 2 := by
  have hvar := sum_mul_sub_isotonicRegression_mul_sub_nonpos (fun i ↦ (hw i).le) y hθ
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hpos : 0 < ∑ i, w i * (θ i - isotonicRegression w y i) ^ 2 :=
    sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))
      ⟨k, mem_univ k, mul_pos (hw k) (sq_pos_of_ne_zero (sub_ne_zero.2 hk))⟩
  -- expand the square around the fit
  have hexp : ∑ i, w i * (y i - θ i) ^ 2 = ∑ i, w i * (y i - isotonicRegression w y i) ^ 2 +
      ∑ i, w i * (θ i - isotonicRegression w y i) ^ 2 -
      2 * ∑ i, w i * (y i - isotonicRegression w y i) * (θ i - isotonicRegression w y i) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Characterization of the isotonic fit** (Robertson–Wright–Dykstra, Theorem 1.4.4 and
(1.4.3)): for positive weights on a finite linear order, the max–min formula
`isotonicRegression w y` is monotone, it is the unique minimizer of `θ ↦ ∑ i, w i (y i - θ i)²`
over the monotone `θ`, and it equals the min–max formula of the same weighted block averages. -/
theorem isMinOn_isotonicRegression [Fintype ι] (w y : ι → ℝ) (hw : ∀ i, 0 < w i) :
    Monotone (isotonicRegression w y) ∧
      (∀ θ : ι → ℝ, Monotone θ → θ ≠ isotonicRegression w y →
        ∑ i, w i * (y i - isotonicRegression w y i) ^ 2 < ∑ i, w i * (y i - θ i) ^ 2) ∧
      ∀ i, isotonicRegression w y i =
        ⨅ b : {b : ι // i ≤ b}, ⨆ a : {a : ι // a ≤ i},
          (∑ j ∈ Icc a.val b.val, w j * y j) / ∑ j ∈ Icc a.val b.val, w j :=
  ⟨monotone_isotonicRegression w y,
    fun _ hθ hne ↦ sum_mul_sub_isotonicRegression_sq_lt hw y hθ hne,
    fun i ↦ isotonicRegression_eq_iInf_iSup (fun j ↦ (hw j).le) y (hw i)⟩

/-! ### Properties -/

/-- **The isotonic fit preserves the weighted sum**: `∑ i, w i θ̂ i = ∑ i, w i y i`, for
nonnegative weights. -/
theorem sum_mul_isotonicRegression [Fintype ι] (hw : ∀ i, 0 ≤ w i) (y : ι → ℝ) :
    ∑ i, w i * isotonicRegression w y i = ∑ i, w i * y i := by
  have h := sum_mul_sub_eq_zero_of_forall_nonpos
    fun φ hφ ↦ sum_mul_sub_isotonicRegression_mul_sub_nonpos hw y hφ
  simp only [mul_sub, sum_sub_distrib] at h
  linarith

/-- **A monotone vector is its own isotonic fit**, for positive weights. -/
theorem isotonicRegression_of_monotone (hw : ∀ i, 0 < w i) (hy : Monotone y) :
    isotonicRegression w y = y := by
  funext i
  have hD (a b : ι) (hab : a ≤ b) : 0 < ∑ j ∈ Icc a b, w j :=
    sum_pos (fun j _ ↦ hw j) ⟨a, left_mem_Icc.2 hab⟩
  -- the average of a monotone `y` over `[a, b]` lies between `y a` and `y b`
  have hlo (a b : ι) (hab : a ≤ b) :
      y a ≤ (∑ j ∈ Icc a b, w j * y j) / ∑ j ∈ Icc a b, w j := by
    rw [le_div_iff₀ (hD a b hab), mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hy (mem_Icc.1 hj).1) (hw j).le
  have hhi (a b : ι) (hab : a ≤ b) :
      (∑ j ∈ Icc a b, w j * y j) / ∑ j ∈ Icc a b, w j ≤ y b := by
    rw [div_le_iff₀ (hD a b hab), mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [mul_comm (y b)]
    exact mul_le_mul_of_nonneg_left (hy (mem_Icc.1 hj).2) (hw j).le
  rw [isotonicRegression_def]
  exact ciSup_ciInf_eq_of_forall_le_of_forall_le (i₀ := ⟨i, le_rfl⟩) (j₀ := ⟨i, le_rfl⟩)
    (fun a ↦ ⟨y a.val, Set.forall_mem_range.2 fun b ↦ hlo _ _ (a.property.trans b.property)⟩)
    (fun a ↦ hhi _ _ a.property) (fun b ↦ hlo _ _ b.property)

/-- **Properties of the isotonic fit**: for positive weights on a finite linear order, the fit
preserves the weighted sum, is monotone in the data, and commutes with adding constants and with
positive scaling. -/
theorem isotonicRegression_properties [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∀ y, ∑ i, w i * isotonicRegression w y i = ∑ i, w i * y i) ∧
    (∀ y y' : ι → ℝ, y ≤ y' → isotonicRegression w y ≤ isotonicRegression w y') ∧
    (∀ (y : ι → ℝ) (d : ℝ),
      isotonicRegression w (fun i ↦ y i + d) = fun i ↦ isotonicRegression w y i + d) ∧
    ∀ (y : ι → ℝ) {c : ℝ}, 0 < c →
      isotonicRegression w (c • y) = c • isotonicRegression w y :=
  ⟨sum_mul_isotonicRegression fun i ↦ (hw i).le,
    fun _ _ h ↦ isotonicRegression_mono (fun i ↦ (hw i).le) h,
    isotonicRegression_add_const hw, fun y _ hc ↦ isotonicRegression_smul w y hc.le⟩

end Characterization

end TauCeti
