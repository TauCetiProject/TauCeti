/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Probability.Kernel.Matrix.AcceptReject
public import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Basic.ENNReal.Real
import TauCeti.Probability.Kernel.Matrix.Transition

/-!
# The Metropolis–Hastings kernel on a finite state space

Let `ι` be a finite state space, `q` a proposal matrix and `π : ι → ℝ` a family of weights. The
**Metropolis acceptance** of a move from `x` to `y` is `min 1 (π y q y x / (π x q x y))`, and `1`
when `π x q x y = 0`. The **Metropolis–Hastings kernel** is the accept–reject kernel
`TauCeti.acceptRejectKernel` (in `TauCeti.Probability.Kernel.Matrix.AcceptReject`) of `q` and this
acceptance.

For nonnegative weights and a nonnegative proposal whose rows sum to at most `1`, the kernel is
Markov. For a nonnegative proposal it satisfies detailed balance with respect to the weight
measure `∑ x, ofReal (π x) • δ_x` of the positive parts of the weights, in Mathlib's form
`Kernel.IsReversible`. The key identity is that
for nonnegative weights the probability flux `π x q x y` times the acceptance is
`min (π x q x y) (π y q y x)`, which is symmetric in `x` and `y`. States of negative weight
have mass `0` in the weight measure and receive no flux from states of nonnegative weight.
Invariance of the weight measure then follows from Mathlib's `Kernel.IsReversible.invariant`.

## Main definitions

* `TauCeti.metropolisAcceptance π q x y`: the acceptance probability of a move from `x` to `y`.
* `TauCeti.metropolisHastingsMatrix π q`, `TauCeti.metropolisHastingsKernel π q`: the
  accept–reject matrix and kernel of `q` and the Metropolis acceptance.

## Main results

* `TauCeti.isSymm_diagonal_mul_metropolisHastingsMatrix`: detailed balance in matrix form.
* `TauCeti.isMarkovKernel_metropolisHastingsKernel`: the Metropolis–Hastings kernel is Markov.
* `TauCeti.isReversible_metropolisHastingsKernel`: the kernel is reversible for the weight
  measure.
* `ProbabilityTheory.Kernel.IsReversible.real_singleton_le_metropolisHastingsKernel`: a kernel
  that is reversible with respect to `π` and moves at most as often as the proposal moves at most as
  often as the Metropolis–Hastings kernel.

The definitions and the matrix computations are adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), files `CKSD/Bayes/Basic.lean` and
`CKSD/Bayes/MonteCarlo/MetropolisHastings.lean`.

## References

* C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer (2004),
  Theorem 7.2.
* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 11,
  Section 11.4.1, proof of Lemma 11.1, for the comparison with other reversible kernels.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*}

/-- The **Metropolis acceptance** probability `min 1 (π y q y x / (π x q x y))` of a move from
`x` to `y`, for weights `π` and a proposal `q`; it is `1` when `π x q x y = 0`. -/
def metropolisAcceptance (π : ι → ℝ) (q : Matrix ι ι ℝ) (x y : ι) : ℝ :=
  if π x * q x y = 0 then 1 else min 1 (π y * q y x / (π x * q x y))

theorem metropolisAcceptance_def (π : ι → ℝ) (q : Matrix ι ι ℝ) (x y : ι) :
    metropolisAcceptance π q x y =
      if π x * q x y = 0 then 1 else min 1 (π y * q y x / (π x * q x y)) := (rfl)

@[simp]
theorem metropolisAcceptance_of_mul_eq_zero {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (h : π x * q x y = 0) : metropolisAcceptance π q x y = 1 :=
  by simp [metropolisAcceptance_def, h]

theorem metropolisAcceptance_of_mul_ne_zero {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (h : π x * q x y ≠ 0) :
    metropolisAcceptance π q x y = min 1 (π y * q y x / (π x * q x y)) := by
  simp [metropolisAcceptance_def, h]

/-- For a proposal with `q y x = q x y ≠ 0` and `π x ≠ 0`, the acceptance is
`min 1 (π y / π x)`. -/
theorem metropolisAcceptance_of_eq {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (hq : q y x = q x y) (hqxy : q x y ≠ 0) (hπ : π x ≠ 0) :
    metropolisAcceptance π q x y = min 1 (π y / π x) := by
  rw [metropolisAcceptance_of_mul_ne_zero (mul_ne_zero hπ hqxy), hq,
    mul_div_mul_right _ _ hqxy]

/-- The acceptance is at most `1`. -/
theorem metropolisAcceptance_le_one (π : ι → ℝ) (q : Matrix ι ι ℝ) (x y : ι) :
    metropolisAcceptance π q x y ≤ 1 := by
  rw [metropolisAcceptance_def]
  split_ifs
  exacts [le_rfl, min_le_left _ _]

/-- For nonnegative weights and proposal at `x` and `y`, the acceptance is nonnegative. -/
theorem metropolisAcceptance_nonneg {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι} (hx : 0 ≤ π x)
    (hy : 0 ≤ π y) (hxy : 0 ≤ q x y) (hyx : 0 ≤ q y x) : 0 ≤ metropolisAcceptance π q x y := by
  rw [metropolisAcceptance_def]
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg (mul_nonneg hy hyx) (mul_nonneg hx hxy))

/-- The accepted flux `π x q x y` times the acceptance is `min (π x q x y) (π y q y x)`, for
nonnegative weights and proposal. -/
theorem mul_mul_metropolisAcceptance_eq_min {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (hx : 0 ≤ π x) (hy : 0 ≤ π y) (hxy : 0 ≤ q x y) (hyx : 0 ≤ q y x) :
    π x * q x y * metropolisAcceptance π q x y = min (π x * q x y) (π y * q y x) := by
  by_cases h : π x * q x y = 0
  · rw [h, zero_mul, min_eq_left (mul_nonneg hy hyx)]
  · rw [metropolisAcceptance_of_mul_ne_zero h, mul_min_of_nonneg _ _ (mul_nonneg hx hxy),
      mul_one, mul_div_cancel₀ _ h]

/-- From a state of nonnegative weight, a move towards a state of negative weight has
nonpositive accepted flux `π x q x y` times the acceptance, for a nonnegative proposal. -/
theorem mul_mul_metropolisAcceptance_nonpos {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (hx : 0 ≤ π x) (hy : π y < 0) (hxy : 0 ≤ q x y) (hyx : 0 ≤ q y x) :
    π x * q x y * metropolisAcceptance π q x y ≤ 0 := by
  rcases (mul_nonneg hx hxy).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · rw [metropolisAcceptance_of_mul_ne_zero h.ne', mul_min_of_nonneg _ _ h.le, mul_one,
      mul_div_cancel₀ _ h.ne']
    exact (min_le_right _ _).trans (mul_nonpos_of_nonpos_of_nonneg hy.le hyx)

variable [Fintype ι] [DecidableEq ι]

/-- The **Metropolis–Hastings transition matrix**: the accept–reject matrix of the proposal `q`
and the Metropolis acceptance. -/
abbrev metropolisHastingsMatrix (π : ι → ℝ) (q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  acceptRejectMatrix q (metropolisAcceptance π q)

/-- For nonnegative weights and a nonnegative proposal with rows summing to at most `1`, the
entries of the Metropolis–Hastings matrix are nonnegative. -/
theorem metropolisHastingsMatrix_nonneg {π : ι → ℝ} {q : Matrix ι ι ℝ} (hπ : 0 ≤ π)
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (x y : ι) :
    0 ≤ metropolisHastingsMatrix π q x y :=
  acceptRejectMatrix_nonneg (hq x) (hq₁ x)
    (fun z ↦ metropolisAcceptance_nonneg (hπ x) (hπ z) (hq x z) (hq z x))
    (metropolisAcceptance_le_one π q x) y

/-- **Detailed balance** at a pair of states: for nonnegative weights and proposal at `x` and
`y`, `π x P x y = π y P y x`. -/
theorem mul_metropolisHastingsMatrix_comm {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (hx : 0 ≤ π x) (hy : 0 ≤ π y) (hxy : 0 ≤ q x y) (hyx : 0 ≤ q y x) :
    π x * metropolisHastingsMatrix π q x y = π y * metropolisHastingsMatrix π q y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  simp only [acceptRejectMatrix_apply_of_ne _ _ h, acceptRejectMatrix_apply_of_ne _ _ h.symm]
  rw [← mul_assoc, ← mul_assoc, mul_mul_metropolisAcceptance_eq_min hx hy hxy hyx,
    mul_mul_metropolisAcceptance_eq_min hy hx hyx hxy, min_comm]

/-- **Detailed balance**: for nonnegative weights and proposal,
`π x P x y = π y P y x`, that is, `diagonal π * P` is symmetric. -/
theorem isSymm_diagonal_mul_metropolisHastingsMatrix {π : ι → ℝ} {q : Matrix ι ι ℝ}
    (hπ : 0 ≤ π) (hq : ∀ x y, 0 ≤ q x y) :
    (Matrix.diagonal π * metropolisHastingsMatrix π q).IsSymm :=
  Matrix.IsSymm.ext fun x y ↦ by
    simpa only [Matrix.diagonal_mul] using
      mul_metropolisHastingsMatrix_comm (hπ y) (hπ x) (hq y x) (hq x y)

/-- Detailed balance for the positive parts of the weights and of the entries of the
Metropolis–Hastings matrix, for a nonnegative proposal. -/
theorem toNNReal_mul_toNNReal_metropolisHastingsMatrix_comm {π : ι → ℝ} {q : Matrix ι ι ℝ}
    (hq : ∀ x y, 0 ≤ q x y) (x y : ι) :
    (π x).toNNReal * (metropolisHastingsMatrix π q x y).toNNReal =
      (π y).toNNReal * (metropolisHastingsMatrix π q y x).toNNReal := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  -- A state of negative weight carries no flux in either direction.
  have hneg {a b : ι} (hab : a ≠ b) (hb : π b < 0) :
      (π a).toNNReal * (metropolisHastingsMatrix π q a b).toNNReal = 0 := by
    rcases le_or_gt (π a) 0 with ha | ha
    · rw [Real.toNNReal_of_nonpos ha, zero_mul]
    simp only [← Real.toNNReal_mul ha.le, acceptRejectMatrix_apply_of_ne _ _ hab, ← mul_assoc]
    exact Real.toNNReal_of_nonpos (mul_mul_metropolisAcceptance_nonpos ha.le hb (hq a b) (hq b a))
  rcases lt_or_ge (π y) 0 with hy | hy
  · rw [hneg hxy hy, Real.toNNReal_of_nonpos hy.le, zero_mul]
  rcases lt_or_ge (π x) 0 with hx | hx
  · rw [hneg (Ne.symm hxy) hx, Real.toNNReal_of_nonpos hx.le, zero_mul]
  rw [← Real.toNNReal_mul hx, ← Real.toNNReal_mul hy,
    mul_metropolisHastingsMatrix_comm hx hy (hq x y) (hq y x)]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The **Metropolis–Hastings kernel**: the accept–reject kernel of the proposal `q` and the
Metropolis acceptance, with transition matrix `metropolisHastingsMatrix π q`. -/
abbrev metropolisHastingsKernel (π : ι → ℝ) (q : Matrix ι ι ℝ) : Kernel ι ι :=
  acceptRejectKernel q (metropolisAcceptance π q)

/-- For nonnegative weights and a nonnegative proposal whose rows sum to at most `1`, the
Metropolis–Hastings kernel is Markov. -/
theorem isMarkovKernel_metropolisHastingsKernel {π : ι → ℝ} {q : Matrix ι ι ℝ} (hπ : 0 ≤ π)
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) :
    IsMarkovKernel (metropolisHastingsKernel π q) :=
  isMarkovKernel_acceptRejectKernel hq hq₁
    (fun x y ↦ metropolisAcceptance_nonneg (hπ x) (hπ y) (hq x y) (hq y x))
    (metropolisAcceptance_le_one π q)

/-- **Reversibility** of the Metropolis–Hastings kernel: for a nonnegative proposal, the kernel
satisfies detailed balance with respect to the weight measure `∑ x, ofReal (π x) • δ_x` of the
positive parts of the weights. -/
theorem isReversible_metropolisHastingsKernel {π : ι → ℝ} {q : Matrix ι ι ℝ}
    (hq : ∀ x y, 0 ≤ q x y) :
    (metropolisHastingsKernel π q).IsReversible
      (∑ x, ENNReal.ofReal (π x) • Measure.dirac x) := by
  set w : Measure ι := ∑ x, ENNReal.ofReal (π x) • Measure.dirac x with hw_def
  have hw (a : ι) : w {a} = ENNReal.ofReal (π a) := by
    rw [hw_def, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]
  have : IsFiniteMeasure w := by
    have (x : ι) := (Measure.dirac x).smul_finite (ENNReal.ofReal_ne_top (r := π x))
    rw [hw_def]
    infer_instance
  rw [Kernel.isReversible_iff_isSymm_diagonal_mul]
  refine Matrix.IsSymm.ext fun a b ↦ ?_
  simp only [Matrix.diagonal_mul, toMatrix_acceptRejectKernel_apply, hw,
    ENNReal.toNNReal_ofReal]
  exact toNNReal_mul_toNNReal_metropolisHastingsMatrix_comm hq b a

/-- The Metropolis–Hastings kernel for the point masses of a finite measure `π` is reversible with
respect to `π`. -/
theorem _root_.MeasureTheory.Measure.isReversible_metropolisHastingsKernel_measureReal
    (π : Measure ι) [IsFiniteMeasure π]
    {q : Matrix ι ι ℝ} (hq : ∀ x y, 0 ≤ q x y) :
    (metropolisHastingsKernel (fun x ↦ π.real {x}) q).IsReversible π := by
  have h := isReversible_metropolisHastingsKernel (π := fun x ↦ π.real {x}) hq
  rwa [Finset.sum_congr rfl fun x _ ↦ by rw [ofReal_measureReal], ← Measure.sum_fintype,
    Measure.sum_smul_dirac] at h

/-- If a kernel `κ` is reversible with respect to `π` and moves from `x` to `y` and back at most as
often as the proposal `q`, then it moves from `x` to `y` at most as often as the
Metropolis–Hastings kernel for `π` and `q`. -/
theorem _root_.ProbabilityTheory.Kernel.IsReversible.real_singleton_le_metropolisHastingsKernel
    {κ : Kernel ι ι} {π : Measure ι} {q : Matrix ι ι ℝ}
    (hκ : κ.IsReversible π) {x y : ι} (hxy : x ≠ y) (h : (κ x).real {y} ≤ q x y)
    (h' : (κ y).real {x} ≤ q y x) :
    (κ x).real {y} ≤ (metropolisHastingsKernel (fun x ↦ π.real {x}) q x).real {y} := by
  have hq : 0 ≤ q x y := measureReal_nonneg.trans h
  have hq' : 0 ≤ q y x := measureReal_nonneg.trans h'
  rw [measureReal_def (metropolisHastingsKernel _ q x), acceptRejectKernel_apply_singleton,
    acceptRejectMatrix_apply_of_ne _ _ hxy, ENNReal.toReal_ofReal (mul_nonneg hq
      (metropolisAcceptance_nonneg (π := fun x ↦ π.real {x}) measureReal_nonneg measureReal_nonneg
        hq hq'))]
  rcases (measureReal_nonneg (μ := π) (s := {x})).eq_or_lt with hx | hx
  · -- a state of mass `0` accepts every proposal
    rwa [metropolisAcceptance_of_mul_eq_zero (by rw [← hx, zero_mul]), mul_one]
  · refine le_of_mul_le_mul_left ?_ hx
    rw [← mul_assoc, mul_mul_metropolisAcceptance_eq_min (π := fun x ↦ π.real {x})
      measureReal_nonneg measureReal_nonneg hq hq']
    refine le_min (mul_le_mul_of_nonneg_left h hx.le) ?_
    have hbal := hκ.measureReal_mul_transitionMatrix x y
    simp only [Kernel.transitionMatrix_apply] at hbal
    rw [hbal]
    exact mul_le_mul_of_nonneg_left h' measureReal_nonneg

end TauCeti
