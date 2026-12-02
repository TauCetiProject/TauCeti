/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.Kernel.MetropolisHastings
import TauCeti.Basic.ENNReal.Real

/-!
# The Metropolis–Hastings kernel on a finite state space

Let `ι` be a finite state space, `π : ι → ℝ` a family of weights and `q` a proposal matrix.
The **Metropolis acceptance** of a move from `x` to `y` is `min 1 (π y q y x / (π x q x y))`,
and `1` when `π x q x y = 0`. The **Metropolis–Hastings kernel** moves from `x` to `y ≠ x` with
probability `q x y` times the acceptance, and stays at `x` with the remaining probability.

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
* `TauCeti.metropolisHastingsMatrix π q`: the transition matrix of the chain.
* `TauCeti.metropolisHastingsKernel π q`: the kernel with that transition matrix (negative
  entries clipped to `0`).

## Main results

* `TauCeti.isSymm_diagonal_mul_metropolisHastingsMatrix`: detailed balance in matrix form.
* `TauCeti.metropolisHastingsKernel_eq_toKernel`: under the Markov hypotheses, the kernel is
  `Matrix.rowStochastic.toKernel` of the positive part of the matrix.
* `TauCeti.isMarkovKernel_metropolisHastingsKernel`: the kernel is Markov.
* `TauCeti.isReversible_metropolisHastingsKernel`: the kernel is reversible for the weight
  measure.
* `TauCeti.metropolisHastingsKernel_eq_metropolisHastings`: identification with the general
  `ProbabilityTheory.Kernel.metropolisHastings` construction for counting measure and positive
  weights.

The definitions and the matrix computations are adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), files `CKSD/Bayes/Basic.lean` and
`CKSD/Bayes/MonteCarlo/MetropolisHastings.lean`.

## References

* C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer (2004),
  Theorem 7.2.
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

private theorem ofReal_mul_densityMetropolisAcceptance {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (hx : 0 < π x) (hy : 0 ≤ π y) (hxy : 0 ≤ q x y) :
    ENNReal.ofReal (q x y) * densityMetropolisAcceptance
        (fun z ↦ ENNReal.ofReal (π z)) (fun a b ↦ ENNReal.ofReal (q a b)) x y =
      ENNReal.ofReal (q x y * metropolisAcceptance π q x y) := by
  rcases hxy.eq_or_lt with hq0 | hq0
  · simp [← hq0]
  have hden_pos : 0 < π x * q x y := mul_pos hx hq0
  rw [densityMetropolisAcceptance_def, ← ENNReal.ofReal_mul hy,
    ← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_div_of_pos hden_pos, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_min, ← metropolisAcceptance_of_mul_ne_zero hden_pos.ne',
    ← ENNReal.ofReal_mul hxy]

variable [Fintype ι] [DecidableEq ι]

/-- The **Metropolis–Hastings transition matrix**: off the diagonal, `q x y` times the
acceptance; the diagonal also carries the probability `1 - ∑ z, q x z * a x z` of a rejected
proposal. -/
def metropolisHastingsMatrix (π : ι → ℝ) (q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y ↦ q x y * metropolisAcceptance π q x y +
    if x = y then 1 - ∑ z, q x z * metropolisAcceptance π q x z else 0

theorem metropolisHastingsMatrix_apply (π : ι → ℝ) (q : Matrix ι ι ℝ) (x y : ι) :
    metropolisHastingsMatrix π q x y = q x y * metropolisAcceptance π q x y +
      if x = y then 1 - ∑ z, q x z * metropolisAcceptance π q x z else 0 := (rfl)

/-- The diagonal entry of the Metropolis–Hastings matrix: the accepted proposal to stay at `x`
plus the probability of a rejected proposal. -/
theorem metropolisHastingsMatrix_apply_self (π : ι → ℝ) (q : Matrix ι ι ℝ) (x : ι) :
    metropolisHastingsMatrix π q x x = q x x * metropolisAcceptance π q x x +
      (1 - ∑ z, q x z * metropolisAcceptance π q x z) := by
  simp [metropolisHastingsMatrix_apply]

@[simp]
theorem metropolisHastingsMatrix_apply_of_ne (π : ι → ℝ) (q : Matrix ι ι ℝ) {x y : ι}
    (h : x ≠ y) : metropolisHastingsMatrix π q x y = q x y * metropolisAcceptance π q x y := by
  simp [metropolisHastingsMatrix_apply, h]

/-- Every row of the Metropolis–Hastings matrix sums to `1`. -/
@[simp]
theorem sum_metropolisHastingsMatrix (π : ι → ℝ) (q : Matrix ι ι ℝ) (x : ι) :
    ∑ y, metropolisHastingsMatrix π q x y = 1 := by
  simp [metropolisHastingsMatrix_apply, Finset.sum_add_distrib]

/-- For nonnegative weights and a nonnegative proposal with rows summing to at most `1`, the
entries of the Metropolis–Hastings matrix are nonnegative. -/
theorem metropolisHastingsMatrix_nonneg {π : ι → ℝ} {q : Matrix ι ι ℝ} (hπ : 0 ≤ π)
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (x y : ι) :
    0 ≤ metropolisHastingsMatrix π q x y := by
  have hrow : ∑ z, q x z * metropolisAcceptance π q x z ≤ 1 :=
    (Finset.sum_le_sum fun z _ ↦
      mul_le_of_le_one_right (hq x z) (metropolisAcceptance_le_one π q x z)).trans (hq₁ x)
  rw [metropolisHastingsMatrix_apply]
  refine add_nonneg
    (mul_nonneg (hq x y) (metropolisAcceptance_nonneg (hπ x) (hπ y) (hq x y) (hq y x))) ?_
  split_ifs
  exacts [sub_nonneg.mpr hrow, le_rfl]

/-- **Detailed balance** at a pair of states: for nonnegative weights and proposal at `x` and
`y`, `π x P x y = π y P y x`. -/
theorem mul_metropolisHastingsMatrix_comm {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (hx : 0 ≤ π x) (hy : 0 ≤ π y) (hxy : 0 ≤ q x y) (hyx : 0 ≤ q y x) :
    π x * metropolisHastingsMatrix π q x y = π y * metropolisHastingsMatrix π q y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  rw [metropolisHastingsMatrix_apply_of_ne _ _ h, metropolisHastingsMatrix_apply_of_ne _ _ h.symm,
    ← mul_assoc, ← mul_assoc, mul_mul_metropolisAcceptance_eq_min hx hy hxy hyx,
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
    rw [← Real.toNNReal_mul ha.le, metropolisHastingsMatrix_apply_of_ne _ _ hab, ← mul_assoc]
    exact Real.toNNReal_of_nonpos (mul_mul_metropolisAcceptance_nonpos ha.le hb (hq a b) (hq b a))
  rcases lt_or_ge (π y) 0 with hy | hy
  · rw [hneg hxy hy, Real.toNNReal_of_nonpos hy.le, zero_mul]
  rcases lt_or_ge (π x) 0 with hx | hx
  · rw [hneg (Ne.symm hxy) hx, Real.toNNReal_of_nonpos hx.le, zero_mul]
  rw [← Real.toNNReal_mul hx, ← Real.toNNReal_mul hy,
    mul_metropolisHastingsMatrix_comm hx hy (hq x y) (hq y x)]

/-- For nonnegative weights and a nonnegative proposal whose rows sum to at most `1`, the positive
part of the Metropolis–Hastings matrix is row-stochastic. -/
theorem map_toNNReal_metropolisHastingsMatrix_mem_rowStochastic {π : ι → ℝ} {q : Matrix ι ι ℝ}
    (hπ : 0 ≤ π) (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) :
    (metropolisHastingsMatrix π q).map Real.toNNReal ∈ Matrix.rowStochastic ℝ≥0 ι := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun x ↦ NNReal.coe_injective ?_⟩
  simp only [Matrix.map_apply, NNReal.coe_sum, NNReal.coe_one,
    Real.coe_toNNReal _ (metropolisHastingsMatrix_nonneg hπ hq hq₁ x _),
    sum_metropolisHastingsMatrix]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The **Metropolis–Hastings kernel**, with transition matrix `metropolisHastingsMatrix π q`
(negative entries, which do not occur under the hypotheses of
`isMarkovKernel_metropolisHastingsKernel`, are replaced by `0`). -/
def metropolisHastingsKernel (π : ι → ℝ) (q : Matrix ι ι ℝ) : Kernel ι ι :=
  Kernel.ofFunOfCountable fun x ↦
    ∑ y, ENNReal.ofReal (metropolisHastingsMatrix π q x y) • Measure.dirac y

theorem metropolisHastingsKernel_apply (π : ι → ℝ) (q : Matrix ι ι ℝ) (x : ι) :
    metropolisHastingsKernel π q x =
      ∑ y, ENNReal.ofReal (metropolisHastingsMatrix π q x y) • Measure.dirac y := (rfl)

@[simp]
theorem metropolisHastingsKernel_apply_singleton (π : ι → ℝ) (q : Matrix ι ι ℝ) (x y : ι) :
    metropolisHastingsKernel π q x {y} = ENNReal.ofReal (metropolisHastingsMatrix π q x y) := by
  rw [metropolisHastingsKernel_apply, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

/-- The transition matrix of the Metropolis–Hastings kernel is the positive part of the
Metropolis–Hastings matrix. -/
theorem toMatrix_metropolisHastingsKernel_apply (π : ι → ℝ) (q : Matrix ι ι ℝ) (x y : ι) :
    (metropolisHastingsKernel π q).toMatrix x y = (metropolisHastingsMatrix π q x y).toNNReal := by
  rw [Kernel.toMatrix_apply, metropolisHastingsKernel_apply_singleton, ENNReal.toNNReal_ofReal]

instance (π : ι → ℝ) (q : Matrix ι ι ℝ) : IsFiniteKernel (metropolisHastingsKernel π q) := by
  have (x : ι) : IsFiniteMeasure (metropolisHastingsKernel π q x) := by
    have (y : ι) := (Measure.dirac y).smul_finite
      (ENNReal.ofReal_ne_top (r := metropolisHastingsMatrix π q x y))
    rw [metropolisHastingsKernel_apply]
    infer_instance
  exact ⟨⟨∑ x, metropolisHastingsKernel π q x Set.univ,
    ENNReal.sum_lt_top.2 fun _ _ ↦ measure_lt_top _ _,
    fun x ↦ Finset.single_le_sum (f := fun x ↦ metropolisHastingsKernel π q x Set.univ)
      (fun _ _ ↦ bot_le) (Finset.mem_univ x)⟩⟩

/-- Under the Markov hypotheses, the Metropolis–Hastings kernel is the kernel
`Matrix.rowStochastic.toKernel` of the positive part of the Metropolis–Hastings matrix. -/
theorem metropolisHastingsKernel_eq_toKernel {π : ι → ℝ} {q : Matrix ι ι ℝ} (hπ : 0 ≤ π)
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) :
    metropolisHastingsKernel π q = Matrix.rowStochastic.toKernel
      ⟨_, map_toNNReal_metropolisHastingsMatrix_mem_rowStochastic hπ hq hq₁⟩ := by
  rw [← Kernel.toMatrix_inj, Matrix.rowStochastic.toMatrix_toKernel]
  exact Matrix.ext fun x y ↦ toMatrix_metropolisHastingsKernel_apply π q x y

/-- For nonnegative weights and a nonnegative proposal whose rows sum to at most `1`, the
Metropolis–Hastings kernel is Markov. -/
theorem isMarkovKernel_metropolisHastingsKernel {π : ι → ℝ} {q : Matrix ι ι ℝ} (hπ : 0 ≤ π)
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) :
    IsMarkovKernel (metropolisHastingsKernel π q) := by
  rw [metropolisHastingsKernel_eq_toKernel hπ hq hq₁]
  infer_instance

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
  simp only [Matrix.diagonal_mul, toMatrix_metropolisHastingsKernel_apply, hw,
    ENNReal.toNNReal_ofReal]
  exact toNNReal_mul_toNNReal_metropolisHastingsMatrix_comm hq b a

/-- Under positive weights `π` and a nonnegative proposal matrix `q` whose rows sum to at most
`1`, `metropolisHastingsKernel π q` agrees with `ProbabilityTheory.Kernel.metropolisHastings` for
the densities `fun x ↦ ENNReal.ofReal (π x)` and `fun x y ↦ ENNReal.ofReal (q x y)` against
counting measure. -/
theorem metropolisHastingsKernel_eq_metropolisHastings {π : ι → ℝ} {q : Matrix ι ι ℝ}
    {Q : ProbabilityTheory.Kernel ι ι} [ProbabilityTheory.IsSFiniteKernel Q]
    (hπ : ∀ x, 0 < π x) (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1)
    (hQ : ∀ x, Q x = Measure.count.withDensity fun y ↦ ENNReal.ofReal (q x y)) :
    metropolisHastingsKernel π q =
      Q.metropolisHastings
        (densityMetropolisAcceptance
          (fun x ↦ ENNReal.ofReal (π x)) (fun x y ↦ ENNReal.ofReal (q x y))) := by
  let a : ι → ι → ℝ≥0∞ := densityMetropolisAcceptance
    (fun x ↦ ENNReal.ofReal (π x)) (fun x y ↦ ENNReal.ofReal (q x y))
  have ha_meas : Measurable (Function.uncurry a) := measurable_of_countable _
  have hlint_set (x : ι) {s : Set ι} (hs : MeasurableSet s) :
      ∫⁻ y in s, a x y ∂Q x =
        ∫⁻ y in s, ENNReal.ofReal (q x y * metropolisAcceptance π q x y) ∂Measure.count := by
    rw [hQ x, setLIntegral_withDensity_eq_lintegral_mul₀ (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable hs]
    exact setLIntegral_congr_fun hs fun y _ ↦
      ofReal_mul_densityMetropolisAcceptance (hπ x) (hπ y).le (hq x y)
  have hlint_sing (x y : ι) :
      ∫⁻ z in {y}, a x z ∂Q x = ENNReal.ofReal (q x y * metropolisAcceptance π q x y) := by
    simpa [Measure.restrict_singleton] using hlint_set x (measurableSet_singleton y)
  have hlint_univ (x : ι) :
      ∫⁻ y, a x y ∂Q x = ∑ y, ENNReal.ofReal (q x y * metropolisAcceptance π q x y) := by
    simpa [lintegral_count, tsum_fintype] using hlint_set x MeasurableSet.univ
  refine ProbabilityTheory.Kernel.ext fun x ↦ Measure.ext_of_singleton fun y ↦ ?_
  have hterm_nonneg (z : ι) : 0 ≤ q x z * metropolisAcceptance π q x z :=
    mul_nonneg (hq x z) (metropolisAcceptance_nonneg (hπ x).le (hπ z).le (hq x z) (hq z x))
  have hsum_le : ∑ z, q x z * metropolisAcceptance π q x z ≤ 1 :=
    (Finset.sum_le_sum fun z _ ↦
      mul_le_of_le_one_right (hq x z) (metropolisAcceptance_le_one π q x z)).trans (hq₁ x)
  have hsum_nonneg : 0 ≤ ∑ z, q x z * metropolisAcceptance π q x z :=
    Finset.sum_nonneg fun z _ ↦ hterm_nonneg z
  rw [metropolisHastingsKernel_apply_singleton,
    ProbabilityTheory.Kernel.metropolisHastings_apply_of_measurable Q ha_meas x
      (measurableSet_singleton y),
    hlint_sing, hlint_univ, metropolisHastingsMatrix_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [ENNReal.ofReal_add (hterm_nonneg x) (sub_nonneg.mpr hsum_le),
      ENNReal.ofReal_sub _ hsum_nonneg, ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hterm_nonneg z]
  · simp [hxy]

end TauCeti
