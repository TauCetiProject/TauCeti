/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Order.Filter.AtTopBot.SumRange

/-!
# Recursions `b k = f k + X ^ d k * b (k + 1)` of power series

Let `f : ℕ → R⟦X⟧` be a sequence of power series and `d : ℕ → ℕ` a sequence of exponents,
infinitely many of which are nonzero. The recursion

`b k = f k + X ^ d k * b (k + 1)`

runs forward in `k`, so it cannot be solved by induction. It nevertheless has exactly one
solution (`PowerSeries.existsUnique_forall_eq_add_X_pow_mul`), the `X`-adically convergent series

`b k = ∑ j, X ^ (d k + ⋯ + d (k + j - 1)) * f (k + j)`.

Uniqueness is the vanishing of the solutions of the homogeneous recursion
`b k = X ^ d k * b (k + 1)` (`PowerSeries.eq_zero_of_forall_eq_X_pow_mul`): each `b k` is divisible
by every power of `X`. If only finitely many exponents were nonzero, the homogeneous recursion would
have nonzero solutions, constant for large `k`.

Such recursions arise in chain complexes over `𝔽[[U]]` whose differential relates neighbouring
generators by powers of `U` that grow along the chain, as in the completed lattice complexes of
plumbings: solving them is the step that has no polynomial counterpart.

## Main results

* `PowerSeries.eq_zero_of_forall_eq_X_pow_mul`: the homogeneous recursion has only the zero
  solution.
* `PowerSeries.existsUnique_forall_eq_add_X_pow_mul`: the recursion has a unique solution.
* `PowerSeries.existsUnique_forall_add_X_pow_mul_eq`: so has the recursion
  `b k + X ^ d k * b (k + 1) = f k`, with the opposite sign.
-/

public section

open Filter Finset
open scoped PowerSeries.WithPiTopology

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- **The homogeneous recursion has only the zero solution.** If `b k = X ^ d k * b (k + 1)` and
infinitely many `d k` are nonzero, then every `b k` is divisible by every power of `X`, so it
vanishes. -/
theorem eq_zero_of_forall_eq_X_pow_mul {b : ℕ → R⟦X⟧} {d : ℕ → ℕ} (hd : ∃ᶠ k in atTop, d k ≠ 0)
    (hb : ∀ k, b k = X ^ d k * b (k + 1)) (k : ℕ) : b k = 0 := by
  have hiter : ∀ j, b k = X ^ (∑ i ∈ range j, d (k + i)) * b (k + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [ih, hb (k + j), sum_range_succ, pow_add, mul_assoc, add_assoc]
  ext n
  obtain ⟨j, hj⟩ :=
    ((TauCeti.tendsto_sum_range_add_atTop_of_frequently_ne_zero hd k).eventually_ge_atTop
      (n + 1)).exists
  have hdvd : (X : R⟦X⟧) ^ (n + 1) ∣ b k := by
    rw [hiter j]
    exact (pow_dvd_pow X hj).mul_right _
  simpa using X_pow_dvd_iff.1 hdvd n n.lt_succ_self

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- **The recursion `b k = f k + X ^ d k * b (k + 1)` has a unique solution** when infinitely
many exponents `d k` are nonzero. The solution is the `X`-adically convergent series
`b k = ∑ j, X ^ (d k + ⋯ + d (k + j - 1)) * f (k + j)`. -/
theorem existsUnique_forall_eq_add_X_pow_mul (f : ℕ → R⟦X⟧) {d : ℕ → ℕ}
    (hd : ∃ᶠ k in atTop, d k ≠ 0) :
    ∃! b : ℕ → R⟦X⟧, ∀ k, b k = f k + X ^ d k * b (k + 1) := by
  -- Sum the series in the topology of coefficientwise convergence, for the discrete topology
  -- on `R`.
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  -- The exponent of the `j`-th term of the solution at `k`.
  set e : ℕ → ℕ → ℕ := fun k j => ∑ i ∈ range j, d (k + i) with he
  have he_succ : ∀ k j, e k (j + 1) = d k + e (k + 1) j := fun k j => by
    simp only [he, sum_range_succ', add_zero]
    rw [add_comm]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [add_assoc, add_comm i 1])
  -- Only the terms with `e k j ≤ n`, finitely many, contribute to the coefficient of `X ^ n`.
  have hsum : ∀ k, Summable fun j => (X : R⟦X⟧) ^ e k j * f (k + j) := fun k => by
    rw [WithPiTopology.summable_iff_summable_coeff]
    intro n
    obtain ⟨j₀, hj₀⟩ :=
      ((TauCeti.tendsto_sum_range_add_atTop_of_frequently_ne_zero hd k).eventually_ge_atTop
        (n + 1)).exists
    refine summable_of_hasFiniteSupport <| (Set.finite_Iio j₀).subset fun j hj => ?_
    rw [Function.mem_support, coeff_X_pow_mul'] at hj
    split_ifs at hj with h
    · refine Set.mem_Iio.2 (lt_of_not_ge fun hjj => ?_)
      have : e k j₀ ≤ e k j := sum_le_sum_of_subset (range_subset_range.2 hjj)
      simp only [he] at this h
      omega
    · exact absurd rfl hj
  obtain ⟨b₀, hb₀⟩ : ∃ b : ℕ → R⟦X⟧, ∀ k, b k = f k + X ^ d k * b (k + 1) := by
    refine ⟨fun k => ∑' j, X ^ e k j * f (k + j), fun k => ?_⟩
    dsimp only
    rw [(hsum k).tsum_eq_zero_add, ← (hsum (k + 1)).tsum_mul_left]
    congr 1
    · simp [he]
    · refine tsum_congr fun j => ?_
      rw [he_succ, pow_add, mul_assoc, show k + (j + 1) = k + 1 + j by omega]
  -- The difference of two solutions solves the homogeneous recursion.
  refine ⟨b₀, hb₀, fun b hb => funext fun k => sub_eq_zero.1 <|
    eq_zero_of_forall_eq_X_pow_mul (b := fun k => b k - b₀ k) hd (fun k => ?_) k⟩
  rw [hb k, hb₀ k, mul_sub]
  abel

/-- **The recursion `b k + X ^ d k * b (k + 1) = f k` has a unique solution** when infinitely
many exponents `d k` are nonzero: up to the signs `(-1) ^ k` it is the recursion of
`PowerSeries.existsUnique_forall_eq_add_X_pow_mul`. -/
theorem existsUnique_forall_add_X_pow_mul_eq (f : ℕ → R⟦X⟧) {d : ℕ → ℕ}
    (hd : ∃ᶠ k in atTop, d k ≠ 0) :
    ∃! b : ℕ → R⟦X⟧, ∀ k, b k + X ^ d k * b (k + 1) = f k := by
  have hsq (k : ℕ) : ((-1 : R⟦X⟧) ^ k) * (-1) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  -- The signs commute with everything, and the sign at `k + 1` is minus the sign at `k`.
  have hsign (k : ℕ) (y : R⟦X⟧) : X ^ d k * ((-1) ^ (k + 1) * y) = -((-1) ^ k * (X ^ d k * y)) := by
    rw [pow_succ, mul_neg_one, neg_mul, mul_neg, ((Commute.neg_one_right _).pow_right k).left_comm]
  obtain ⟨b, hb, huniq⟩ := existsUnique_forall_eq_add_X_pow_mul (fun k => (-1) ^ k * f k) hd
  refine ⟨fun k => (-1) ^ k * b k, fun k => ?_, fun c hc => funext fun k => ?_⟩
  · dsimp only
    rw [hsign, hb k, mul_add, ← mul_assoc, hsq, one_mul, add_neg_cancel_right]
  · have := congrFun (huniq (fun k => (-1) ^ k * c k) fun k => by
      rw [hsign, ← hc k, mul_add, add_neg_cancel_right]) k
    rw [← this, ← mul_assoc, hsq, one_mul]

end Ring

end PowerSeries
