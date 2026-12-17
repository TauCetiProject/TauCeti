/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Pascal sums for generalized binomial coefficients

Weight a sequence `u : ℕ → M` by `Ring.choose m i`. Increasing `m` by one adds the weighted
sum of the shift `i ↦ u (i + 1)`. With alternating weights `(-1 : R) ^ i * Ring.choose m i`,
the shifted sum instead appears on the other side of the identity.

* `Nat.sum_range_ringChoose_add_one_smul` and `Nat.sum_range_neg_one_pow_mul_ringChoose_smul`
  sum through index `N`, so the shifted sum has only `N` terms.
* `Function.HasFiniteSupport.finsum_ringChoose_add_one_smul` and
  `Function.HasFiniteSupport.finsum_neg_one_pow_mul_ringChoose_smul` sum over all of `ℕ`.
-/

public section

open Finset

variable {R M : Type*} [AddCommMonoid M]

namespace Nat

variable [Ring R] [BinomialRing R] [Module R M]

/-- Pascal's identity for a weighted sum through index `N`. -/
theorem sum_range_ringChoose_add_one_smul (N : ℕ) (m : R) (u : ℕ → M) :
    (∑ i ∈ range (N + 1), Ring.choose (m + 1) i • u i) =
      (∑ i ∈ range (N + 1), Ring.choose m i • u i) +
        ∑ i ∈ range N, Ring.choose m i • u (i + 1) := by
  rw [sum_range_succ' _ N, sum_range_succ' _ N]
  simp only [Ring.choose_zero_right, Ring.choose_succ_succ, add_smul, sum_add_distrib]
  ac_rfl

/-- The alternating Pascal identity for a weighted sum through index `N`. -/
theorem sum_range_neg_one_pow_mul_ringChoose_smul (N : ℕ) (m : R) (u : ℕ → M) :
    (∑ i ∈ range (N + 1), ((-1 : R) ^ i * Ring.choose m i) • u i) =
      (∑ i ∈ range N, ((-1 : R) ^ i * Ring.choose m i) • u (i + 1)) +
        ∑ i ∈ range (N + 1), ((-1 : R) ^ i * Ring.choose (m + 1) i) • u i := by
  rw [sum_range_succ' _ N, sum_range_succ' _ N, Ring.choose_zero_right, Ring.choose_zero_right,
    ← add_assoc, ← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun i _ ↦ ?_)
  rw [← add_smul, Ring.choose_succ_succ, pow_succ, mul_neg_one, mul_add,
    neg_mul _ (Ring.choose m i), add_neg_cancel_left]

end Nat

namespace Function.HasFiniteSupport

variable {u : ℕ → M}

-- Use the same last index for the original and shifted sequences in the two Pascal sums.
private theorem exists_finsum_smul_eq_sum_range [SMulZeroClass R M] (hu : HasFiniteSupport u) :
    ∃ N : ℕ,
      (∀ c : ℕ → R, (∑ᶠ i : ℕ, c i • u i) = ∑ i ∈ range (N + 1), c i • u i) ∧
      (∀ c : ℕ → R, (∑ᶠ i : ℕ, c i • u (i + 1)) = ∑ i ∈ range N, c i • u (i + 1)) := by
  obtain ⟨N, hN⟩ := hu.bddAbove
  have hzero (i : ℕ) (hi : N < i) : u i = 0 :=
    notMem_support.1 fun h ↦ (hN h).not_gt hi
  exact ⟨N,
    fun c ↦ TauCeti.finsum_eq_sum_range_of_forall_eq_zero fun i hi ↦ by rw [hzero i hi, smul_zero],
    fun c ↦ TauCeti.finsum_eq_sum_range_of_forall_eq_zero fun i hi ↦ by
      rw [hzero (i + 1) (Nat.lt_succ_of_le hi), smul_zero]⟩

variable [Ring R] [BinomialRing R] [Module R M]

/-- Pascal's identity for a finitely supported sequence. -/
theorem finsum_ringChoose_add_one_smul (hu : HasFiniteSupport u) (m : R) :
    (∑ᶠ i : ℕ, Ring.choose (m + 1) i • u i) =
      (∑ᶠ i : ℕ, Ring.choose m i • u i) +
        ∑ᶠ i : ℕ, Ring.choose m i • u (i + 1) := by
  obtain ⟨N, h₁, h₂⟩ := hu.exists_finsum_smul_eq_sum_range (R := R)
  rw [h₁ (Ring.choose (m + 1)), h₁ (Ring.choose m), h₂ (Ring.choose m),
    N.sum_range_ringChoose_add_one_smul]

/-- The alternating Pascal identity for a finitely supported sequence. -/
theorem finsum_neg_one_pow_mul_ringChoose_smul (hu : HasFiniteSupport u) (m : R) :
    (∑ᶠ i : ℕ, ((-1 : R) ^ i * Ring.choose m i) • u i) =
      (∑ᶠ i : ℕ, ((-1 : R) ^ i * Ring.choose m i) • u (i + 1)) +
        ∑ᶠ i : ℕ, ((-1 : R) ^ i * Ring.choose (m + 1) i) • u i := by
  obtain ⟨N, h₁, h₂⟩ := hu.exists_finsum_smul_eq_sum_range (R := R)
  rw [h₁ (fun i ↦ (-1 : R) ^ i * Ring.choose m i),
    h₂ (fun i ↦ (-1 : R) ^ i * Ring.choose m i),
    h₁ (fun i ↦ (-1 : R) ^ i * Ring.choose (m + 1) i),
    N.sum_range_neg_one_pow_mul_ringChoose_smul]

end Function.HasFiniteSupport
