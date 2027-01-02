/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Iwasawa.GrowthFormula

/-!
# Norm operators between layers of a procyclic tower

The geometric sum for the transition from level `m` to level `n` starts with the factor
of conductor `p^(m+1)`. Thus the transition is `growthTransition p R (m+1) n`, whereas
`growthTransition p R 0 n` is the relation cutting out level `n`. We compute both in
characteristic `p` and evaluate the norm operator on a module via the image of the generator.

See R. Sharifi, *Iwasawa Theory*, §3.2, and Jz Pan's lean-iwasawa
(<https://github.com/acmepjz/lean-iwasawa>, commit `07c82683ec20b663a8dfabe59a0c64450c289a32`,
Apache 2.0), specifically `coe_oneAddXPowSubOne_mul_coe_nu` in
`Iwasawalib/RingTheory/IwasawaAlgebra/NuSubmodule.lean`.
-/

public section

open Polynomial

namespace TauCeti.Iwasawa

variable {p : ℕ} {R : Type*} [CommRing R] {m n k : ℕ}

/-- Composition of the two transitions through the intermediate layer `n`.
The index `a` can also be zero, giving the factorization of the layer relation `ωₖ`. -/
theorem growthTransition_mul_growthTransition {a : ℕ} (ha : a ≤ n + 1) (hnk : n ≤ k) :
    growthTransition p R (n + 1) k * growthTransition p R a n = growthTransition p R a k := by
  rw [mul_comm, growthTransition_def p R (n + 1), ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.prod_Ico_add' (fun j ↦ (cyclotomic (p ^ j) R).comp (X + 1)) n k 1,
    growthTransition_mul_prod_Ico ha hnk]

variable [Fact p.Prime]

/-- The arithmetic norm polynomial as a geometric sum in `1 + X`. This formula
remains valid after specialization even when the lower layer relation vanishes. -/
theorem growthTransition_eq_sum (m n : ℕ) :
    growthTransition p R (m + 1) n =
      ∑ i ∈ Finset.range (p ^ (n - m)), (1 + X) ^ (i * p ^ m) := by
  rcases le_or_gt m n with h | h
  · apply (monic_growthTransition (p := p) (O := R) 0 m).isRegular.right
    dsimp only
    rw [growthTransition_mul_growthTransition (Nat.zero_le _) h,
      growthTransition_zero_left, growthTransition_zero_left]
    simp_rw [Nat.mul_comm _ (p ^ m), pow_mul]
    rw [geom_sum_mul, ← pow_mul, ← pow_add, Nat.add_sub_of_le h]
  · simp [growthTransition_of_lt (Nat.lt_succ_of_lt h), Nat.sub_eq_zero_of_le h.le]

/-- Evaluation at the generator minus one gives the sum of the powers representing the
relative Galois group, also for an endomorphism algebra. -/
theorem aeval_growthTransition_sub_one {A : Type*} [Ring A] [Algebra R A] (m n : ℕ) (γ : A) :
    aeval (γ - 1) (growthTransition p R (m + 1) n) =
      ∑ i ∈ Finset.range (p ^ (n - m)), γ ^ (i * p ^ m) := by
  simp [growthTransition_eq_sum, map_sum]

/-- On the lower layer the norm operator acts by the relative degree. Taking `γ = 1`
gives the augmentation formula. -/
theorem aeval_growthTransition_sub_one_of_pow_eq_one {A : Type*} [Ring A] [Algebra R A]
    (n : ℕ) {γ : A} (hγ : γ ^ p ^ m = 1) :
    aeval (γ - 1) (growthTransition p R (m + 1) n) = (p : A) ^ (n - m) := by
  rw [aeval_growthTransition_sub_one]
  simp [Nat.mul_comm _ (p ^ m), pow_mul, hγ]

/-- The first dyadic norm has augmentation two and linear coefficient one. -/
theorem growthTransition_two_one_one :
    growthTransition 2 R 1 1 = 2 + X := by
  rw [growthTransition_self, pow_one, cyclotomic_two]
  rw [add_comp, X_comp, one_comp]
  ring

/-- The first dyadic layer relation retains the linear term over an arbitrary commutative ring. -/
theorem growthTransition_two_zero_one :
    growthTransition 2 R 0 1 = 2 * X + X ^ 2 := by
  rw [← growthTransition_mul_growthTransition (show 0 ≤ 0 + 1 by decide) (Nat.zero_le 1),
    growthTransition_two_one_one, growthTransition_zero_left, pow_zero, pow_one,
    add_sub_cancel_left, add_mul, sq]

variable [CharP R p]

/-- In characteristic `p` the layer relation becomes the pure power `X^(p^n)`. -/
theorem growthTransition_zero_left_of_charP (n : ℕ) :
    growthTransition p R 0 n = X ^ p ^ n := by
  rw [growthTransition_zero_left, add_pow_char_pow, one_pow, add_comm, add_sub_cancel_right]

/-- Modulo `p` the transition from `m` to `n` shifts degree by `p^n - p^m`. -/
theorem growthTransition_of_charP (m n : ℕ) :
    growthTransition p R (m + 1) n = X ^ (p ^ n - p ^ m) := by
  by_cases h : m ≤ n
  · apply (monic_growthTransition (p := p) (O := R) 0 m).isRegular.right
    dsimp only
    rw [growthTransition_mul_growthTransition (Nat.zero_le _) h,
      growthTransition_zero_left_of_charP, growthTransition_zero_left_of_charP,
      ← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)]
  · have hnm := Nat.le_of_not_ge h
    rw [growthTransition_of_lt (Nat.lt_succ_of_le hnm),
      Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hnm), pow_zero]

end TauCeti.Iwasawa
