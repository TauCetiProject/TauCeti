/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Word.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Leading terms of polynomial words

For paths equal to one up to order `j - 1`, multiplication adds the
coefficients of order `j`. A change of time multiplies the coefficient
by a `j`-th power. Using the inverse path for a negative scalar gives a
real vector space of possible coefficients.
-/

public section

open Polynomial

open Subgroup IsNilpotent TauCeti

namespace TauCeti.ExpWord

variable {R : Type*} [Ring R] {j : ℕ}

/-- All coefficients of positive order less than `j` are zero. -/
@[expose] def VanishesBelow (j : ℕ) (p : R[X]) : Prop :=
  ∀ i : ℕ, 0 < i → i < j → p.coeff i = 0

theorem VanishesBelow.mono {p : R[X]} (h : VanishesBelow j p) {i : ℕ} (hi : i ≤ j) :
    VanishesBelow i p := fun k hk hki ↦ h k hk (hki.trans_le hi)

theorem VanishesBelow.mul {p q : R[X]} (hp : VanishesBelow j p) (hq : VanishesBelow j q) :
    VanishesBelow j (p * q) := by
  intro i hi hij
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  have he : a + b = i := Finset.mem_antidiagonal.mp hab
  by_cases ha : 0 < a
  · rw [hp a ha (by omega), zero_mul]
  · rw [hq b (by omega) (by omega), mul_zero]

theorem coeff_mul_of_vanishesBelow {p q : R[X]} (hj : 0 < j)
    (hp₀ : p.coeff 0 = 1) (hq₀ : q.coeff 0 = 1)
    (hp : VanishesBelow j p) :
    (p * q).coeff j = p.coeff j + q.coeff j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, hq₀, mul_one, add_comm]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hj), Nat.sub_zero, hp₀, one_mul]
  intro i hi hne
  rw [hp i (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hi), zero_mul]

variable [Algebra ℝ R] [Algebra ℚ R] {A : Submodule ℝ R}

omit [Algebra ℚ R] in
theorem VanishesBelow.rescale {p : R[X]} (hp : VanishesBelow j p) (t : ℝ) :
    VanishesBelow j (Polynomial.rescale t p) := by
  intro i hi hij
  rw [coeff_rescale, hp i hi hij, smul_zero]

variable (hn : ∀ x ∈ A, IsNilpotent x)
include hn

theorem VanishesBelow.reverseNeg {l : List A} (hl : VanishesBelow j (word l)) :
    VanishesBelow j (word (TauCeti.ExpWord.reverseNeg l)) := by
  intro i hi hij
  have he := coeff_mul_of_vanishesBelow (q := word (TauCeti.ExpWord.reverseNeg l)) hi
    (coeff_zero_word hn _) (coeff_zero_word hn _) (hl.mono hij.le)
  rw [word_mul_reverseNeg hn, hl i hi hij, zero_add] at he
  simpa [coeff_one, hi.ne'] using he.symm

theorem coeff_reverseNeg {l : List A} (hj : 0 < j) (hl : VanishesBelow j (word l)) :
    (word (reverseNeg l)).coeff j = -(word l).coeff j := by
  have he := coeff_mul_of_vanishesBelow (q := word (reverseNeg l)) hj
    (coeff_zero_word hn _) (coeff_zero_word hn _) hl
  rw [word_mul_reverseNeg hn, show (1 : R[X]).coeff j = 0 by simp [coeff_one, hj.ne']] at he
  exact eq_neg_of_add_eq_zero_right he.symm

omit hn [Algebra ℚ R] in
/-- A scalar multiple of an order-`j` term uses both the word and its
inverse, each with a nonnegative change of time. -/
noncomputable def rescaleLeading (j : ℕ) (c : ℝ) (l : List A) : List A :=
  l.map (fun x ↦ (max c 0) ^ (j : ℝ)⁻¹ • x) ++
    (reverseNeg l).map (fun x ↦ (max (-c) 0) ^ (j : ℝ)⁻¹ • x)

omit hn [Algebra ℚ R] in
theorem rescaleLeading_def (j : ℕ) (c : ℝ) (l : List A) :
    rescaleLeading j c l = l.map (fun x ↦ (max c 0) ^ (j : ℝ)⁻¹ • x) ++
      (reverseNeg l).map (fun x ↦ (max (-c) 0) ^ (j : ℝ)⁻¹ • x) := (rfl)

omit hn [Algebra ℚ R] in
@[simp] theorem rescaleLeading_length (j : ℕ) (c : ℝ) (l : List A) :
    (rescaleLeading j c l).length = l.length + l.length := by
  simp [rescaleLeading_def]

theorem VanishesBelow.rescaleLeading {l : List A} (hl : VanishesBelow j (word l)) (c : ℝ) :
    VanishesBelow j (word (TauCeti.ExpWord.rescaleLeading j c l)) := by
  rw [rescaleLeading_def, word_append, ← rescale_word hn, ← rescale_word hn]
  exact (hl.rescale _).mul ((hl.reverseNeg hn).rescale _)

theorem coeff_rescaleLeading {l : List A} (hj : 0 < j)
    (hl : VanishesBelow j (word l)) (c : ℝ) :
    (word (rescaleLeading j c l)).coeff j = c • (word l).coeff j := by
  rw [rescaleLeading_def, word_append]
  have h : VanishesBelow j (word (l.map (fun x ↦ (max c 0) ^ (j : ℝ)⁻¹ • x))) := by
    rw [← rescale_word hn]
    exact hl.rescale _
  rw [coeff_mul_of_vanishesBelow hj (coeff_zero_word hn _) (coeff_zero_word hn _) h,
    ← rescale_word hn, ← rescale_word hn]
  have hpow (a : ℝ) : ((max a 0) ^ (j : ℝ)⁻¹) ^ j = max a 0 :=
    Real.rpow_inv_natCast_pow (le_max_right _ _) hj.ne'
  simp only [coeff_rescale, coeff_reverseNeg hn hj hl, hpow, smul_neg, ← sub_eq_add_neg, ← sub_smul,
    max_zero_sub_max_neg_zero_eq_self]

/-- All possible leading coefficients of order `j`. -/
def leadingSpace (hn : ∀ x ∈ A, IsNilpotent x) (hj : 0 < j) :
    Submodule ℝ R where
  carrier := {x | ∃ l : List A, VanishesBelow j (word l) ∧ (word l).coeff j = x}
  zero_mem' := ⟨[], fun _ hi _ ↦ by simp [coeff_one, hi.ne'], by simp [coeff_one, hj.ne']⟩
  add_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨m, hm, rfl⟩
    refine ⟨l ++ m, ?_, ?_⟩
    · rw [word_append]
      exact hl.mul hm
    · rw [word_append, coeff_mul_of_vanishesBelow hj
        (coeff_zero_word hn _) (coeff_zero_word hn _) hl]
  smul_mem' := by
    rintro c _ ⟨l, hl, rfl⟩
    exact ⟨rescaleLeading j c l, hl.rescaleLeading hn c, coeff_rescaleLeading hn hj hl c⟩

@[simp] theorem mem_leadingSpace {x : R} {hj : 0 < j} :
    x ∈ leadingSpace hn hj ↔ ∃ l : List A, VanishesBelow j (word l) ∧ (word l).coeff j = x :=
  Iff.rfl

end TauCeti.ExpWord
