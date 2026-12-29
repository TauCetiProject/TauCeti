/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Word.Basic
public import TauCeti.Algebra.Polynomial.Coeff.PosCoeffVanishesBelow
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

section Coefficients

variable {K : Type*} [CommRing K] [Algebra K R] [Algebra ℚ R]
  {A : Submodule K R} (hn : ∀ x ∈ A, IsNilpotent x)
include hn

/-- Multiplication adds the coefficients at the first possible positive order
of the left word. -/
theorem coeff_word_mul_of_posCoeffVanishesBelow {l m : List A} (hj : 0 < j)
    (hl : PosCoeffVanishesBelow j (word l)) :
    (word l * word m).coeff j = (word l).coeff j + (word m).coeff j :=
  coeff_mul_of_posCoeffVanishesBelow hj (coeff_zero_word hn _) (coeff_zero_word hn _) hl

theorem coeff_word_reverseNeg {l : List A} (hj : 0 < j) (hl : PosCoeffVanishesBelow j (word l)) :
    (word (reverseNeg l)).coeff j = -(word l).coeff j := by
  have he := coeff_word_mul_of_posCoeffVanishesBelow hn (m := reverseNeg l) hj hl
  simp only [word_mul_reverseNeg hn, coeff_one, hj.ne', ite_false] at he
  exact eq_neg_of_add_eq_zero_right he.symm

theorem _root_.Polynomial.PosCoeffVanishesBelow.word_reverseNeg {l : List A}
    (hl : PosCoeffVanishesBelow j (word l)) :
    PosCoeffVanishesBelow j (word (TauCeti.ExpWord.reverseNeg l)) := by
  apply posCoeffVanishesBelow_iff.mpr
  intro i hi hij
  rw [coeff_word_reverseNeg hn hi (hl.mono hij.le),
    posCoeffVanishesBelow_iff.mp hl i hi hij, neg_zero]

end Coefficients

variable [Algebra ℝ R] [Algebra ℚ R] {A : Submodule ℝ R} (hn : ∀ x ∈ A, IsNilpotent x)
include hn

omit hn [Algebra ℚ R] in
/-- Scale `l` by `(max c 0) ^ (1 / j)`, then append `reverseNeg l` scaled by
`(max (-c) 0) ^ (1 / j)`. For nilpotent generators and `j > 0`, if the positive
coefficients of `word l` below order `j` vanish, the new word has coefficient
`c • (word l).coeff j` at order `j`. -/
noncomputable def rescaleLeading (j : ℕ) (c : ℝ) (l : List A) : List A :=
  l.map (fun x ↦ (max c 0) ^ (j : ℝ)⁻¹ • x) ++
    (reverseNeg l).map (fun x ↦ (max (-c) 0) ^ (j : ℝ)⁻¹ • x)

omit hn [Algebra ℚ R] in
theorem rescaleLeading_def (j : ℕ) (c : ℝ) (l : List A) :
    rescaleLeading j c l = l.map (fun x ↦ (max c 0) ^ (j : ℝ)⁻¹ • x) ++
      (reverseNeg l).map (fun x ↦ (max (-c) 0) ^ (j : ℝ)⁻¹ • x) := (rfl)

omit hn [Algebra ℚ R] in
@[simp] theorem length_rescaleLeading (j : ℕ) (c : ℝ) (l : List A) :
    (rescaleLeading j c l).length = l.length + l.length := by
  simp [rescaleLeading_def]

theorem _root_.Polynomial.PosCoeffVanishesBelow.word_rescaleLeading {l : List A}
    (hl : PosCoeffVanishesBelow j (word l)) (c : ℝ) :
    PosCoeffVanishesBelow j (word (TauCeti.ExpWord.rescaleLeading j c l)) := by
  rw [rescaleLeading_def, word_append, ← rescale_word hn, ← rescale_word hn]
  exact (hl.rescale _).mul ((hl.word_reverseNeg hn).rescale _)

theorem coeff_word_rescaleLeading {l : List A} (hj : 0 < j)
    (hl : PosCoeffVanishesBelow j (word l)) (c : ℝ) :
    (word (rescaleLeading j c l)).coeff j = c • (word l).coeff j := by
  rw [rescaleLeading_def, word_append]
  have h : PosCoeffVanishesBelow j (word (l.map (fun x ↦ (max c 0) ^ (j : ℝ)⁻¹ • x))) := by
    rw [← rescale_word hn]
    exact hl.rescale _
  rw [coeff_word_mul_of_posCoeffVanishesBelow hn hj h, ← rescale_word hn, ← rescale_word hn]
  have hpow (a : ℝ) : ((max a 0) ^ (j : ℝ)⁻¹) ^ j = max a 0 :=
    Real.rpow_inv_natCast_pow (le_max_right _ _) hj.ne'
  simp only [coeff_rescale, coeff_word_reverseNeg hn hj hl, hpow, smul_neg, ← sub_eq_add_neg,
    ← sub_smul, max_zero_sub_max_neg_zero_eq_self]

/-- All possible leading coefficients of order `j`. -/
def leadingSpace (hn : ∀ x ∈ A, IsNilpotent x) (hj : 0 < j) :
    Submodule ℝ R where
  carrier := {x | ∃ l : List A, PosCoeffVanishesBelow j (word l) ∧ (word l).coeff j = x}
  zero_mem' := ⟨[], by simp, by simp [coeff_one, hj.ne']⟩
  add_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨m, hm, rfl⟩
    refine ⟨l ++ m, ?_, ?_⟩
    · rw [word_append]
      exact hl.mul hm
    · rw [word_append, coeff_word_mul_of_posCoeffVanishesBelow hn hj hl]
  smul_mem' := by
    rintro c _ ⟨l, hl, rfl⟩
    exact ⟨rescaleLeading j c l, hl.word_rescaleLeading hn c, coeff_word_rescaleLeading hn hj hl c⟩

@[simp] theorem mem_leadingSpace {x : R} {hj : 0 < j} :
    x ∈ leadingSpace hn hj ↔
      ∃ l : List A, PosCoeffVanishesBelow j (word l) ∧ (word l).coeff j = x :=
  Iff.rfl

end TauCeti.ExpWord
