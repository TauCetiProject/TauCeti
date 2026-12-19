/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Path
public import TauCeti.Algebra.Lie.LoweringFiltration
public import Mathlib.Basic.Real.Basic

/-!
# Products of exponential paths

Use a list of generators to specify the order of multiplication. A finite
filtration that decreases under each generator gives a uniform degree
bound for the products, independent of the number of generators.
-/

public section

open Polynomial

open IsNilpotent

section

variable {S M : Type*} [Semiring S] [Semiring M] [Module S M]

/-- Powers of an operator that decreases a filtration decrease it by
the corresponding number of steps. -/
theorem TauCeti.pow_mul_mem_filtration {F : ℕ → Submodule S M} {x : M}
    (hx : ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1)) (i : ℕ) {k : ℕ} {y : M} (hy : y ∈ F k) :
    x ^ i * y ∈ F (k + i) := by
  induction i with
  | zero => simpa only [pow_zero, one_mul, add_zero]
  | succ i hi =>
    rw [pow_succ', mul_assoc]
    exact hx _ _ hi

end

namespace TauCeti.ExpWord

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℚ R]
  {A : Submodule ℝ R}

/-- The ordered product of the exponential paths of a list of generators. -/
@[expose] noncomputable def word (l : List A) : R[X] := (l.map fun x ↦ expPath x.val).prod

/-- Reverse the order of a list and negate every generator. -/
@[expose] def reverseNeg (l : List A) : List A := l.reverse.map Neg.neg

@[simp] theorem word_nil : word (A := A) [] = 1 := rfl

@[simp] theorem word_cons (x : A) (l : List A) :
    word (x :: l) = expPath x.val * word l := rfl

@[simp] theorem word_append (l m : List A) : word (l ++ m) = word l * word m := by
  simp [word]

omit [Algebra ℚ R] in
@[simp] theorem reverseNeg_length (l : List A) : (reverseNeg l).length = l.length := by
  simp [reverseNeg]

omit [Algebra ℚ R] in
@[simp] theorem reverseNeg_reverseNeg (l : List A) : reverseNeg (reverseNeg l) = l := by
  simp [reverseNeg, List.map_reverse]

variable (hn : ∀ x ∈ A, IsNilpotent x)
include hn

theorem word_mul_reverseNeg (l : List A) : word l * word (reverseNeg l) = 1 := by
  induction l with
  | nil => simp [reverseNeg]
  | cons x l ih =>
    rw [show reverseNeg (x :: l) = reverseNeg l ++ [-x] by simp [reverseNeg],
      word_append, word_cons, word_cons, word_nil, mul_one, ← mul_assoc, mul_assoc _ (word l),
      ih, mul_one]
    exact expPath_mul_expPath_neg_self (hn _ x.property)

theorem word_reverseNeg_mul (l : List A) : word (reverseNeg l) * word l = 1 := by
  simpa only [reverseNeg_reverseNeg] using word_mul_reverseNeg hn (reverseNeg l)

theorem rescale_word (t : ℝ) (l : List A) :
    rescale t (word l) = word (l.map (fun x ↦ t • x)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [word_cons, map_mul, rescale_apply, (hn x.val x.property).expPath_comp_smul_X,
      ih, List.map_cons, word_cons, Submodule.coe_smul]

theorem coeff_zero_word (l : List A) : (word l).coeff 0 = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp [coeff_mul, coeff_expPath (hn x.val x.property), TauCeti.Associative.dividedPower_def, ih]

/-- If every generator decreases a filtration, the coefficient of order
`i` of the product lies in the corresponding subspace. -/
theorem coeff_word_mem_filtration {F : ℕ → Submodule ℝ R} (h0 : F 0 = ⊤)
    (hm : ∀ x ∈ A, ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1)) (l : List A) (i : ℕ) :
    (word l).coeff i ∈ F i := by
  induction l generalizing i with
  | nil =>
    by_cases hi : i = 0
    · rw [hi, h0]; exact Submodule.mem_top
    · simp [coeff_one, hi]
  | cons x l ih =>
    rw [word_cons, coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨j, k⟩ hjk
    have he : j + k = i := Finset.mem_antidiagonal.mp hjk
    rw [coeff_expPath (hn x.val x.property), TauCeti.Associative.dividedPower_def,
      smul_mul_assoc, ← he, add_comm j k]
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact Submodule.smul_mem _ _ (TauCeti.pow_mul_mem_filtration (hm _ x.property) j (ih k))

/-- A finite filtration gives a uniform degree bound on all words. -/
theorem coeff_word_eq_zero {F : ℕ → Submodule ℝ R} {d : ℕ}
    (h0 : F 0 = ⊤) (hd : F d = ⊥) (hf : Antitone F)
    (hm : ∀ x ∈ A, ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1))
    (l : List A) (i : ℕ) (hi : d ≤ i) : (word l).coeff i = 0 := by
  have h := hf hi (coeff_word_mem_filtration hn h0 hm l i)
  rwa [hd, Submodule.mem_bot] at h

attribute [local instance 100] LieRing.ofAssociativeRing

omit hn in
/-- One degree bound works for all products of exponential paths from a
Lie subalgebra of nilpotent elements, regardless of the list length. -/
theorem exists_degree_bound [IsNoetherian ℝ R] (L : LieSubalgebra ℝ R)
    (hL : ∀ x ∈ L, IsNilpotent x) :
    ∃ d : ℕ, ∀ (l : List L.toSubmodule) (i : ℕ), d ≤ i → (word l).coeff i = 0 := by
  obtain ⟨F, d, h0, hd, hf, hm⟩ := L.exists_lowering_filtration hL
  exact ⟨d, coeff_word_eq_zero (A := L.toSubmodule) hL h0 hd hf hm⟩

end TauCeti.ExpWord
