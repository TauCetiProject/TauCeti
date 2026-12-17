/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Words
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Uniform bounds on the coefficients of words

If the generators have norm at most `M`, the coefficient of order `i` of
a product of `n` exponential paths has norm at most `(n * M)^i`. Rescaling
time by `1 / n` gives bounds independent of the length.
-/

public section

open Polynomial

open Subgroup IsNilpotent TauCeti

namespace Polynomial.ExpWord

variable {R : Type*} [NormedRing R]

/-- A bound on the coefficient of each order. -/
@[expose] def CoeffBound (p : R[X]) (M : ℝ) : Prop := ∀ i : ℕ, ‖p.coeff i‖ ≤ M ^ i

section CoeffBound

variable {p q : R[X]} {M N : ℝ}

theorem CoeffBound.nonneg (h : CoeffBound p M) : 0 ≤ M := by
  simpa only [pow_one] using (norm_nonneg _).trans (h 1)

theorem CoeffBound.mono (h : CoeffBound p M) (hle : M ≤ N) : CoeffBound p N :=
  fun i ↦ (h i).trans (pow_le_pow_left₀ h.nonneg hle i)

theorem CoeffBound.mul (hp : CoeffBound p M) (hq : CoeffBound q N) :
    CoeffBound (p * q) (M + N) := by
  intro i
  rw [coeff_mul, add_pow']
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun jk hjk ↦ ?_
  refine (norm_mul_le _ _).trans ((mul_le_mul (hp jk.1) (hq jk.2) (norm_nonneg _)
    (pow_nonneg hp.nonneg _)).trans ?_)
  rw [nsmul_eq_mul]
  have hj : jk.1 ≤ i := (Finset.mem_antidiagonal.mp hjk) ▸ Nat.le_add_right _ _
  exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp.nonneg _) (pow_nonneg hq.nonneg _))
    (by exact_mod_cast Nat.choose_pos hj)

theorem CoeffBound.scale [NormedAlgebra ℝ R] (hp : CoeffBound p M) (t : ℝ) :
    CoeffBound (Polynomial.rescale t p) (‖t‖ * M) := by
  intro i
  rw [coeff_rescale, norm_smul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (hp i) (by positivity)

end CoeffBound

variable [NormedAlgebra ℝ R] {A : Submodule ℝ R}

/-- A bound on each generator in a word. -/
@[expose] def WordBound (l : List A) (M : ℝ) : Prop := ∀ x ∈ l, ‖x.val‖ ≤ M

section WordBound

variable {l m : List A} {M N : ℝ}

theorem WordBound.mono (h : WordBound l M) (hle : M ≤ N) : WordBound l N :=
  fun x hx ↦ (h x hx).trans hle

theorem WordBound.append (hl : WordBound l M) (hm : WordBound m N) :
    WordBound (l ++ m) (max M N) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact le_max_of_le_left (hl _ hx)
  · exact le_max_of_le_right (hm _ hx)

theorem WordBound.reverseNeg (hl : WordBound l M) :
    WordBound (Polynomial.ExpWord.reverseNeg l) M := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  change ‖-y.val‖ ≤ M
  rw [norm_neg]
  exact hl _ (List.mem_reverse.mp hy)

theorem WordBound.smul (hl : WordBound l M) (t : ℝ) :
    WordBound (l.map (fun x ↦ t • x)) (‖t‖ * M) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  change ‖t • y.val‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hl _ hy) (norm_nonneg _)

theorem exists_wordBound (l : List A) : ∃ M : ℝ, 0 ≤ M ∧ WordBound l M := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp [WordBound]⟩
  | cons x l ih =>
    obtain ⟨M, hM, hl⟩ := ih
    refine ⟨max ‖x.val‖ M, le_max_of_le_right hM, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left _ _
    · exact le_max_of_le_right (hl _ hy)

end WordBound

variable [Algebra ℚ R]

/-- The coefficients of the exponential are bounded by the powers of
the norm of the generator. -/
theorem coeffBound_expPath (h1 : ‖(1 : R)‖ ≤ 1) {x : R} (hx : IsNilpotent x) :
    CoeffBound (expPath x) ‖x‖ := by
  intro i
  have hp : ‖x ^ i‖ ≤ ‖x‖ ^ i := by
    induction i with
    | zero => simpa only [pow_zero] using h1
    | succ i hi =>
      rw [_root_.pow_succ, _root_.pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hf : (1 : ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
  rw [coeff_expPath hx, TauCeti.Associative.dividedPower_def, ← Rat.cast_smul_eq_qsmul ℝ,
     Rat.cast_inv, Rat.cast_natCast,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hf)).trans hp

/-- For a bounded set of generators the norm bound at order `i` grows
at most as the `i`-th power of the length. -/
theorem WordBound.coeffBound (h1 : ‖(1 : R)‖ ≤ 1) (hn : ∀ x ∈ A, IsNilpotent x)
    {l : List A} {M : ℝ} (hl : WordBound l M) : CoeffBound (word l) (l.length * M) := by
  induction l with
  | nil =>
    intro i
    by_cases hi : i = 0
    · rw [hi, coeff_zero_word hn, pow_zero]
      exact h1
    · simp [coeff_one, hi]
  | cons x l ih =>
    have he : ((x :: l).length : ℝ) * M = M + l.length * M := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    rw [he, word_cons]
    exact ((coeffBound_expPath h1 (hn _ x.property)).mono (hl x (by simp))).mul
      (ih fun y hy ↦ hl _ (List.mem_cons_of_mem _ hy))

end Polynomial.ExpWord
