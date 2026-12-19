/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Word.Leading
public import TauCeti.RingTheory.Nilpotent.Exp.Word.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Bounded words with prescribed leading coefficient

Choose a word for each vector of a basis of the space of leading terms.
Multiplication and rescaling then realize every coefficient by a fixed
number of generators. Bounded coefficients require only bounded generators.
-/

public section

open Module Polynomial

open Subgroup IsNilpotent TauCeti

namespace TauCeti.ExpWord

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {A : Submodule ℝ R}
  {j : ℕ}

theorem WordBound.rescaleLeading {l : List A} {B M c : ℝ}
    (hl : WordBound l B) (hB : 0 ≤ B) (hc : |c| ≤ M) (j : ℕ) :
    WordBound (TauCeti.ExpWord.rescaleLeading j c l) (M ^ (j : ℝ)⁻¹ * B) := by
  have hM : 0 ≤ M := (abs_nonneg c).trans hc
  have h (a : ℝ) (ha : a ≤ M) : ‖(max a 0) ^ (j : ℝ)⁻¹‖ * B ≤ M ^ (j : ℝ)⁻¹ * B := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (le_max_right _ _) (max_le ha hM) (by positivity)) hB
  rw [rescaleLeading_def]
  exact ((hl.smul _).append (hl.reverseNeg.smul _)).mono
    (max_le (h c (le_trans (le_abs_self _) hc)) (h (-c) (le_trans (neg_le_abs _) hc)))

variable [Algebra ℚ R] [FiniteDimensional ℝ R] (hn : ∀ x ∈ A, IsNilpotent x)
  (hj : 0 < j)

private theorem exists_word_of_sum {ι : Type*} (b : Basis ι ℝ (leadingSpace hn hj))
    (s : Finset ι) :
    ∃ k : ℕ, ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
      ∀ v : leadingSpace hn hj, ‖v.val‖ ≤ M →
      ∃ l : List A, l.length = k ∧ WordBound l B ∧ VanishesBelow j (word l) ∧
        (word l).coeff j = ∑ i ∈ s, b.repr v i • (b i).val := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ ⟨[], rfl, ?_, ?_, ?_⟩⟩⟩
    · simp [WordBound]
    · exact fun _ hi _ ↦ by simp [coeff_one, hi.ne']
    · simp [coeff_one, hj.ne']
  | @insert i s hi ih =>
    obtain ⟨l, hl, he⟩ := (mem_leadingSpace hn).mp (b i).property
    obtain ⟨L, hL, hbound⟩ := exists_wordBound l
    obtain ⟨k, hk⟩ := ih
    refine ⟨l.length + l.length + k, fun M hM ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := hk M hM
    let f := LinearMap.toContinuousLinearMap (b.coord i)
    let C := (‖f‖ * M) ^ (j : ℝ)⁻¹ * L
    refine ⟨max C B, le_max_of_le_right hB, fun v hv ↦ ?_⟩
    have hc : |b.repr v i| ≤ ‖f‖ * M := by
      rw [← Real.norm_eq_abs, ← Basis.coord_apply]
      exact (f.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    obtain ⟨m, hm, hm', hq, hmj⟩ := hb v hv
    let r := rescaleLeading j (b.repr v i) l
    have hr := hl.rescaleLeading hn (b.repr v i)
    refine ⟨r ++ m, ?_, (hbound.rescaleLeading hL hc j).append hm', ?_, ?_⟩
    · rw [List.length_append, hm, rescaleLeading_length]
    · rw [word_append]
      exact hr.mul hq
    · rw [word_append, coeff_mul_of_vanishesBelow hj
        (coeff_zero_word hn _) (coeff_zero_word hn _) hr,
        coeff_rescaleLeading hn hj hl, he, hmj, Finset.sum_insert hi]

/-- A fixed number of generators suffices for every possible leading
coefficient. Their norm bound depends only on the coefficient bound. -/
theorem exists_word_of_leading :
    ∃ k : ℕ, ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
      ∀ v ∈ leadingSpace hn hj, ‖v‖ ≤ M →
      ∃ l : List A, l.length = k ∧ WordBound l B ∧ VanishesBelow j (word l) ∧
        (word l).coeff j = v := by
  let b := Module.finBasis ℝ (leadingSpace hn hj)
  obtain ⟨k, hk⟩ := exists_word_of_sum hn hj b Finset.univ
  refine ⟨k, fun M hM ↦ ?_⟩
  obtain ⟨B, hB, hb⟩ := hk M hM
  refine ⟨B, hB, fun v hv hv' ↦ ?_⟩
  obtain ⟨l, hl, hl', hq, he⟩ := hb ⟨v, hv⟩ hv'
  refine ⟨l, hl, hl', hq, he.trans ?_⟩
  simpa only [Submodule.coe_sum, SetLike.val_smul] using
    congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)

end TauCeti.ExpWord
