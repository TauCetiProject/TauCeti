/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.WordBounds
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Comparing nearby polynomial words

Record the coefficients below the common degree bound. If two such
records are close and the inverse of the first word has bounded
coefficients, their quotient has small coefficients. We allow a fixed
rescaling of time in the quotient.
-/

public section

open Polynomial

open Subgroup IsNilpotent TauCeti

namespace Polynomial.ExpWord

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]
  {A : Submodule ℝ R} {d : ℕ}

/-- The coefficient vector up to but excluding order `d`. -/
@[expose] noncomputable def coeffVec (d : ℕ) (p : R[X]) : Fin d → R := fun i ↦ p.coeff i.val

omit [NormedAlgebra ℝ R] [Algebra ℚ R] in
theorem CoeffBound.norm_coeffVec {p : R[X]} {M : ℝ} (h : CoeffBound p M) (d : ℕ) :
    ‖coeffVec d p‖ ≤ (max 1 M) ^ d := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact fun i ↦ ((h.mono (le_max_right 1 M)) i.val).trans
    (pow_le_pow_right₀ (le_max_left _ _) i.isLt.le)

variable (h1 : ‖(1 : R)‖ ≤ 1) (hn : ∀ x ∈ A, IsNilpotent x)
  (hd : ∀ (l : List A) (i : ℕ), d ≤ i → (word l).coeff i = 0)

include hd in
private theorem coeffBound_smul_sub {l m : List A} {C : ℝ} (hC : 0 < C)
    (h : dist (coeffVec d (word l)) (coeffVec d (word m)) < C⁻¹) :
    CoeffBound (C • (word m - word l)) 1 := by
  intro i
  rw [AddMonoidAlgebra.coeff_smul_apply, norm_smul, Real.norm_of_nonneg hC.le,
    coeff_sub, one_pow]
  rcases lt_or_ge i d with hi | hi
  · have h' := (dist_le_pi_dist _ _ (⟨i, hi⟩ : Fin d)).trans h.le
    rw [dist_comm, dist_eq_norm] at h'
    exact (mul_le_mul_of_nonneg_left h' hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
  · rw [hd _ _ hi, hd _ _ hi, sub_zero, norm_zero, mul_zero]
    exact zero_le_one

include h1 hn hd in
/-- Sufficiently close coefficient vectors give a quotient with bounded
coefficients even after a prescribed change of time. -/
theorem exists_dist_coeffVec (M T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l m : List A, CoeffBound (word (reverseNeg l)) M →
      dist (coeffVec d (word l)) (coeffVec d (word m)) < δ →
      CoeffBound (rescale T (word (reverseNeg l ++ m))) 1 := by
  let D := max 1 (‖T‖ * (M + 1))
  let C := D ^ d
  have hD : 1 ≤ D := le_max_left _ _
  have hC : 0 < C := pow_pos (zero_lt_one.trans_le hD) d
  refine ⟨C⁻¹, inv_pos.mpr hC, fun l m hl h i ↦ ?_⟩
  rw [one_pow]
  by_cases hi : i = 0
  · rw [hi, coeff_rescale, pow_zero, one_smul, coeff_zero_word hn]
    exact h1
  rcases le_or_gt d i with hd' | hi'
  · rw [coeff_rescale, hd _ _ hd', smul_zero, norm_zero]
    exact zero_le_one
  have hm := coeffBound_smul_sub hd hC h
  have hp := (((hl.mul hm).scale T).mono (le_max_right 1 _)) i
  rw [mul_smul_comm, mul_sub, word_reverseNeg_mul hn, ← word_append, map_smul,
    map_sub, map_one, AddMonoidAlgebra.coeff_smul_apply, coeff_sub,
    show (1 : R[X]).coeff i = 0 by simp [coeff_one, hi], sub_zero, norm_smul,
    Real.norm_of_nonneg hC.le] at hp
  apply le_of_mul_le_mul_left _ hC
  rw [mul_one]
  exact hp.trans (pow_le_pow_right₀ hD hi'.le)

end Polynomial.ExpWord
