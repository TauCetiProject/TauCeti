/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm
import TauCeti.Topology.Circle.Metric

/-!
# Centered principal specialization of Schur polynomials

The centered `k`-letter alphabet has entries `exp (i (2j - (k - 1)) θ)`.
Its alternants are sine Vandermonde products. For diagrams of height at most `k`,
the Schur evaluation is the quotient of the corresponding sine products whenever
the staircase factors are nonzero.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, Section 3,
  Example 1 (principal specialization of the bialternant).
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti

/-- The centered geometric alphabet at angle `θ` for Schur weights with `k` rows. -/
noncomputable def schurWeightAlphabet (k : ℕ) (θ : ℝ) (j : Fin k) : ℂ :=
  Complex.exp (((2 : ℂ) * (j : ℕ) - (k - 1 : ℕ)) * Complex.I * θ)

/-- The entries of the centered alphabet as single complex exponentials. -/
theorem schurWeightAlphabet_def (k : ℕ) (θ : ℝ) (j : Fin k) :
    schurWeightAlphabet k θ j =
      Complex.exp (((2 : ℂ) * (j : ℕ) - (k - 1 : ℕ)) * Complex.I * θ) :=
  (rfl)

/-- The centered geometric alphabet progresses by `exp (2 i θ)`. -/
theorem schurWeightAlphabet_eq_exp_mul_pow (k : ℕ) (θ : ℝ) (j : Fin k) :
    schurWeightAlphabet k θ j =
      Complex.exp (-((k - 1 : ℕ) : ℂ) * Complex.I * θ) *
        Complex.exp (2 * Complex.I * θ) ^ (j : ℕ) := by
  rw [schurWeightAlphabet_def, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  ring

-- Each exponent occurs in exactly `k - 1` pairs, cancelling the centering phase.
private theorem schurWeightAlphabet_alternant_phase (k : ℕ) (θ : ℝ) (α : ℕ → ℕ) :
    (∑ j : Fin k, -(k - 1 : ℕ) * Complex.I * θ * (α j : ℂ)) +
      (∑ i ∈ range k, ∑ j ∈ Ico (i + 1) k, ((α i : ℂ) + α j) * Complex.I * θ) = 0 := by
  have hpair (f : ℕ → ℂ) :
      ∑ i ∈ range k, ∑ j ∈ Ico (i + 1) k, (f i + f j) =
        (k - 1 : ℕ) * ∑ i ∈ range k, f i := by
    rw [← Fin.sum_sum_Ioi_eq_sum_range_sum_Ico k (fun i j => f i + f j),
      Finset.sum_sum_Ioi_add, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_univ_eq_sum_range (fun j => -(k - 1 : ℕ) * Complex.I * θ * (α j : ℂ)),
    ← mul_sum]
  simp_rw [← sum_mul]
  rw [hpair]
  ring

/-- The alternant of arbitrary natural exponents at the centered alphabet is a sine
Vandermonde product. The centering cancels the phases for every angle. -/
theorem eval_schurWeightAlphabet_alternant (k : ℕ) (θ : ℝ) (α : ℕ → ℕ) :
    eval (schurWeightAlphabet k θ) (alternant (Fin k) ℂ fun j => α j) =
      ∏ i ∈ range k, ∏ j ∈ Ico (i + 1) k,
        (-2 * Complex.I) * Complex.sin (((α i : ℂ) - α j) * θ) := by
  let q := Complex.exp (2 * Complex.I * θ)
  let c := Complex.exp (-((k - 1 : ℕ) : ℂ) * Complex.I * θ)
  have hdet : eval (schurWeightAlphabet k θ) (alternant (Fin k) ℂ fun j => α j) =
      (∏ j : Fin k, c ^ α j) * eval (fun j : Fin k => q ^ (j : ℕ))
        (alternant (Fin k) ℂ fun j => α j) := by
    simp only [eval_alternant, schurWeightAlphabet_eq_exp_mul_pow, mul_pow]
    exact Matrix.det_mul_row _ _
  rw [hdet, ← aeval_eq_eval, aeval_pow_alternant]
  have hfactor (i : ℕ) :
      (∏ j ∈ Ico (i + 1) k, (q ^ α j - q ^ α i)) =
        Complex.exp (∑ j ∈ Ico (i + 1) k, ((α i : ℂ) + α j) * Complex.I * θ) *
          ∏ j ∈ Ico (i + 1) k, (-2 * Complex.I) * Complex.sin (((α i : ℂ) - α j) * θ) := by
    rw [Complex.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    dsimp only [q]
    have h := exp_mul_I_sub_exp_mul_I (2 * (α i : ℝ) * θ) (2 * (α j : ℝ) * θ)
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    push_cast [Complex.ofReal_sin] at h
    ring_nf at h ⊢
    linear_combination -h
  simp_rw [hfactor]
  rw [prod_mul_distrib, ← Complex.exp_sum]
  have hc : (∏ j : Fin k, c ^ α j) =
      Complex.exp (∑ j : Fin k, -(k - 1 : ℕ) * Complex.I * θ * (α j : ℂ)) := by
    simp only [c, Complex.exp_sum, Complex.exp_mul_natCast]
  rw [hc, ← mul_assoc, ← Complex.exp_add, schurWeightAlphabet_alternant_phase,
    Complex.exp_zero, one_mul]

/-- Schur evaluation at the centered geometric alphabet, expressed as a real sine product.
The diagram must have height at most `k` and the staircase alternant must have no zero factor. -/
theorem eval_schurWeightAlphabet_diagramSchurPoly {k : ℕ} {θ : ℝ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ k) (hθ : ∀ d : ℕ, 0 < d → d < k → Real.sin (d * θ) ≠ 0) :
    eval (schurWeightAlphabet k θ) (diagramSchurPoly k ℂ μ) =
      ((∏ i ∈ range k, ∏ j ∈ Ico (i + 1) k,
        Real.sin (((μ.betaNumber k i : ℝ) - μ.betaNumber k j) * θ) /
          Real.sin (((j : ℝ) - i) * θ) : ℝ) : ℂ) := by
  have h := congrArg (eval (schurWeightAlphabet k θ))
    (diagramSchurPoly_mul_alternant (R := ℂ) k μ hμ)
  rw [map_mul, eval_schurWeightAlphabet_alternant k θ (fun j => k - 1 - j),
    eval_schurWeightAlphabet_alternant k θ (μ.betaNumber k)] at h
  have hstair (i j : ℕ) (hij : i ∈ range k) (hj : j ∈ Ico (i + 1) k) :
      Complex.sin ((((k - 1 - i : ℕ) : ℂ) - (k - 1 - j : ℕ)) * θ) =
        (Real.sin (((j : ℝ) - i) * θ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    have hi := mem_range.mp hij
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    congr 2
    push_cast [Nat.cast_sub (show i ≤ k - 1 by omega),
      Nat.cast_sub (show j ≤ k - 1 by omega)]
    ring
  have hden (i j : ℕ) (hj : j ∈ Ico (i + 1) k) :
      Real.sin (((j : ℝ) - i) * θ) ≠ 0 := by
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    rw [← Nat.cast_sub (show i ≤ j by omega)]
    exact hθ (j - i) (by omega) (by omega)
  refine mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i hi => prod_ne_zero_iff.mpr fun j hj =>
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (hstair i j hi hj ▸ Complex.ofReal_ne_zero.mpr (hden i j hj))) (h.trans ?_)
  push_cast
  simp_rw [← prod_mul_distrib]
  refine prod_congr rfl fun i hi => prod_congr rfl fun j hj => ?_
  rw [hstair i j hi hj]
  push_cast
  have hd : Complex.sin (((j : ℂ) - i) * θ) ≠ 0 := by
    exact_mod_cast hden i j hj
  rw [mul_left_comm (_ / _) (-2 * Complex.I), ← mul_assoc]
  rw [mul_assoc (-2 * Complex.I), div_mul_cancel₀ _ hd]

/-- When `sin θ ≠ 0`, the sum of the centered geometric alphabet is the symmetric
quantum integer `sin (k θ) / sin θ`. -/
theorem sum_schurWeightAlphabet (k : ℕ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    (∑ i, schurWeightAlphabet k θ i) = (Real.sin (k * θ) / Real.sin θ : ℝ) := by
  by_cases hk : k = 0
  · subst k
    simp
  simp only [schurWeightAlphabet_eq_exp_mul_pow, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => Complex.exp (2 * Complex.I * θ) ^ j)]
  push_cast
  rw [eq_div_iff (by exact_mod_cast hθ : Complex.sin (θ : ℂ) ≠ 0), mul_assoc,
    Complex.geom_sum_exp_two_mul_I_mul_mul_sin, ← mul_assoc, ← Complex.exp_add]
  have hphase : -((k - 1 : ℕ) : ℂ) * Complex.I * θ +
      Complex.I * (((k : ℂ) - 1) * θ) = 0 := by
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
    ring
  rw [hphase, Complex.exp_zero, one_mul]

end TauCeti
