/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedEval.Mul
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Absolutely convergent evaluation of multivariate power series

Absolute convergence at a point is preserved by polynomial substitution.
In a complete target, evaluation at that point commutes with substitution.
-/

public section

namespace TauCeti.Huber

variable {k : ℕ} {σ A : Type*} [CommSemiring A]

variable {B : Type*} [SeminormedCommRing B] {φ : A →+* B} {z : Fin k → B}
  {f g : MvPowerSeries (Fin k) A} in
/-- Absolute summability of the terms of a product follows from a
real-valued Cauchy product bound on the two families of terms. -/
theorem summable_norm_weightedEvalTerm_mul
    (hf : Summable fun d ↦ ‖weightedEvalTerm φ z f d‖)
    (hg : Summable fun d ↦ ‖weightedEvalTerm φ z g d‖) :
    Summable fun d ↦ ‖weightedEvalTerm φ z (f * g) d‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    (summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun d ↦ ‖weightedEvalTerm φ z f d‖) (g := fun d ↦ ‖weightedEvalTerm φ z g d‖)
      (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)))
  intro d
  rw [weightedEvalTerm_def, MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  apply le_trans _ (norm_mul_le _ _)
  apply le_of_eq
  congr 1
  rw [← Finset.mem_antidiagonal.mp hp]
  simp only [weightedEvalTerm_def, map_mul, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ac_rfl

/-- Evaluation of absolutely convergent series commutes with arbitrary
polynomial substitution, preserving absolute convergence. -/
theorem weightedEval_aeval_of_summable_norm {B : Type*} [NormedCommRing B] [CompleteSpace B]
    {φ : A →+* B} {z : Fin k → B}
    {F : σ → MvPowerSeries (Fin k) A}
    (hF : ∀ i, Summable fun d ↦ ‖weightedEvalTerm φ z (F i) d‖)
    (p : MvPolynomial σ A) :
    (Summable fun d ↦ ‖weightedEvalTerm φ z (MvPolynomial.aeval F p) d‖) ∧
      weightedEval φ z (MvPolynomial.aeval F p) =
        MvPolynomial.eval₂Hom φ (fun i ↦ weightedEval φ z (F i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C, MvPowerSeries.algebraMap_apply]
    refine ⟨summable_of_ne_finset_zero (s := {0}) ?_, weightedEval_C _ _ _⟩
    intro d hd
    rw [Finset.mem_singleton] at hd
    simp [weightedEvalTerm_def, MvPowerSeries.coeff_C_of_ne_zero hd]
  | add p q hp hq =>
    rw [map_add, map_add, weightedEval_add_of_summable hp.1.of_norm hq.1.of_norm, hp.2, hq.2]
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (hp.1.add hq.1), rfl⟩
    intro d
    simp only [weightedEvalTerm_def, map_add, add_mul]
    exact norm_add_le _ _
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
    exact ⟨summable_norm_weightedEvalTerm_mul hp.1 (hF i), by
      rw [weightedEval_mul_of_summable hp.1.of_norm (hF i).of_norm
        (summable_mul_of_summable_norm hp.1 (hF i)), hp.2]⟩

end TauCeti.Huber
