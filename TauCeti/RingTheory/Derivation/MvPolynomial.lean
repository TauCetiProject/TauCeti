/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The chain rule for derivations of polynomial algebras

A derivation `D` of `MvPolynomial σ R` in finitely many variables is determined by its values on
the variables through the partial derivatives: `D p = ∑ i, pderiv i p • D (X i)`.
-/

public section

namespace MvPolynomial

variable {R σ M : Type*} [CommSemiring R] [Fintype σ] [AddCommMonoid M]
  [Module R M] [Module (MvPolynomial σ R) M]

/-- **Chain rule.** A derivation of a polynomial algebra in finitely many variables is the sum of
the partial derivatives weighted by its values on the variables. -/
theorem derivation_eq_sum_pderiv (D : Derivation R (MvPolynomial σ R) M) (p : MvPolynomial σ R) :
    D p = ∑ i, pderiv i p • D (X i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [Derivation.leibniz, hp, Finset.smul_sum]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      mul_smul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end MvPolynomial
