/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# The Chebyshev polynomials as a basis

This file packages the Chebyshev polynomials of the first kind as a basis of `R[X]` when `R` is an
integral domain in which `2` is invertible. Mathlib
already proves that `T R n` has degree `n`, records its leading coefficient, and bundles the
family as `Polynomial.Chebyshev.chebyshevTSequence`.  Its generic polynomial-sequence API then
gives a basis whenever all leading coefficients are units.

The rescaled Chebyshev polynomial of the second kind `S R n` is monic of degree `n` for every
natural number `n`. So these polynomials are a basis of `R[X]` for every commutative ring `R`: over
`ℤ` by the same argument, and over `R` by base change.

## Main declarations

* `Polynomial.Chebyshev.chebyshevTBasis`: the basis `n ↦ T R n` of `R[X]`;
* `Polynomial.Chebyshev.monic_S_natCast`, `Polynomial.Chebyshev.natDegree_S_natCast`: the polynomial
  `S R n` is monic of degree `n`;
* `Polynomial.Chebyshev.chebyshevSBasis`: the basis `n ↦ S R n` of `R[X]`.
-/

public section

namespace Polynomial.Chebyshev

section FirstKind

variable {R : Type*} [CommRing R] [IsDomain R] [Invertible (2 : R)]

/-- The leading coefficient of every Chebyshev polynomial of the first kind over `R` is a unit. -/
private lemma isUnit_leadingCoeff_T (n : ℕ) : IsUnit (T R n).leadingCoeff := by
  rw [leadingCoeff_T]
  exact (isUnit_of_invertible (2 : R)).pow _

/-- The Chebyshev polynomials of the first kind, indexed by their nonnegative degree, form a
basis of `R[X]`. -/
noncomputable def chebyshevTBasis : Module.Basis ℕ R R[X] :=
  (chebyshevTSequence R).basis isUnit_leadingCoeff_T

/-- The `n`th vector of the Chebyshev basis is `T R n`. -/
@[simp]
lemma chebyshevTBasis_apply (n : ℕ) : chebyshevTBasis n = T R n :=
  Polynomial.Sequence.basis_eq_self _ _ n

end FirstKind

section SecondKind

variable (R : Type*) [CommRing R]

private theorem isMonicOfDegree_S [Nontrivial R] (n : ℕ) : IsMonicOfDegree (S R n) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using isMonicOfDegree_X R
  | more n h0 h1 =>
    push_cast at h1 ⊢
    rw [S_add_two]
    have h : IsMonicOfDegree (X * S R (n + 1)) (n + 2) := by
      simpa only [add_comm 1, add_assoc, one_add_one_eq_two] using (isMonicOfDegree_X R).mul h1
    exact h.sub (by rw [h0.natDegree_eq]; omega)

/-- The polynomial `S R n` is monic for every natural number `n`. -/
theorem monic_S_natCast (n : ℕ) : (S R n).Monic := by
  nontriviality R
  exact (isMonicOfDegree_S R n).monic

/-- The polynomial `S R n` has degree `n` for every natural number `n`. -/
@[simp]
theorem natDegree_S_natCast [Nontrivial R] (n : ℕ) : (S R n).natDegree = n :=
  (isMonicOfDegree_S R n).natDegree_eq

/-- The rescaled Chebyshev polynomials of the second kind with integer coefficients, as a
polynomial sequence. -/
private noncomputable def intSequenceS : Sequence ℤ where
  elems' n := S ℤ n
  degree_eq' n := by
    rw [degree_eq_natDegree (monic_S_natCast ℤ n).ne_zero, natDegree_S_natCast]

/-- The polynomials `S ℤ n` are a basis of `ℤ[X]`. -/
private noncomputable def intBasisS : Module.Basis ℕ ℤ ℤ[X] :=
  intSequenceS.basis fun n ↦ (monic_S_natCast ℤ n).leadingCoeff ▸ isUnit_one

private theorem intBasisS_apply (n : ℕ) : intBasisS n = S ℤ n :=
  Sequence.basis_eq_self _ _ n

/-- The rescaled Chebyshev polynomials of the second kind, indexed by their nonnegative degree, form
a basis of `R[X]` over every commutative ring `R`. -/
noncomputable def chebyshevSBasis : Module.Basis ℕ R R[X] :=
  (intBasisS.baseChange R).map (polyEquivTensor' ℤ R).symm.toLinearEquiv

/-- The `n`th vector of the basis is `S R n`. -/
@[simp]
theorem chebyshevSBasis_apply (n : ℕ) : chebyshevSBasis R n = S R n := by
  simp [chebyshevSBasis, intBasisS_apply, polyEquivTensor_symm_apply_tmul_eq_smul]

end SecondKind

end Polynomial.Chebyshev
