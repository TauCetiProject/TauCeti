/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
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

private theorem monic_S_and_natDegree_S [Nontrivial R] (n : ℕ) :
    (S R n).Monic ∧ (S R n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    push_cast at h1 ⊢
    have hd : (X * S R (n + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul h1.1, natDegree_X, h1.2]
      omega
    have hlt : (S R n).natDegree < (X * S R (n + 1)).natDegree := by
      rw [hd, h0.2]
      omega
    rw [S_add_two]
    exact ⟨(monic_X.mul h1.1).sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

/-- The polynomial `S R n` is monic for every natural number `n`. -/
theorem monic_S_natCast (n : ℕ) : (S R n).Monic := by
  nontriviality R
  exact (monic_S_and_natDegree_S R n).1

/-- The polynomial `S R n` has degree `n` for every natural number `n`. -/
@[simp]
theorem natDegree_S_natCast [Nontrivial R] (n : ℕ) : (S R n).natDegree = n :=
  (monic_S_and_natDegree_S R n).2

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
