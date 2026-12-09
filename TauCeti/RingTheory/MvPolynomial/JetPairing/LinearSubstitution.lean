/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Linear substitution in the jet pairing

`MvPolynomial.jetPairing_subst_toMvPolynomial` moves a linear substitution from a formal
power series to its polynomial differential operator by transposing the coefficient matrix.
It uses the chain rule `Matrix.pderiv_subst_toMvPolynomial` and the adjunction
`MvPolynomial.jetPairing_mul_X`. On monomials it gives the factorial-weighted
transpose identity `Matrix.factorial_mul_coeff_aeval_toMvPolynomial`.

`MvPolynomial.jetPairing_linearSubst` gives the
same adjointness for the square change of variables `MvPolynomial.linearSubst` between
polynomials, and `MvPolynomial.jetPairing_mvPolynomialMulLeft` gives the corresponding adjointness
for left multiplication on a generic matrix of variables (`Matrix.mvPolynomialMulLeft`). The first
uses `MvPolynomial.aeval_toMvPolynomial_eq_linearSubst`, which identifies substituting the rows of
a square matrix as linear forms with `MvPolynomial.linearSubst`.

The identity corresponds to `New.jet_subst_linearSeries` as used in
`New.norm_jet_columnDetProd_subst` in `grh/src/New/Derivatives/Divisibility/Count.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
`MvPolynomial.jetPairing_linearSubst` is adapted from `New.fockPairing_linSubst` in
`src/Lib/GLn/SchurModule/Basic.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), whose Fock pairing of two polynomials is here
the jet pairing of a polynomial with a polynomial viewed as a power series.
-/

public section

namespace MvPolynomial

/-- For a linear substitution with coefficient matrix `A` on a power series, the adjoint
substitution on the polynomial side of the jet pairing has matrix `Aᵀ`.
The matrix may be rectangular or singular. -/
theorem jetPairing_subst_toMvPolynomial {σ τ R : Type*} [CommRing R] [Fintype σ] [Fintype τ]
    (p : MvPolynomial τ R) (A : Matrix σ τ R) (f : MvPowerSeries σ R) :
    jetPairing p (MvPowerSeries.subst (fun i ↦ (A.toMvPolynomial i : MvPowerSeries τ R)) f) =
      jetPairing (aeval A.transpose.toMvPolynomial p) f := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C c =>
    -- Both operators read the constant coefficient, which linear substitution preserves.
    rw [aeval_C, algebraMap_eq, jetPairing_C, jetPairing_C,
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero A.hasSubst_toMvPolynomial
        (fun i ↦ by rw [MvPolynomial.constantCoeff_coe, A.toMvPolynomial_constantCoeff]),
      Algebra.algebraMap_self, RingHom.id_apply]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p j hp =>
    -- Expand both sides along the same column of `A` to use the induction hypothesis termwise.
    rw [jetPairing_mul_X, A.pderiv_subst_toMvPolynomial, map_mul, aeval_X,
      A.transpose.toMvPolynomial_eq_sum_smul_X, Finset.mul_sum]
    simp only [Matrix.transpose_apply, map_sum, map_smul, hp, mul_smul_comm, LinearMap.sum_apply,
      LinearMap.smul_apply, jetPairing_mul_X]

/-- The change of variables `Xᵢ ↦ ∑ⱼ Aᵢⱼ Xⱼ` is adjoint in the jet pairing to the change of
variables with the transposed matrix. -/
theorem jetPairing_linearSubst {σ R : Type*} [CommRing R] [Fintype σ]
    (p : MvPolynomial σ R) (A : Matrix σ σ R) (q : MvPolynomial σ R) :
    jetPairing p ((linearSubst A q : MvPolynomial σ R) : MvPowerSeries σ R) =
      jetPairing (linearSubst A.transpose p) (q : MvPowerSeries σ R) := by
  simpa only [MvPowerSeries.subst_coe_eq_coe_aeval, aeval_toMvPolynomial_eq_linearSubst] using
    jetPairing_subst_toMvPolynomial p A (q : MvPowerSeries σ R)

/-- Left-multiplying a generic matrix of variables by `g` is adjoint in the jet pairing to
left-multiplying by `gᵀ`. -/
theorem jetPairing_mvPolynomialMulLeft {m m' n R : Type*} [CommRing R]
    [Fintype m] [Fintype m'] [Finite n]
    (g : Matrix m' m R) (p : MvPolynomial (m × n) R) (q : MvPolynomial (m' × n) R) :
    jetPairing p ((Matrix.mvPolynomialMulLeft g q : MvPolynomial (m × n) R) :
        MvPowerSeries (m × n) R) =
      jetPairing (Matrix.mvPolynomialMulLeft g.transpose p) (q : MvPowerSeries (m' × n) R) := by
  classical
  have : Fintype n := Fintype.ofFinite n
  let A : Matrix (m' × n) (m × n) R :=
    Matrix.of fun i j ↦ if i.snd = j.snd then g i.fst j.fst else 0
  have hA : aeval A.toMvPolynomial = Matrix.mvPolynomialMulLeft g := by
    refine algHom_ext fun i ↦ ?_
    simp [A, Matrix.toMvPolynomial_eq_sum_smul_X, Fintype.sum_prod_type, smul_eq_C_mul]
  have hAT : aeval A.transpose.toMvPolynomial = Matrix.mvPolynomialMulLeft g.transpose := by
    refine algHom_ext fun j ↦ ?_
    simp [A, Matrix.toMvPolynomial_eq_sum_smul_X, Fintype.sum_prod_type, smul_eq_C_mul, eq_comm]
  rw [← hA, ← MvPowerSeries.subst_coe_eq_coe_aeval, jetPairing_subst_toMvPolynomial, hAT]

end MvPolynomial

namespace Matrix

open MvPolynomial

/-- The coefficient of `X^α` after substituting the rows of `A` in `X^β`, weighted by `α!`,
is the transposed coefficient weighted by `β!`. The matrix may be rectangular. -/
theorem factorial_mul_coeff_aeval_toMvPolynomial {σ τ R : Type*} [Fintype σ] [Fintype τ]
    [CommRing R] (A : Matrix σ τ R) (α : τ →₀ ℕ) (β : σ →₀ ℕ) :
    (α.prod fun _ j ↦ (j.factorial : R)) * (aeval A.toMvPolynomial (monomial β (1 : R))).coeff α =
      (β.prod fun _ j ↦ (j.factorial : R)) *
        (aeval Aᵀ.toMvPolynomial (monomial α (1 : R))).coeff β := by
  have h := jetPairing_subst_toMvPolynomial (monomial α (1 : R)) A
    (monomial β (1 : R) : MvPolynomial σ R)
  rw [MvPowerSeries.subst_coe_eq_coe_aeval, jetPairing_coe_comm (aeval _ _)] at h
  simpa only [jetPairing_monomial, one_mul, coeff_coe] using h

end Matrix
