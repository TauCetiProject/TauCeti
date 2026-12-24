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
polynomials, using `MvPolynomial.aeval_toMvPolynomial_eq_linearSubst`.

For left multiplication on a generic matrix of variables,
`MvPolynomial.jetPairing_mvPolynomialMulLeft` uses `Matrix.pderiv_mvPolynomialMulLeft` directly,
so the column type need not be finite.

The multi-place version, `MvPolynomial.jetPairing_prodMvPolynomialMulLeft`, is the same
adjointness for `Matrix.prodMvPolynomialMulLeft`, proved through the chain rule
`MvPolynomial.pderiv_prodMvPolynomialMulLeft`.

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
left-multiplying by `gᵀ`. The columns need not be finite: differentiation in a variable
involves only its own column in the chain rule for this substitution. -/
theorem jetPairing_mvPolynomialMulLeft {m m' n R : Type*} [CommSemiring R]
    [Fintype m] [Fintype m'] (p : MvPolynomial (m × n) R) (g : Matrix m' m R)
    (q : MvPolynomial (m' × n) R) :
    jetPairing p (g.mvPolynomialMulLeft q : MvPowerSeries (m × n) R) =
      jetPairing (g.transpose.mvPolynomialMulLeft p) (q : MvPowerSeries (m' × n) R) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r =>
    have h := g.eval_mvPolynomialMulLeft (0 : Matrix m n R) q
    have h₀ : constantCoeff (g.mvPolynomialMulLeft q) = constantCoeff q := by
      simpa only [Matrix.mul_zero, Matrix.zero_apply, eval_zero'] using h
    simp only [algHom_C, algebraMap_eq, jetPairing_C, MvPolynomial.constantCoeff_coe, h₀]
  | add p r hp hr => simp only [map_add, LinearMap.add_apply, hp, hr]
  | mul_X p i hp =>
    rw [jetPairing_mul_X, MvPowerSeries.pderiv_coe, g.pderiv_mvPolynomialMulLeft, map_mul,
      Matrix.mvPolynomialMulLeft_X, Finset.mul_sum]
    rw [← coeToMvPowerSeries.ringHom_apply, map_sum]
    simp only [map_sum, coeToMvPowerSeries.ringHom_apply, coe_smul, map_smul, hp,
      Matrix.transpose_apply, ← smul_eq_C_mul, mul_smul_comm, LinearMap.sum_apply,
      LinearMap.smul_apply, jetPairing_mul_X, MvPowerSeries.pderiv_coe]

open scoped Matrix in
/-- Multi-place left multiplication `Matrix.prodMvPolynomialMulLeft z` is adjoint in the jet
pairing to `Matrix.prodMvPolynomialMulLeft (fun τ ↦ (z τ)ᵀ)`.

Provenance: part of the first-column coordinates port whose attribution is recorded in
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.FirstColsCoord`
(grh-lean revision `72fead1`, Apache 2.0); moved here beside
`MvPolynomial.jetPairing_mvPolynomialMulLeft`. -/
theorem jetPairing_prodMvPolynomialMulLeft {Φ : Type*} {m m' n : Φ → Type*}
    [∀ τ, Fintype (m τ)] [∀ τ, Fintype (m' τ)]
    {R : Type*} [CommSemiring R] (p : MvPolynomial (Σ τ : Φ, m τ × n τ) R)
    (z : ∀ τ : Φ, Matrix (m' τ) (m τ) R) (q : MvPolynomial (Σ τ : Φ, m' τ × n τ) R) :
    jetPairing p (Matrix.prodMvPolynomialMulLeft z q : MvPowerSeries (Σ τ : Φ, m τ × n τ) R) =
      jetPairing (Matrix.prodMvPolynomialMulLeft (fun τ ↦ (z τ)ᵀ) p)
        (q : MvPowerSeries (Σ τ : Φ, m' τ × n τ) R) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r =>
    have h₀ : constantCoeff (Matrix.prodMvPolynomialMulLeft z q) = constantCoeff q := by
      have hev : eval (0 : (Σ τ : Φ, m τ × n τ) → R) (Matrix.prodMvPolynomialMulLeft z q) =
          eval (0 : (Σ τ : Φ, m' τ × n τ) → R) q := by
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X q₁ i _ => simp
      simpa only [eval_zero] using hev
    rw [← algebraMap_eq (R := R), AlgHom.commutes, algebraMap_eq, algebraMap_eq,
      jetPairing_C, jetPairing_C, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.constantCoeff_eq, h₀]
  | add p₁ p₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X p idx hp =>
    rcases idx with ⟨τ, a, j⟩
    rw [jetPairing_mul_X, MvPowerSeries.pderiv_coe, pderiv_prodMvPolynomialMulLeft,
      map_mul, Matrix.prodMvPolynomialMulLeft_X, Finset.mul_sum]
    simp only [Matrix.transpose_apply, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      map_sum, map_mul, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_C, ← MvPowerSeries.smul_eq_C_mul, map_smul, hp,
      smul_eq_mul, mul_left_comm, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul,
      smul_eq_C_mul, ← MvPowerSeries.pderiv_coe, ← jetPairing_mul_X]
    congr 1
    rw [mul_assoc, mul_comm (C (z τ b a)), mul_assoc]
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
  rw [MvPowerSeries.subst_coe_eq_coe_aeval, jetPairing_comm (aeval _ _)] at h
  simpa only [jetPairing_monomial, one_mul, coeff_coe] using h

/-- The weighted coefficients of two transposed substitutions agree if multiplying the two
weights by a common regular scalar makes them the multi-index factorials scaled by `C`. -/
theorem weight_mul_coeff_aeval_toMvPolynomial {σ τ R : Type*} [Fintype σ] [Fintype τ]
    [CommRing R] (A : Matrix σ τ R) (a : τ →₀ ℕ) (b : σ →₀ ℕ) {D C wa wb : R}
    (hD : IsLeftRegular D)
    (ha : D * wa = C * a.prod (fun _ m ↦ (m.factorial : R)))
    (hb : D * wb = C * b.prod (fun _ m ↦ (m.factorial : R))) :
    wa * (aeval A.toMvPolynomial (monomial b (1 : R))).coeff a =
      wb * (aeval Aᵀ.toMvPolynomial (monomial a (1 : R))).coeff b := by
  apply hD
  simpa only [← mul_assoc, ha, hb] using
    congrArg (C * ·) (A.factorial_mul_coeff_aeval_toMvPolynomial a b)

end Matrix
