/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Linear substitution in the jet pairing

`MvPolynomial.jetPairing_subst_toMvPolynomial` moves a linear substitution from a formal
power series to its polynomial differential operator by transposing the coefficient matrix.
It uses the chain rule `Matrix.pderiv_subst_toMvPolynomial` and the adjunction
`MvPolynomial.jetPairing_mul_X`. As a corollary, `MvPolynomial.jetPairing_mvPolynomialMulLeft`
gives the corresponding adjointness for left multiplication on a generic matrix of variables
(`Matrix.mvPolynomialMulLeft`).

The identity corresponds to `New.jet_subst_linearSeries` as used in
`New.norm_jet_columnDetProd_subst` in `grh/src/New/Derivatives/Divisibility/Count.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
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

private theorem pderiv_mvPolynomialMulLeft {m m' n R : Type*} [CommSemiring R]
    [Fintype m] [Fintype m'] (g : Matrix m' m R) (i : m × n) (q : MvPolynomial (m' × n) R) :
    pderiv i (g.mvPolynomialMulLeft q) =
      ∑ a, g a i.1 • g.mvPolynomialMulLeft (pderiv (a, i.2) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q r hq hr => simp [hq, hr, smul_add, Finset.sum_add_distrib]
  | mul_X q j hq =>
    -- Only the substituted variables in the differentiated column contribute.
    have hX : pderiv i (g.mvPolynomialMulLeft (X j)) =
        if j.2 = i.2 then C (g j.1 i.1) else 0 := by
      by_cases h : j.2 = i.2 <;>
        simp [Matrix.mvPolynomialMulLeft_X, pderiv_X, Pi.single_apply, Prod.ext_iff, h, mul_ite]
    simp only [map_mul, Derivation.leibniz, hq, map_add, smul_eq_mul, smul_add, hX,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · by_cases h : j.2 = i.2 <;>
        simp [pderiv_X, Pi.single_apply, Prod.ext_iff, h, eq_comm, smul_ite,
          smul_eq_C_mul, mul_comm]
    · exact Finset.sum_congr rfl fun a _ ↦ mul_smul_comm _ _ _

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
    rw [jetPairing_mul_X, MvPowerSeries.pderiv_coe, pderiv_mvPolynomialMulLeft, map_mul,
      Matrix.mvPolynomialMulLeft_X, Finset.mul_sum]
    rw [← coeToMvPowerSeries.ringHom_apply, map_sum]
    simp only [map_sum, coeToMvPowerSeries.ringHom_apply, coe_smul, map_smul, hp,
      Matrix.transpose_apply, ← smul_eq_C_mul, mul_smul_comm, LinearMap.sum_apply,
      LinearMap.smul_apply, jetPairing_mul_X, MvPowerSeries.pderiv_coe]

end MvPolynomial
