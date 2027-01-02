/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Algebra.OreExtension.Derivation
public import TauCeti.RingTheory.DifferentialPolynomial.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# The linearization of differential polynomials

The linearization, or Fréchet derivative, of a differential polynomial `b` in the indeterminates
`yⱼ` is the row of linear differential operators `D_{b,j} = ∑ₙ (∂b / ∂yⱼ⁽ⁿ⁾) Xⁿ`, where `X` stands
for the translation `∂`. This file defines the product `∑ⱼ D_{b,j} vⱼ` with a column `v` of
differential operators. It is the derivation `E` in `b` with `E yⱼ = vⱼ` and `E ∂ = X E`.

## Main definitions

* `TauCeti.DifferentialPolynomial.linearization v`: the derivation `b ↦ ∑ⱼ D_{b,j} vⱼ`.
* `TauCeti.DifferentialPolynomial.instRingOperatorRing`: the ring structure on the differential
  operators over differential polynomials.

## Main results

* `TauCeti.DifferentialPolynomial.linearization_eq_sum`: the formula in partial derivatives.
* `TauCeti.DifferentialPolynomial.linearization_deriv`: the linearization of `∂ b` is `X` times the
  linearization of `b`.
* `TauCeti.DifferentialPolynomial.eq_linearization`: the derivations `E` with values in differential
  operators and `E ∂ = X E` are determined by their values at the indeterminates.
-/

public section

noncomputable section

namespace TauCeti.DifferentialPolynomial

open Derivation.OperatorRing
open MvPolynomial (X mkDerivationEquiv mkDerivation_X pderiv)

/-- The ring of differential operators over the differential polynomials. The general instance for
Ore extensions starts from the ring structure of the coefficients, whose semiring structure agrees
with that of the polynomial semiring only after unfolding. In this instance the two agree by
construction, so that the lemmas on signs apply. -/
instance instRingOperatorRing {k ι : Type*} [CommRing k] : Ring (deriv k ι).OperatorRing where
  __ : Semiring (deriv k ι).OperatorRing := inferInstance
  __ : AddCommGroup (deriv k ι).OperatorRing := OreExtension.instAddCommGroup

variable {k ι : Type*} [CommSemiring k]

/-- The linearization of differential polynomials, applied to a column `v` of differential
operators: the derivation `b ↦ ∑ (∂b / ∂yⱼ⁽ⁿ⁾) Xⁿ vⱼ`. -/
def linearization : (ι → (deriv k ι).OperatorRing) →ₗ[k]
    Derivation k (DifferentialPolynomial k ι) (deriv k ι).OperatorRing :=
  (mkDerivationEquiv k).toLinearMap ∘ₗ
    LinearMap.pi fun p ↦ LinearMap.mulLeft k (OreExtension.X ^ p.2) ∘ₗ LinearMap.proj p.1

@[simp]
theorem linearization_X (v : ι → (deriv k ι).OperatorRing) (p : ι × ℕ) :
    linearization v (X p) = OreExtension.X ^ p.2 * v p.1 :=
  mkDerivation_X _ _ _

/-- The linearization in terms of partial derivatives: `b ↦ ∑ (∂b / ∂yⱼ⁽ⁿ⁾) Xⁿ vⱼ`. -/
theorem linearization_eq_sum (v : ι → (deriv k ι).OperatorRing) (b : DifferentialPolynomial k ι) :
    linearization v b = ∑ q ∈ b.vars, pderiv q b • (OreExtension.X ^ q.2 * v q.1) := by
  rw [MvPolynomial.derivation_apply_eq_sum_vars]
  simp only [linearization_X]

/-- The linearization of `∂ b` is `X` times the linearization of `b`. -/
@[simp]
theorem linearization_deriv (v : ι → (deriv k ι).OperatorRing) (b : DifferentialPolynomial k ι) :
    linearization v (deriv k ι b) = OreExtension.X * linearization v b := by
  induction b using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [mul_add, hP, hQ]
  | mul_X P p hP =>
    simp only [Derivation.leibniz, map_add, hP, deriv_X, linearization_X, mul_add, X_mul_smul,
      smul_eq_mul, pow_succ', mul_assoc]
    abel

/-- **Uniqueness of the linearization.** A derivation `E` with values in the differential operators
and `E (∂ b) = X * E b` is determined by its values at the indeterminates. -/
theorem eq_linearization
    {E : Derivation k (DifferentialPolynomial k ι) (deriv k ι).OperatorRing}
    (hE : ∀ b, E (deriv k ι b) = OreExtension.X * E b) :
    E = linearization fun j ↦ E (X (j, 0)) :=
  derivation_ext_of_deriv (OreExtension.X * ·) hE (linearization_deriv _) (by simp)

/-- The linearization commutes with multiplication by a differential operator on the right. -/
theorem linearization_mul_right (v : ι → (deriv k ι).OperatorRing) (P : (deriv k ι).OperatorRing)
    (b : DifferentialPolynomial k ι) :
    linearization (fun j ↦ v j * P) b = linearization v b * P := by
  induction b using MvPolynomial.induction_on with
  | C a => simp
  | add Q R hQ hR => simp [add_mul, hQ, hR]
  | mul_X Q p hQ => simp [Derivation.leibniz, hQ, add_mul, mul_assoc, smul_mul_assoc]

end TauCeti.DifferentialPolynomial
