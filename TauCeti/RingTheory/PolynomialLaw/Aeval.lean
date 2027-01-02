/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.PolynomialLaw.Mul
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Polynomials in polynomial laws

Let `M` be an `R`-module and `B` a commutative `R`-algebra. Polynomial laws `M → B` can be
substituted in a polynomial `P` with coefficients in `R`: for a family `f` of such laws,
`PolynomialLaw.aeval f P` is the law `m ↦ P((f k m)ₖ)`, computed after every scalar extension by
evaluating `P` in `S ⊗ B`. If the laws `f k` are homogeneous of degrees `w k` and `P` is weighted
homogeneous of weight `n` for the weights `w`, then it is homogeneous of degree `n`.

For the coordinate forms `f k` of a basis of `M`, this turns a polynomial in the coordinates into
a polynomial law on `M`.

## Main declarations

* `PolynomialLaw.aeval`: the substitution of laws in a polynomial, with its values
  `PolynomialLaw.aeval_toFun` after scalar extension and `PolynomialLaw.ground_aeval` on `M`. It is
  compatible with sums, scalar multiples and products of polynomials.
* `PolynomialLaw.isHomogeneousOfDegree_aeval`: its homogeneity.
-/

public section

noncomputable section

universe u

open TensorProduct MvPolynomial

namespace PolynomialLaw

variable {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
  {B : Type*} [CommSemiring B] [Algebra R B] {κ : Type*}

/-- The polynomial law `m ↦ P((f k m)ₖ)` obtained by substituting a family `f` of polynomial laws
with values in a commutative algebra in a polynomial `P`. -/
protected def aeval (f : κ → M →ₚₗ[R] B) (P : MvPolynomial κ R) : M →ₚₗ[R] B where
  toFun' S _ _ x := MvPolynomial.aeval (fun k ↦ (f k).toFun' S x) P
  isCompat' φ := funext fun x ↦ by
    simp only [Function.comp_apply, AlgHom.rTensor_toLinearMap_apply, comp_aeval_apply,
      ← isCompat_apply']

variable (f : κ → M →ₚₗ[R] B) (P : MvPolynomial κ R)

/-- After scalar extension to `S`, the law `PolynomialLaw.aeval f P` evaluates `P` at the values of
the laws `f k`; this is the version for `S` in the universe of `R`. -/
theorem aeval_toFun' (S : Type u) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (PolynomialLaw.aeval f P).toFun' S x = MvPolynomial.aeval (fun k ↦ (f k).toFun' S x) P :=
  -- This is the field `toFun'` in the definition of `PolynomialLaw.aeval`.
  (rfl)

/-- After scalar extension to `S`, the law `PolynomialLaw.aeval f P` evaluates `P` at the values of
the laws `f k`. -/
@[simp]
theorem aeval_toFun (S : Type*) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (PolynomialLaw.aeval f P).toFun S x = MvPolynomial.aeval (fun k ↦ (f k).toFun S x) P := by
  obtain ⟨n, ψ, p, rfl⟩ := exists_lift x
  simp only [← isCompat_apply, ← toFun'_eq_toFun, aeval_toFun', AlgHom.rTensor_toLinearMap_apply,
    comp_aeval_apply]

/-- On `M` itself, the law `PolynomialLaw.aeval f P` evaluates `P` at the values of the laws
`f k`. -/
@[simp]
theorem ground_aeval (m : M) :
    (PolynomialLaw.aeval f P).ground m = MvPolynomial.aeval (fun k ↦ (f k).ground m) P := by
  simp only [ground_apply, aeval_toFun', ← Algebra.TensorProduct.lid_toLinearEquiv,
    AlgEquiv.toLinearEquiv_apply, ← AlgEquiv.coe_toAlgHom, comp_aeval_apply]

/-- Substituting laws in a variable gives the corresponding law. -/
@[simp]
theorem aeval_X (k : κ) : PolynomialLaw.aeval f (X k) = f k := by
  ext S _ _ x
  rw [aeval_toFun', MvPolynomial.aeval_X]

/-- Substituting laws in the zero polynomial gives the zero law. -/
@[simp]
theorem aeval_zero : PolynomialLaw.aeval f 0 = 0 := by
  ext S _ _ x
  simp

/-- Substitution of laws is additive in the polynomial. -/
@[simp]
theorem aeval_add (Q : MvPolynomial κ R) :
    PolynomialLaw.aeval f (P + Q) = PolynomialLaw.aeval f P + PolynomialLaw.aeval f Q := by
  ext S _ _ x
  simp

/-- Substitution of laws commutes with scalar multiplication of the polynomial. -/
@[simp]
theorem aeval_smul (r : R) : PolynomialLaw.aeval f (r • P) = r • PolynomialLaw.aeval f P := by
  ext S _ _ x
  simp

/-- Substitution of laws is multiplicative in the polynomial. -/
@[simp]
theorem aeval_mul (Q : MvPolynomial κ R) :
    PolynomialLaw.aeval f (P * Q) = PolynomialLaw.aeval f P * PolynomialLaw.aeval f Q := by
  ext S _ _ x
  simp

/-- Precomposing `PolynomialLaw.aeval f P` with a law `g` substitutes the laws `f k ∘ g`. -/
theorem aeval_comp {N : Type*} [AddCommMonoid N] [Module R N] (g : N →ₚₗ[R] M) :
    (PolynomialLaw.aeval f P).comp g = PolynomialLaw.aeval (fun k ↦ (f k).comp g) P := by
  ext S _ _ x
  simp [toFun_comp_apply]

variable {f P} in
/-- Substituting homogeneous laws `f k` of degrees `w k` in a polynomial that is weighted
homogeneous of weight `n` for the weights `w` gives a homogeneous law of degree `n`. -/
theorem isHomogeneousOfDegree_aeval {w : κ → ℕ} {n : ℕ}
    (hf : ∀ k, (f k).IsHomogeneousOfDegree (w k)) (hP : P.IsWeightedHomogeneous w n) :
    (PolynomialLaw.aeval f P).IsHomogeneousOfDegree n :=
  isHomogeneousOfDegree_iff.mpr fun S _ _ s x ↦ by
    simpa [aeval_toFun', (hf _).toFun'_smul, Algebra.smul_def,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_pow] using
      hP.aeval_pow_mul (s ⊗ₜ[R] (1 : B)) fun k ↦ (f k).toFun' S x

end PolynomialLaw
