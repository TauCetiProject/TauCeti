/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PolynomialLaw.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# Scalar-valued polynomial laws along lines with nilpotent slope

Let `f : M →ₚₗ[A] A` be a scalar-valued polynomial law over a commutative ring `A`. Its values on
a line `a + X • b` over a polynomial ring `S[X]` form a polynomial in `X`, which is determined by
its classes modulo all the powers `X^(k+1)`. In the quotient `S[X]/(X^(k+1))` the class of `X` is
a nilpotent scalar. Hence identities between values of scalar-valued laws on lines `a + t • b`
that hold for every nilpotent scalar `t`, after every change of coefficient algebra, hold at
`t = 1`.

This is the usual way of extending an identity proved for units to arbitrary elements: if `t` is
nilpotent then `1 + t • b` is a unit.

## Main declarations

* `Polynomial.rTensor_aeval_one_rTensor_C_add_X_smul`: evaluation at `X = 1` sends the line
  `a + X • b` over `S[X]` to `a + b`.
* `PolynomialLaw.toFun_add_eq_of_forall_isNilpotent`: if `f` on the line `a₁ + t • b₁` agrees
  with `g` on the line `a₂ + t • b₂` for every nilpotent scalar `t` of every coefficient algebra
  under `S`, then `f(a₁ + b₁) = g(a₂ + b₂)`.
-/

public section

open TensorProduct Polynomial

namespace Polynomial

/-- Evaluation at `X = 1` sends the line `a + X • b` through the constants `a, b ∈ S ⊗[A] M`,
viewed in `S[X] ⊗[A] M`, to `a + b`. -/
theorem rTensor_aeval_one_rTensor_C_add_X_smul {A S M : Type*} [CommSemiring A] [CommSemiring S]
    [Algebra A S] [AddCommMonoid M] [Module A M] (a b : S ⊗[A] M) :
    ((aeval (R := S) (1 : S)).restrictScalars A).toLinearMap.rTensor M
        ((IsScalarTower.toAlgHom A S S[X]).toLinearMap.rTensor M a +
          (X : S[X]) • (IsScalarTower.toAlgHom A S S[X]).toLinearMap.rTensor M b) = a + b := by
  have hc : ((aeval (R := S) (1 : S)).restrictScalars A).comp (IsScalarTower.toAlgHom A S S[X]) =
      AlgHom.id A S := by
    ext; simp
  simp only [map_add, AlgHom.rTensor_toLinearMap_apply_smul, ← LinearMap.rTensor_comp_apply,
    ← AlgHom.comp_toLinearMap, hc]
  simp

end Polynomial

namespace PolynomialLaw

universe u v

variable {A : Type u} [CommRing A] {M : Type*} [AddCommMonoid M] [Module A M]

/-- Two scalar-valued polynomial laws satisfy `f(a₁ + b₁) = g(a₂ + b₂)` if, after every change of
coefficients `φ : S →ₐ[A] T`, the value of `f` on the line `a₁ + t • b₁` equals the value of `g`
on the line `a₂ + t • b₂` at every nilpotent `t ∈ T`. -/
theorem toFun_add_eq_of_forall_isNilpotent (f g : M →ₚₗ[A] A) {S : Type v} [CommSemiring S]
    [Algebra A S] {a₁ b₁ a₂ b₂ : S ⊗[A] M}
    (h : ∀ (T : Type v) [CommRing T] [Algebra A T] (φ : S →ₐ[A] T) (t : T), IsNilpotent t →
      f.toFun T (φ.toLinearMap.rTensor M a₁ + t • φ.toLinearMap.rTensor M b₁) =
        g.toFun T (φ.toLinearMap.rTensor M a₂ + t • φ.toLinearMap.rTensor M b₂)) :
    f.toFun S (a₁ + b₁) = g.toFun S (a₂ + b₂) := by
  let : CommRing S := (algebraMap A S).commSemiringToCommRing
  let c : S →ₐ[A] S[X] := IsScalarTower.toAlgHom A S S[X]
  let z (a b : S ⊗[A] M) : S[X] ⊗[A] M :=
    c.toLinearMap.rTensor M a + (X : S[X]) • c.toLinearMap.rTensor M b
  -- Along `ψ : S[X] →ₐ[A] T`, the line `z a b` goes to the line through the images of `a` and
  -- `b` with slope `ψ X`.
  have hz {T : Type v} [CommRing T] [Algebra A T] (ψ : S[X] →ₐ[A] T) (a b : S ⊗[A] M) :
      ψ.toLinearMap.rTensor M (z a b) =
        (ψ.comp c).toLinearMap.rTensor M a + ψ X • (ψ.comp c).toLinearMap.rTensor M b := by
    simp only [z, map_add, AlgHom.rTensor_toLinearMap_apply_smul, AlgHom.comp_toLinearMap,
      LinearMap.rTensor_comp_apply]
  -- The two values on the polynomial line agree modulo every power of `X`, hence agree.
  have hline : f.toFun S[X] (z a₁ b₁) = g.toFun S[X] (z a₂ b₂) := by
    apply (TensorProduct.rid A S[X]).injective
    ext k
    refine (AdjoinRoot.mk_X_pow_eq_mk_iff (n := k + 1)).mp ?_ k k.lt_succ_self
    let q : S[X] →ₐ[A] AdjoinRoot (X ^ (k + 1) : S[X]) :=
      (AdjoinRoot.mkₐ (X ^ (k + 1) : S[X])).restrictScalars A
    have hqX : q X = AdjoinRoot.root (X ^ (k + 1) : S[X]) := by simp [q, AdjoinRoot.mk_X]
    have he := h _ (q.comp c) _ (TauCeti.isNilpotent_root_X_pow (k + 1))
    rw [← hqX, ← hz, ← hz, ← isCompat_apply, ← isCompat_apply] at he
    simpa only [LinearMap.rid_rTensor_apply, AlgHom.toLinearMap_apply, q,
      AlgHom.restrictScalars_apply, AdjoinRoot.coe_mkₐ] using congrArg (TensorProduct.rid A _) he
  -- Evaluating at `X = 1` recovers the values at `a₁ + b₁` and `a₂ + b₂`.
  rw [← rTensor_aeval_one_rTensor_C_add_X_smul a₁ b₁,
    ← rTensor_aeval_one_rTensor_C_add_X_smul a₂ b₂, ← isCompat_apply, ← isCompat_apply]
  exact congrArg _ hline

end PolynomialLaw
