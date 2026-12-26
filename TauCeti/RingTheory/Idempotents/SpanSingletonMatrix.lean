/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.LinearAlgebra.Pi

/-!
# Sums of principal left ideals and matrices

Let `A` be a semiring. Two matrices whose products in either order are diagonal matrices
with idempotent entries `eₐ` and `f_b` give an isomorphism `⨁ₐ A eₐ ≃ₗ[A] ⨁_b A f_b`
(`TauCeti.piSpanSingletonLinearEquivOfMatrix`). It is the isomorphism
`Matrix.linearEquivRangeVecMulLinearOfMulEq` between the row spaces of the diagonal matrices with
entries `eₐ` and `f_b`, whose row spaces are these sums.

Matrices with a single row give the splitting of `Ae` along a decomposition of `e` into orthogonal
idempotents (`OrthogonalIdempotents.spanSingletonSumEquivPi`) and the isomorphism of `Ae` with a
direct power of `Af` (`TauCeti.piSpanSingletonLinearEquiv`).
-/

public section

namespace TauCeti

variable {A ι κ : Type*} [Semiring A] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {e : ι → A} {f : κ → A} {u : ι → κ → A} {v : κ → ι → A}
  (he : ∀ a, IsIdempotentElem (e a)) (hf : ∀ b, IsIdempotentElem (f b))
  (huv : ∀ a a', ∑ b, u a b * v b a' = if a = a' then e a else 0)
  (hvu : ∀ b b', ∑ a, v b a * u a b' = if b = b' then f b else 0)

/-- **An isomorphism of sums of principal left ideals from a pair of inverse matrices.** Right
multiplication by the matrix `u`, that is `x ↦ (∑ₐ xₐ * u a b)_b`, is an isomorphism from the
product of the left ideals `A eₐ` to the product of the left ideals `A f_b`, with inverse right
multiplication by `v`, when `u v` and `v u` are diagonal with idempotent entries `eₐ` and `f_b`. -/
def piSpanSingletonLinearEquivOfMatrix :
    (∀ a, (Ideal.span {e a} : Ideal A)) ≃ₗ[A] (∀ b, (Ideal.span {f b} : Ideal A)) :=
  (Submodule.piEquiv _).symm ≪≫ₗ
    (LinearEquiv.ofEq _ _ (Matrix.range_vecMulLinear_diagonal e)).symm ≪≫ₗ
    Matrix.linearEquivRangeVecMulLinearOfMulEq (x := Matrix.of u) (y := Matrix.of v)
      (by ext a a'; simp [Matrix.mul_apply, huv, Matrix.diagonal_apply])
      (by ext b b'; simp [Matrix.mul_apply, hvu, Matrix.diagonal_apply])
      (Matrix.isIdempotentElem_diagonal he) (Matrix.isIdempotentElem_diagonal hf) ≪≫ₗ
    LinearEquiv.ofEq _ _ (Matrix.range_vecMulLinear_diagonal f) ≪≫ₗ Submodule.piEquiv _

@[simp]
theorem coe_piSpanSingletonLinearEquivOfMatrix_apply (x : ∀ a, (Ideal.span {e a} : Ideal A))
    (b : κ) :
    (piSpanSingletonLinearEquivOfMatrix he hf huv hvu x b : A) = ∑ a, (x a : A) * u a b := by
  simp [piSpanSingletonLinearEquivOfMatrix, Matrix.vecMul, dotProduct]

@[simp]
theorem coe_piSpanSingletonLinearEquivOfMatrix_symm_apply
    (y : ∀ b, (Ideal.span {f b} : Ideal A)) (a : ι) :
    ((piSpanSingletonLinearEquivOfMatrix he hf huv hvu).symm y a : A) = ∑ b, (y b : A) * v b a := by
  simp [piSpanSingletonLinearEquivOfMatrix, Matrix.vecMul, dotProduct]

end TauCeti
