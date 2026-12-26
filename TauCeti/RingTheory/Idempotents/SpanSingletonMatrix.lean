/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Sums of principal left ideals and matrices

Let `A` be a semiring. A matrix `u a b` of elements with `u a b ∈ A f_b` acts by right
multiplication as a map `⨁ₐ A eₐ → ⨁_b A f_b`, and two matrices which are inverse to each other
relative to the `eₐ` and `f_b` give an isomorphism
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
  (hu : ∀ a b, u a b * f b = u a b) (hv : ∀ b a, v b a * e a = v b a)
  (huv : ∀ a a', ∑ b, u a b * v b a' = if a = a' then e a else 0)
  (hvu : ∀ b b', ∑ a, v b a * u a b' = if b = b' then f b else 0)

omit [Fintype ι] [DecidableEq κ] in
include hv huv in
private theorem isIdempotentElem_of_matrix (a : ι) : IsIdempotentElem (e a) := by
  have h := huv a a
  rw [ite_eq_left rfl] at h
  calc e a * e a = (∑ b, u a b * v b a) * e a := by rw [h]
    _ = e a := by
      simp only [Finset.sum_mul, mul_assoc, hv]
      exact h

omit [Fintype κ] [DecidableEq κ] in
private theorem isIdempotentElem_diagonal (he : ∀ a, IsIdempotentElem (e a)) :
    IsIdempotentElem (Matrix.diagonal e) := by
  simp [IsIdempotentElem, Matrix.diagonal_mul_diagonal, (he _).eq]

omit [Fintype κ] [DecidableEq κ] in
/-- The row space of a diagonal matrix of idempotents is the product of the left ideals which they
generate. -/
private theorem range_vecMulLinear_diagonal (he : ∀ a, IsIdempotentElem (e a)) :
    LinearMap.range (Matrix.diagonal e).vecMulLinear =
      Submodule.pi Set.univ fun a => (Ideal.span {e a} : Ideal A) := by
  ext v
  simp [(isIdempotentElem_diagonal he).mem_range_vecMulLinear_iff, funext_iff,
    Matrix.vecMul_diagonal, mem_span_singleton_iff_mul_eq_self (he _)]

/-- **An isomorphism of sums of principal left ideals from a pair of inverse matrices.** Right
multiplication by the matrix `u`, that is `x ↦ (∑ₐ xₐ * u a b)_b`, is an isomorphism from the
product of the left ideals `A eₐ` to the product of the left ideals `A f_b`, with inverse right
multiplication by `v`, when `u a b ∈ A f_b`, `v b a ∈ A eₐ`, and `u v` and `v u` are the diagonal
matrices with entries `eₐ` and `f_b`. -/
def piSpanSingletonLinearEquivOfMatrix :
    (∀ a, (Ideal.span {e a} : Ideal A)) ≃ₗ[A] (∀ b, (Ideal.span {f b} : Ideal A)) :=
  have he := isIdempotentElem_of_matrix hv huv
  have hf := isIdempotentElem_of_matrix hu hvu
  (Submodule.piEquiv _).symm ≪≫ₗ
    (LinearEquiv.ofEq _ _ (range_vecMulLinear_diagonal he)).symm ≪≫ₗ
    Matrix.linearEquivRangeVecMulLinearOfMulEq (x := Matrix.of u) (y := Matrix.of v)
      (by ext a a'; simp [Matrix.mul_apply, huv, Matrix.diagonal_apply])
      (by ext b b'; simp [Matrix.mul_apply, hvu, Matrix.diagonal_apply])
      (isIdempotentElem_diagonal he) (isIdempotentElem_diagonal hf) ≪≫ₗ
    LinearEquiv.ofEq _ _ (range_vecMulLinear_diagonal hf) ≪≫ₗ Submodule.piEquiv _

@[simp]
theorem coe_piSpanSingletonLinearEquivOfMatrix_apply (x : ∀ a, (Ideal.span {e a} : Ideal A))
    (b : κ) :
    (piSpanSingletonLinearEquivOfMatrix hu hv huv hvu x b : A) = ∑ a, (x a : A) * u a b := by
  simp [piSpanSingletonLinearEquivOfMatrix, Matrix.vecMul, dotProduct]

@[simp]
theorem coe_piSpanSingletonLinearEquivOfMatrix_symm_apply
    (y : ∀ b, (Ideal.span {f b} : Ideal A)) (a : ι) :
    ((piSpanSingletonLinearEquivOfMatrix hu hv huv hvu).symm y a : A) = ∑ b, (y b : A) * v b a := by
  simp [piSpanSingletonLinearEquivOfMatrix, Matrix.vecMul, dotProduct]

end TauCeti
