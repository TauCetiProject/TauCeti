/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Sums of principal left ideals and matrices

Let `A` be a semiring. A matrix `u a b` of elements with `u a b ∈ A f_b` acts by right
multiplication as a map `⨁ₐ A eₐ → ⨁_b A f_b`, and two matrices which are inverse to each other
relative to the `eₐ` and `f_b` give an isomorphism
(`TauCeti.piSpanSingletonLinearEquivOfMatrix`).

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

/-- **An isomorphism of sums of principal left ideals from a pair of inverse matrices.** Right
multiplication by the matrix `u`, that is `x ↦ (∑ₐ xₐ * u a b)_b`, is an isomorphism from the
product of the left ideals `A eₐ` to the product of the left ideals `A f_b`, with inverse right
multiplication by `v`, when `u a b ∈ A f_b`, `v b a ∈ A eₐ`, and `u v` and `v u` are the diagonal
matrices with entries `eₐ` and `f_b`. -/
def piSpanSingletonLinearEquivOfMatrix :
    (∀ a, (Ideal.span {e a} : Ideal A)) ≃ₗ[A] (∀ b, (Ideal.span {f b} : Ideal A)) where
  toFun x b := ⟨∑ a, (x a : A) * u a b, Submodule.sum_mem _ fun a _ =>
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨u a b, hu a b⟩)⟩
  map_add' x y := funext fun b => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
  map_smul' c x := funext fun b => Subtype.ext (by simp [mul_assoc, Finset.mul_sum])
  invFun y a := ⟨∑ b, (y b : A) * v b a, Submodule.sum_mem _ fun b _ =>
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨v b a, hv b a⟩)⟩
  left_inv x := by
    ext a
    have hx := (mem_span_singleton_iff_mul_eq_self (isIdempotentElem_of_matrix hv huv a)).1
      (x a).property
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, huv, hx]
  right_inv y := by
    ext b
    have hy := (mem_span_singleton_iff_mul_eq_self (isIdempotentElem_of_matrix hu hvu b)).1
      (y b).property
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hvu, hy]

@[simp]
theorem coe_piSpanSingletonLinearEquivOfMatrix_apply (x : ∀ a, (Ideal.span {e a} : Ideal A))
    (b : κ) :
    (piSpanSingletonLinearEquivOfMatrix hu hv huv hvu x b : A) = ∑ a, (x a : A) * u a b :=
  (rfl)

@[simp]
theorem coe_piSpanSingletonLinearEquivOfMatrix_symm_apply
    (y : ∀ b, (Ideal.span {f b} : Ideal A)) (a : ι) :
    ((piSpanSingletonLinearEquivOfMatrix hu hv huv hvu).symm y a : A) = ∑ b, (y b : A) * v b a :=
  (rfl)

end TauCeti
