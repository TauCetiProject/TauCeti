/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Data.Matrix.Basis

/-!
# Separability idempotents

A separability idempotent for an `R`-algebra `A` is an element `e = ∑ᵢ xᵢ ⊗ yᵢ` of `A ⊗[R] A`
with `∑ᵢ xᵢ yᵢ = 1` and `(a ⊗ 1) e = e (1 ⊗ a)` for every `a : A`.

The name follows DeMeyer–Ingraham, where `e` is viewed in the enveloping algebra `A ⊗[R] Aᵐᵒᵖ`
and is idempotent there. Here `e` is stated in `A ⊗[R] A`, and it is generally *not* idempotent
for the ring structure of `A ⊗[R] A`: for the matrix example `e = ∑ⱼ Eⱼᵣ ⊗ Eᵣⱼ` below,
`e * e = Eᵣᵣ ⊗ Eᵣᵣ`.

The ground ring `R` (with `e = 1 ⊗ 1`) and the matrix algebras `Matrix ι ι R` (with
`e = ∑ⱼ Eⱼᵣ ⊗ Eᵣⱼ` for a fixed index `r`) have separability idempotents.

## Main definitions

* `TauCeti.IsSeparabilityIdempotent`: `e ∈ A ⊗[R] A` with `∑ᵢ xᵢ yᵢ = 1` and
  `(a ⊗ 1) e = e (1 ⊗ a)`.

## Main results

* `TauCeti.isSeparabilityIdempotent_one_tmul_one_of_isEpi`: the separability idempotent `1 ⊗ 1`
  of an algebra whose structure map is an epimorphism, such as a quotient or a localization of `R`.
* `TauCeti.isSeparabilityIdempotent_one_tmul_one`,
  `TauCeti.isSeparabilityIdempotent_matrix_sum_single`: separability idempotents for `R` and
  for matrix algebras over `R`.

## References

* F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings*, Lecture Notes in
  Mathematics 181, Springer, 1971.
-/

public section

open TensorProduct

namespace TauCeti

/-- A pair of finite families dual for the pairing `(a, b) ↦ φ (a * b)` gives a tensor
satisfying the bimodule identity for a separability idempotent. Only the two reconstruction
formulas are needed, so the pairing need not be symmetric. -/
theorem tmul_one_mul_sum_of_dual {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (φ : A → R) {I : Finset ι} {x y : ι → A}
    (hx : ∀ b : A, ∑ i ∈ I, φ (y i * b) • x i = b)
    (hy : ∀ b : A, ∑ i ∈ I, φ (b * x i) • y i = b) (a : A) :
    (a ⊗ₜ[R] 1) * (∑ i ∈ I, x i ⊗ₜ[R] y i) =
      (∑ i ∈ I, x i ⊗ₜ[R] y i) * (1 ⊗ₜ[R] a) := by
  simp [Finset.mul_sum, Finset.sum_mul]
  -- Sum the same weighted tensors by rows and by columns. On the left, contract with
  -- hx before moving scalars across the tensor, leaving the right side to contract with hy.
  simpa only [↓← sum_tmul, ↓hx, smul_tmul, ← tmul_sum, ← mul_assoc, hy] using
    (Finset.sum_comm (s := I) (t := I) (f := fun i j ↦ (φ (y j * (a * x i)) • x j) ⊗ₜ[R] y i))

section Idempotent

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- An element `e = ∑ᵢ xᵢ ⊗ yᵢ` of `A ⊗[R] A` is a separability idempotent when its product
`∑ᵢ xᵢ yᵢ` is `1` and `(a ⊗ 1) e = e (1 ⊗ a)` for every `a : A`.

The name follows DeMeyer–Ingraham, where `e` is idempotent in the enveloping algebra
`A ⊗[R] Aᵐᵒᵖ`. As an element of the ring `A ⊗[R] A` it is generally not idempotent: the matrix
example `∑ⱼ Eⱼᵣ ⊗ Eᵣⱼ` squares to `Eᵣᵣ ⊗ Eᵣᵣ`. -/
structure IsSeparabilityIdempotent (e : A ⊗[R] A) : Prop where
  /-- The product `∑ᵢ xᵢ yᵢ` of `e = ∑ᵢ xᵢ ⊗ yᵢ` is `1`. -/
  mul'_eq_one : LinearMap.mul' R A e = 1
  /-- Multiplying `e` by `a ⊗ 1` on the left agrees with multiplying it by `1 ⊗ a` on the
  right. -/
  tmul_one_mul_eq_mul_one_tmul : ∀ a : A, (a ⊗ₜ[R] (1 : A)) * e = e * ((1 : A) ⊗ₜ[R] a)

/-- An algebra `A` with `Algebra.IsEpi R A`, such as a quotient or a localization of the ground
ring, has the separability idempotent `1 ⊗ 1`. -/
theorem isSeparabilityIdempotent_one_tmul_one_of_isEpi [Algebra.IsEpi R A] :
    IsSeparabilityIdempotent R A ((1 : A) ⊗ₜ[R] (1 : A)) where
  mul'_eq_one := by simp
  tmul_one_mul_eq_mul_one_tmul a := by
    simpa using ((Algebra.isEpi_iff_forall_one_tmul_eq R A).1 inferInstance a).symm

/-- The ground ring has the separability idempotent `1 ⊗ 1`. -/
theorem isSeparabilityIdempotent_one_tmul_one :
    IsSeparabilityIdempotent R R ((1 : R) ⊗ₜ[R] (1 : R)) :=
  have := Algebra.isEpi_of_surjective_algebraMap R R Function.surjective_id
  isSeparabilityIdempotent_one_tmul_one_of_isEpi R R

end Idempotent

section Matrix

variable (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a fixed index `r`, `∑ⱼ Eⱼᵣ ⊗ Eᵣⱼ` is a separability idempotent of the matrix algebra. -/
theorem isSeparabilityIdempotent_matrix_sum_single (r : ι) :
    IsSeparabilityIdempotent R (Matrix ι ι R)
      (∑ j, Matrix.single j r (1 : R) ⊗ₜ[R] Matrix.single r j (1 : R)) := by
  refine ⟨?_, fun a ↦ ?_⟩
  · simp only [map_sum, LinearMap.mul'_apply, Matrix.single_mul_single_same, mul_one]
    exact Matrix.sum_single_one
  · simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
    simp_rw [← Matrix.sum_single_eq_mul_single_one, ← Matrix.sum_single_mul_single_one _ _ r r,
      Matrix.single_mul_single_same, mul_one, sum_tmul, tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.single_eq_smul_single_one j r (a j l), Matrix.single_eq_smul_single_one r l (a j l),
      smul_tmul]

end Matrix

end TauCeti
