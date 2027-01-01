/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.PartialIsometry
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.Idempotents

/-!
# Bases of orthogonal idempotents

Let `b` be a basis of a `k`-algebra `A` which is a family of orthogonal idempotents, as for the
algebra of functions on a finite set with its indicator functions. Multiplying by `b i` on either
side extracts the coordinate at `i`: `a * b i = b.repr a i • b i`. Hence every coordinate function
is multiplicative, and a finite such basis has sum `1`. If `A` is a ring with a proper star
operation, the members of such a basis are projections.

## Main results

* `OrthogonalIdempotents.mul_basis`, `OrthogonalIdempotents.basis_mul`: multiplication by a
  member of a basis of orthogonal idempotents extracts a coordinate;
* `OrthogonalIdempotents.basis_repr_mul`: the coordinates are multiplicative;
* `OrthogonalIdempotents.completeOrthogonalIdempotents_basis`: a finite basis of orthogonal
  idempotents has sum `1`;
* `OrthogonalIdempotents.isStarProjection_basis`: in a ring with a proper star operation,
  orthogonal idempotents which form a basis are projections.
-/

public section

open Module

variable {k A ι : Type*} [CommSemiring k] [Semiring A] [Algebra k A] {b : Basis ι k A}

/-- Multiplying on the right by a member of a basis of orthogonal idempotents extracts the
corresponding coordinate. -/
theorem OrthogonalIdempotents.mul_basis (hb : OrthogonalIdempotents b) (a : A) (i : ι) :
    a * b i = b.repr a i • b i := by
  classical
  have h : LinearMap.mulRight k (b i) = (b.coord i).smulRight (b i) :=
    b.ext fun j ↦ by obtain rfl | h := eq_or_ne j i <;> simp [hb.mul_eq, *]
  simpa using LinearMap.congr_fun h a

/-- Multiplying on the left by a member of a basis of orthogonal idempotents extracts the
corresponding coordinate. -/
theorem OrthogonalIdempotents.basis_mul (hb : OrthogonalIdempotents b) (a : A) (i : ι) :
    b i * a = b.repr a i • b i := by
  classical
  have h : LinearMap.mulLeft k (b i) = (b.coord i).smulRight (b i) :=
    b.ext fun j ↦ by obtain rfl | h := eq_or_ne i j <;> simp [hb.mul_eq, *]
  simpa using LinearMap.congr_fun h a

/-- The coordinates in a basis of orthogonal idempotents are multiplicative. -/
theorem OrthogonalIdempotents.basis_repr_mul (hb : OrthogonalIdempotents b) (x y : A) (i : ι) :
    b.repr (x * y) i = b.repr x i * b.repr y i := by
  have h : b.repr (x * y * b i) i = b.repr x i * b.repr y i := by
    rw [mul_assoc, hb.mul_basis y, mul_smul_comm, hb.mul_basis x]
    simp [mul_comm]
  rw [← h, hb.mul_basis (x * y)]
  simp

/-- A finite basis of orthogonal idempotents has sum `1`. -/
theorem OrthogonalIdempotents.completeOrthogonalIdempotents_basis [Fintype ι]
    (hb : OrthogonalIdempotents b) : CompleteOrthogonalIdempotents b where
  toOrthogonalIdempotents := hb
  complete := b.ext_elem fun i ↦ by
    classical
    have h := congrArg (b.repr · i) (hb.mul_basis 1 i)
    simp only [one_mul, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] at h
    simp [← h, Finsupp.single_apply]

/-- In a `k`-algebra which is a ring with a proper star operation, the members of a basis of
orthogonal idempotents are projections: they are central, hence normal, and a normal idempotent is
self-adjoint. -/
theorem OrthogonalIdempotents.isStarProjection_basis {A : Type*} [Ring A] [StarRing A]
    [IsProperStar A] [Algebra k A] {b : Basis ι k A} (hb : OrthogonalIdempotents b) (i : ι) :
    IsStarProjection (b i) :=
  isStarProjection_iff_isIdempotentElem_and_isStarNormal.mpr
    ⟨hb.idem i, ⟨by rw [commute_iff_eq, hb.mul_basis, hb.basis_mul]⟩⟩
