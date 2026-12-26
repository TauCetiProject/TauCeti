/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Discriminant
public import TauCeti.RingTheory.NormTrace.Pi

/-!
# Discriminants of finite products

In the basis assembled from bases of the factors, the trace pairing of a finite product
of commutative algebras is block diagonal. Thus the discriminant is the product of the
discriminants, even when the factors have different ranks. In particular this computes
the discriminant of a product of rings of integers.
-/

public section

open Module

namespace Algebra

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
  {κ : ι → Type*}

/-- In the product basis the trace matrix has the trace matrices of the factors as
diagonal blocks and vanishes off these blocks. -/
@[simp]
theorem traceMatrix_pi [∀ i, Finite (κ i)] (b : ∀ i, Basis (κ i) R (S i)) :
    traceMatrix R (Pi.basis b) = Matrix.blockDiagonal' fun i ↦ traceMatrix R (b i) := by
  have : ∀ i, Module.Free R (S i) := fun i ↦ .of_basis (b i)
  have : ∀ i, Module.Finite R (S i) := fun i ↦ .of_basis (b i)
  ext ⟨i, a⟩ ⟨j, c⟩
  rw [traceMatrix_apply, traceForm_apply, TauCeti.Algebra.trace_pi,
    Fintype.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp [traceMatrix_apply, traceForm_apply]
    · simp [Pi.single_eq_of_ne h, Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · intro k hk
    simp [Pi.single_eq_of_ne hk]

/-- The discriminant of a finite product in the product basis is the product of the
discriminants in the given bases. -/
@[simp]
theorem discr_pi [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, Basis (κ i) R (S i)) :
    discr R (Pi.basis b) = ∏ i, discr R (b i) := by
  simp only [discr_def, traceMatrix_pi, Matrix.det_blockDiagonal']

end Algebra
