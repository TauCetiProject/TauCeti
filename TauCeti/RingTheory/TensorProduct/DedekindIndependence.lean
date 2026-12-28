/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Trace.EmbeddingsMatrix

/-!
# The evaluation of a base change at the embeddings

Let `B` be an `A`-algebra that is free of finite rank, and `C` an `A`-algebra that is a domain.
By Dedekind's independence of characters, the embeddings `B →ₐ[A] C` are linearly independent
over `C`, so the matrix `(η (b i))` of their values on a basis `b` of `B` has a right inverse over
the fraction field of `C`. Clearing denominators, it has a right inverse up to a nonzero scalar
of `C` (`Module.Basis.exists_ne_zero_sum_algHom_mul_eq_ite`).

Equivalently, the evaluation map `C ⊗[A] B → ((B →ₐ[A] C) → C)`, sending `c ⊗ b` to the family
`η ↦ c * η b`, has cokernel killed by a nonzero element of `C`
(`TauCeti.exists_ne_zero_forall_exists_liftEquivRight_eq_mul`).
-/

public section

open TensorProduct

namespace TauCeti

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- The evaluation map `C ⊗[A] B → ((B →ₐ[A] C) → C)` of a free `A`-algebra of finite rank in a
domain `C` has cokernel killed by a nonzero element of `C`: some `c ≠ 0` multiplies every family
of values at the embeddings into the values of a single tensor. -/
theorem exists_ne_zero_forall_exists_liftEquivRight_eq_mul [IsDomain C] [Module.Free A B]
    [Module.Finite A B] :
    ∃ c : C, c ≠ 0 ∧ ∀ y : (B →ₐ[A] C) → C, ∃ x : C ⊗[A] B,
      ∀ η, Algebra.TensorProduct.liftEquivRight A C B C η x = c * y η := by
  classical
  have : Fintype (B →ₐ[A] C) := Fintype.ofFinite _
  let b := Module.Free.chooseBasis A B
  obtain ⟨c, hc, W, hW⟩ := b.exists_ne_zero_sum_algHom_mul_eq_ite (C := C)
  have hev (η : B →ₐ[A] C) (c : C) (x : B) :
      Algebra.TensorProduct.liftEquivRight A C B C η (c ⊗ₜ x) = c * η x := by
    simp
  refine ⟨c, hc, fun y ↦ ⟨∑ i, (∑ η, W i η * y η) ⊗ₜ b i, fun η' ↦ ?_⟩⟩
  calc Algebra.TensorProduct.liftEquivRight A C B C η' (∑ i, (∑ η, W i η * y η) ⊗ₜ b i)
      = ∑ η, (∑ i, η' (b i) * W i η) * y η := by
        simp only [map_sum, hev, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = c * y η' := by simp [hW]

end TauCeti
