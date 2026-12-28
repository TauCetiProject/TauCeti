/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.Algebra.LinearRecurrence.NatShift
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.CayleyHamilton

/-!
# Infinite powers of a nonzero module

Over a commutative semiring, an infinite product of copies of a nonzero module is not finitely
generated (`Module.not_finite_pi_of_infinite`). Restriction to countably many coordinates gives
a quotient onto the sequences. A finite free cover of the sequences would lift the left shift
to a matrix, imposing a Cayley–Hamilton recurrence (`Matrix.exists_pow_card_add_sum_eq_sum`)
on every sequence. A sequence supported only at the degree of the recurrence violates it.
-/

public section

namespace Module

/-- An infinite product of copies of a nonzero module over a commutative semiring is not
finitely generated. No freeness or cancellation in the module is required. -/
theorem not_finite_pi_of_infinite {R ι N : Type*} [CommSemiring R] [Infinite ι]
    [AddCommMonoid N] [Module R N] [Nontrivial N] : ¬ Module.Finite R (ι → N) := fun _ ↦ by
  let e := Infinite.natEmbedding ι
  have : Module.Finite R (ℕ → N) := .of_surjective _
    (LinearMap.funLeft_surjective_of_injective R N e e.injective)
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R (ℕ → N)
  obtain ⟨f, hf⟩ := projective_lifting_property p (LinearMap.funLeft R N Nat.succ ∘ₗ p) hp
  have hpow (j : ℕ) (v : Fin n → R) : p ((f ^ j) v) 0 = p v j := by
    rw [← End.pow_apply_of_comp_eq hf, TauCeti.funLeft_succ_pow_apply, zero_add]
  -- A sequence supported at `n` kills all lower terms of the recurrence, but not the leading one.
  have hCH := Matrix.exists_pow_card_add_sum_eq_sum (LinearMap.toMatrixAlgEquiv' f)
  rw [Fintype.card_fin] at hCH
  obtain ⟨_, _, hrec⟩ := hCH
  obtain ⟨y, hy⟩ := exists_ne (0 : N)
  obtain ⟨x, hx⟩ := hp (Pi.single n y)
  let ev : End R (Fin n → R) →ₗ[R] N := LinearMap.proj 0 ∘ₗ p ∘ₗ LinearMap.applyₗ x
  have hev (j : ℕ) : ev (f ^ j) = p x j := hpow j x
  have hz (j : Fin n) : ev (f ^ (j : ℕ)) = 0 := by
    rw [hev, hx, Pi.single_eq_of_ne j.isLt.ne]
  have h := congrArg (fun A ↦ ev (Matrix.toLinAlgEquiv' A)) hrec
  simp only [map_add, map_sum, map_smul, map_pow, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',
    hz, smul_zero, Finset.sum_const_zero, add_zero] at h
  rw [hev, hx, Pi.single_eq_same] at h
  exact hy h

end Module
