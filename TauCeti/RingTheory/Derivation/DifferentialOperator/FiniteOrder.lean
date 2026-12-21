/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.DifferentialOperator

/-!
# The ring of finite-order differential operators

The union of the increasing order filtration is a subring of the linear endomorphism ring,
with multiplication given by composition.
-/

public section

namespace TauCeti

section FiniteOrder

variable (R A M : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The ring of finite-order differential endomorphisms of a module, with composition as
multiplication. -/
def differentialOperatorsSubring : Subring (M →ₗ[R] M) where
  carrier := {D | ∃ m, D ∈ differentialOperators R A M M m}
  one_mem' := ⟨0,
    LinearMap.restrictScalars_mem_differentialOperators_zero (LinearMap.id : M →ₗ[A] M)⟩
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨max m n,
    add_mem (differentialOperators_mono (le_max_left m n) hm)
      (differentialOperators_mono (le_max_right m n) hn)⟩
  neg_mem' := by
    rintro D ⟨m, hm⟩
    refine ⟨m, ?_⟩
    induction m generalizing D with
    | zero =>
      rw [mem_differentialOperators_zero_iff] at hm ⊢
      simp [hm]
    | succ m ih =>
      rw [mem_differentialOperators_succ_iff] at hm ⊢
      intro a
      rw [map_neg]
      exact ih (hm a)
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, comp_mem_differentialOperators hm hn⟩

@[simp]
theorem mem_differentialOperatorsSubring (D : M →ₗ[R] M) :
    D ∈ differentialOperatorsSubring R A M ↔ ∃ m, D ∈ differentialOperators R A M M m := Iff.rfl

end FiniteOrder

end TauCeti
