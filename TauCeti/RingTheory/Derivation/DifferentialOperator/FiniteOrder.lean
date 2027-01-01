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
  neg_mem' := fun ⟨m, hm⟩ ↦ ⟨m, neg_mem_differentialOperators hm⟩
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, comp_mem_differentialOperators hm hn⟩

@[simp]
theorem mem_differentialOperatorsSubring (D : M →ₗ[R] M) :
    D ∈ differentialOperatorsSubring R A M ↔ ∃ m, D ∈ differentialOperators R A M M m := Iff.rfl

/-- The `R`-subalgebra of finite-order differential endomorphisms of a module `M`, upgrading
`differentialOperatorsSubring` to a `Subalgebra R (Module.End R M)`. -/
def differentialOperatorsSubalgebra : Subalgebra R (Module.End R M) where
  toSubsemiring := (differentialOperatorsSubring R A M).toSubsemiring
  algebraMap_mem' r := ⟨0, by
    rw [Module.algebraMap_end_eq_smul_id]
    exact Submodule.smul_mem _ r
      (LinearMap.restrictScalars_mem_differentialOperators_zero (LinearMap.id : M →ₗ[A] M))⟩

/-- Membership in `differentialOperatorsSubalgebra` is existence of a finite order. -/
@[simp]
theorem mem_differentialOperatorsSubalgebra (D : Module.End R M) :
    D ∈ differentialOperatorsSubalgebra R A M ↔ ∃ m, D ∈ differentialOperators R A M M m :=
  Iff.rfl

/-- The underlying subsemiring of `differentialOperatorsSubalgebra` is that of
`differentialOperatorsSubring`. -/
@[simp]
theorem toSubsemiring_differentialOperatorsSubalgebra :
    (differentialOperatorsSubalgebra R A M).toSubsemiring =
      (differentialOperatorsSubring R A M).toSubsemiring :=
  (rfl)

end FiniteOrder

end TauCeti
