/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Uniserial modules

A module is uniserial when its submodules are totally ordered. We express this by
`Std.Total (α := Submodule R M) (· ≤ ·)`. This convention includes the zero module.

## Main results

* `TauCeti.submodule_le_total_of_total` and `TauCeti.quotient_le_total_of_total` show that
  submodules and quotients of uniserial modules are uniserial.
* `TauCeti.le_jacobson_of_ne_top_of_total` places every proper submodule of a uniserial module
  inside its Jacobson radical.
* `TauCeti.isSimpleModule_quotient_jacobson_of_total` and
  `TauCeti.isSimpleModule_socle_of_total` give the simple top and socle of a nonzero
  finite-length uniserial module.
-/

public section

namespace TauCeti

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The source of an injective linear map into a uniserial module is uniserial. -/
theorem submodule_le_total_of_injective [Std.Total (α := Submodule R N) (· ≤ ·)]
    (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Std.Total (α := Submodule R M) (· ≤ ·) where
  total U V := (total_of (· ≤ ·) (U.map f) (V.map f)).imp
    (Submodule.map_le_map_iff_of_injective hf U V).1
    (Submodule.map_le_map_iff_of_injective hf V U).1

/-- The target of a surjective linear map from a uniserial module is uniserial. -/
theorem submodule_le_total_of_surjective [Std.Total (α := Submodule R M) (· ≤ ·)]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Std.Total (α := Submodule R N) (· ≤ ·) where
  total U V := (total_of (· ≤ ·) (U.comap f) (V.comap f)).imp
    (Submodule.comap_le_comap_iff_of_surjective hf).1
    (Submodule.comap_le_comap_iff_of_surjective hf).1

/-- Every submodule of a uniserial module is uniserial. -/
theorem submodule_le_total_of_total [Std.Total (α := Submodule R M) (· ≤ ·)]
    (U : Submodule R M) : Std.Total (α := Submodule R U) (· ≤ ·) :=
  submodule_le_total_of_injective U.subtype U.subtype_injective

end Semiring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [Std.Total (α := Submodule R M) (· ≤ ·)]

/-- Every quotient of a uniserial module is uniserial. -/
theorem quotient_le_total_of_total (U : Submodule R M) :
    Std.Total (α := Submodule R (M ⧸ U)) (· ≤ ·) :=
  submodule_le_total_of_surjective U.mkQ U.mkQ_surjective

/-- Every proper submodule of a uniserial module lies in its Jacobson radical. -/
theorem le_jacobson_of_ne_top_of_total (U : Submodule R M) (hU : U ≠ ⊤) :
    U ≤ Module.jacobson R M := by
  refine le_sInf fun C (hC : IsCoatom C) ↦ ?_
  obtain h | h := total_of (· ≤ ·) U C
  · exact h
  · exact ((hC.le_iff_eq hU).1 h).le

variable (R M)

/-- A nonzero uniserial module with a coatomic submodule lattice has simple top. In particular,
this holds for finitely generated uniserial modules. -/
theorem isSimpleModule_quotient_jacobson_of_total [IsCoatomic (Submodule R M)] [Nontrivial M] :
    IsSimpleModule R (M ⧸ Module.jacobson R M) := by
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨(Module.jacobson_lt_top R M).ne, fun U hU ↦ ?_⟩
  by_contra hne
  exact hU.not_ge (le_jacobson_of_ne_top_of_total U hne)

/-- A nonzero uniserial module with an atomic submodule lattice has simple socle. In particular,
this holds for Artinian uniserial modules. -/
theorem isSimpleModule_socle_of_total [IsAtomic (Submodule R M)] [Nontrivial M] :
    IsSimpleModule R (socle R M) := by
  obtain ⟨A, hA⟩ := IsAtomic.exists_atom (α := Submodule R M)
  have hS : socle R M = A := le_antisymm (socle_le fun B hB ↦ by
    obtain h | h := total_of (· ≤ ·) B A
    · exact h
    · exact le_of_eq (((isSimpleModule_iff_isAtom.1 hB).le_iff_eq hA.ne_bot).1 h).symm)
    (le_socle (isSimpleModule_iff_isAtom.2 hA))
  rw [hS, isSimpleModule_iff_isAtom]
  exact hA

end TauCeti
