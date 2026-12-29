/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Radical

/-!
# Modules with a largest proper submodule

If a proper submodule `J` of a module contains every proper submodule, then `J` is the only maximal
submodule. So `J` is the Jacobson radical, and the radical is a maximal submodule.

## Main results

* `TauCeti.jacobson_eq_of_forall_ne_top_le`: `J` is the Jacobson radical.
* `TauCeti.isCoatom_jacobson_of_forall_ne_top_le`: the Jacobson radical is a maximal submodule.
-/

public section

namespace TauCeti

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {J : Submodule R M}

/-- A proper submodule that contains every proper submodule is the Jacobson radical. -/
theorem jacobson_eq_of_forall_ne_top_le (hJ : J ≠ ⊤) (h : ∀ N : Submodule R M, N ≠ ⊤ → N ≤ J) :
    Module.jacobson R M = J :=
  le_antisymm (sInf_le (isCoatom_iff_ge_of_le.2 ⟨hJ, fun N hN _ => h N hN⟩))
    (le_sInf fun N hN => (hN.le_iff_eq hJ).1 (h N hN.ne_top) |>.le)

/-- If a proper submodule contains every proper submodule, the Jacobson radical is a maximal
submodule. -/
theorem isCoatom_jacobson_of_forall_ne_top_le (hJ : J ≠ ⊤)
    (h : ∀ N : Submodule R M, N ≠ ⊤ → N ≤ J) : IsCoatom (Module.jacobson R M) := by
  rw [jacobson_eq_of_forall_ne_top_le hJ h]
  exact isCoatom_iff_ge_of_le.2 ⟨hJ, fun N hN _ => h N hN⟩

end TauCeti
