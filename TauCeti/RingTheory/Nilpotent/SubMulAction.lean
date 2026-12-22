/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Nilpotent elements under conjugation by units

Conjugation by a unit `u` of a monoid with zero `M` sends `a` to `u a u⁻¹`, so it carries
`aⁿ = 0` to `(u a u⁻¹)ⁿ = u aⁿ u⁻¹ = 0`. The nilpotent elements therefore form a sub-`G`-set
`TauCeti.nilpotentSubMulAction M` for the conjugation action of `ConjAct Mˣ` on `M`. For
`M = Module.End K V` its orbits are the conjugacy classes of nilpotent endomorphisms, and its
stabilizers their centralizers in the general linear group.
-/

public section

namespace TauCeti

variable (M : Type*) [MonoidWithZero M]

/-- The nilpotent elements of a monoid with zero `M`, as a subset stable under conjugation by the
units of `M`. -/
def nilpotentSubMulAction : SubMulAction (ConjAct Mˣ) M where
  carrier := {a | IsNilpotent a}
  smul_mem' u a := fun ⟨k, hk⟩ ↦
    ⟨k, by rw [← smul_pow', hk, ConjAct.units_smul_def, mul_zero, zero_mul]⟩

variable {M} in
@[simp]
theorem mem_nilpotentSubMulAction {a : M} : a ∈ nilpotentSubMulAction M ↔ IsNilpotent a :=
  Iff.rfl

end TauCeti
