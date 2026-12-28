/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.Basic

/-!
# The conjugation action on the endomorphisms of a representation

Let `ρ` be a representation of a group `G` on a module `V`. Mathlib's `Representation.linHom ρ ρ`
is the representation of `G` on the endomorphisms of `V` in which `g` maps `A` to
`ρ g ∘ A ∘ ρ g⁻¹`. This file identifies the action of `g` with `LinearEquiv.conj` of the linear
equivalence `ρ g`, so that the lemmas about conjugation by a linear equivalence apply to it.

## Main results

* `Representation.linHom_self_apply_eq_conj`: the action of `g` on the endomorphisms is
  conjugation by the linear equivalence `ρ g`.
-/

public section

open LinearMap.GeneralLinearGroup (generalLinearEquiv)

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- The action of `g` on the endomorphisms of a representation `ρ` of a group, in Mathlib's
representation `Representation.linHom ρ ρ`, is conjugation by `ρ g` as a linear equivalence. -/
theorem linHom_self_apply_eq_conj (ρ : Representation k G V) (g : G) (A : Module.End k V) :
    ρ.linHom ρ g A = (generalLinearEquiv k V (ρ.asGroupHom g)).conj A := by
  ext x
  have h : (generalLinearEquiv k V (ρ.asGroupHom g)).symm x = ρ g⁻¹ x := by
    simp [LinearEquiv.symm_apply_eq, asGroupHom_apply]
  simp [linHom_apply, LinearEquiv.conj_apply_apply, h, asGroupHom_apply]

end Representation
