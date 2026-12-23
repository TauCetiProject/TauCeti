/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# The linear representation underlying an action by algebra automorphisms

Let `G` be a monoid and let `act : G →* (A ≃ₐ[k] A)` be an action of `G` on a `k`-algebra `A` by
`k`-algebra automorphisms. Forgetting the multiplication of `A` gives a `k`-linear
representation of `G` on `A`.

## Main definitions

* `MonoidHom.toRepresentation`: the `k`-linear representation `σ ↦ act σ` of `G` on `A`.

## Main results

* `MonoidHom.toRepresentation_apply`: `act.toRepresentation σ x = act σ x`.
-/

@[expose] public section

namespace MonoidHom

variable {k G A : Type*} [CommSemiring k] [Monoid G] [Semiring A] [Algebra k A]

/-- An action of a monoid `G` on a `k`-algebra `A` by `k`-algebra automorphisms, as a `k`-linear
representation of `G` on `A`. -/
noncomputable def toRepresentation (act : G →* (A ≃ₐ[k] A)) : Representation k G A :=
  (AlgEquiv.toLinearMapHom k A).comp act

/-- `act.toRepresentation σ` is `act σ`. -/
@[simp]
theorem toRepresentation_apply (act : G →* (A ≃ₐ[k] A)) (σ : G) (x : A) :
    act.toRepresentation σ x = act σ x :=
  rfl

end MonoidHom
