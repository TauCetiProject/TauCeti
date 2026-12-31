/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.Derivation.Basic

/-!
# The Hessian matrix of a family of derivations

For a family `D : ι → Derivation R P P` of derivations of a commutative algebra `P`, the *Hessian*
of `f ∈ P` is the matrix `(Dᵢ (Dⱼ f))`. For the partial derivatives of a polynomial ring it is the
usual matrix of second partial derivatives.

## Main definitions

* `TauCeti.hessian D f`: the matrix `(Dᵢ (Dⱼ f))`.
-/

public section

noncomputable section

namespace TauCeti

variable {R P ι : Type*} [CommSemiring R] [CommSemiring P] [Algebra R P]

/-- The Hessian matrix `(Dᵢ (Dⱼ f))` of `f` with respect to a family of derivations `D`. -/
def hessian (D : ι → Derivation R P P) (f : P) : Matrix ι ι P :=
  Matrix.of fun i j ↦ D i (D j f)

@[simp]
theorem hessian_apply (D : ι → Derivation R P P) (f : P) (i j : ι) :
    hessian D f i j = D i (D j f) := (rfl)

end TauCeti
