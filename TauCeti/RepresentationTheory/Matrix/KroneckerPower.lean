/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# The representation of matrices by their Kronecker powers

Square matrices over a commutative semiring `R` act on the functions `(κ → n) → R`, the coordinates
of the `κ`-indexed tensor power of `n → R`, through their Kronecker powers. Since the Kronecker
power is multiplicative for all matrices, this is a representation of the monoid `Matrix n n R`;
a group mapping to `GL n R` acts by composing with the coercion to matrices. It is the coordinate
form of the action on the tensor power itself (`Representation.tensorPower`), by
`Matrix.toMatrix_piTensorProductMap_mulVecLin`.

## Main definitions

* `TauCeti.kroneckerPowerRep R n κ`: the representation `A ↦ A^{⊗κ}` of `Matrix n n R` on
  `(κ → n) → R`.
-/

public section

open Matrix

namespace TauCeti

variable (R n κ : Type*) [CommSemiring R] [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- The representation of the monoid of `n × n` matrices on `(κ → n) → R` in which a matrix acts
by its Kronecker power. -/
def kroneckerPowerRep : Representation R (Matrix n n R) ((κ → n) → R) :=
  mulVecModuleEnd.comp (kroneckerPiHom fun _ : κ ↦ MonoidHom.id (Matrix n n R))

variable {R n κ}

/-- A matrix acts in `TauCeti.kroneckerPowerRep` by multiplication with its Kronecker power. -/
@[simp]
theorem kroneckerPowerRep_apply (A : Matrix n n R) (v : (κ → n) → R) :
    kroneckerPowerRep R n κ A v = A.kroneckerPower κ *ᵥ v := by
  simp only [kroneckerPowerRep, MonoidHom.comp_apply, kroneckerPiHom_apply, MonoidHom.id_apply,
    mulVecModuleEnd_apply, mulVecLin_apply, kroneckerPower_eq_kroneckerPi]

end TauCeti
