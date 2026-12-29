/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Ring homomorphisms out of a power series ring

Let `ψ : R⟦X⟧ →+* S` be a ring homomorphism, not assumed continuous for any topology. This file
gives a sufficient criterion for `ψ` to be local, in terms of its restriction to the constants and
of the element `ψ X`.

## Main results

* `RingHom.isLocalHom_of_comp_C`: `ψ` is local if it is local on the constants and `ψ X` lies in
  the Jacobson radical.
-/

public section

open PowerSeries

namespace RingHom

variable {R S : Type*} [Ring R] [Ring S]

/-- A ring homomorphism out of `R⟦X⟧` is local when it is local on the constants and sends `X` into
the Jacobson radical. No continuity is assumed. -/
theorem isLocalHom_of_comp_C (ψ : R⟦X⟧ →+* S) [IsLocalHom (ψ.comp C)]
    (hX : ψ X ∈ Ring.jacobson S) : IsLocalHom ψ where
  map_nonunit g hg := by
    rw [eq_shift_mul_X_add_const g, map_add, map_mul, add_comm,
      TauCeti.Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_left _ _ hX)] at hg
    exact isUnit_iff_constantCoeff.mpr (isUnit_of_map_unit (ψ.comp C) _ hg)

end RingHom
