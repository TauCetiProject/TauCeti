/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot

/-!
# The lift of a ring homomorphism to `AdjoinRoot f`, composed with the quotient map

Mathlib computes `AdjoinRoot.lift i a h` on the class of a polynomial (`AdjoinRoot.lift_mk`) and
its composite with `AdjoinRoot.of` (`AdjoinRoot.lift_comp_of`). This file adds its composite with
the quotient map `AdjoinRoot.mk f`, as an equality of ring homomorphisms.

## Main results

* `AdjoinRoot.lift_comp_mk`: the composite of `AdjoinRoot.lift i a h` with `AdjoinRoot.mk f` is
  evaluation at `a` through `i`.
-/

public section

open Polynomial

namespace AdjoinRoot

/-- The lift of `i` to `AdjoinRoot f` sending the root to `a`, composed with the quotient map
`R[X] → AdjoinRoot f`, is evaluation at `a` through `i`. -/
@[simp]
theorem lift_comp_mk {R S : Type*} [CommRing R] [CommRing S] {f : R[X]} {i : R →+* S} {a : S}
    (h : f.eval₂ i a = 0) : (lift i a h).comp (mk f) = eval₂RingHom i a :=
  RingHom.ext fun g ↦ lift_mk h g

end AdjoinRoot
