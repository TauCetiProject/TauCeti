/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Images of the maximal ideal of a local ring

A ring homomorphism from a commutative local ring to a nontrivial semiring sends no element of the
maximal ideal to `1` (`RingHom.map_ne_one_of_mem_maximalIdeal`). The homomorphism need not be local:
for a local domain `R` with fraction field `K`, no element of the maximal ideal becomes `1` in `K`.
-/

public section

open IsLocalRing

/-- A homomorphism from a commutative local ring to a nontrivial semiring sends no element of
the maximal ideal to `1`. -/
theorem RingHom.map_ne_one_of_mem_maximalIdeal {R S : Type*} [CommRing R] [IsLocalRing R]
    [Semiring S] [Nontrivial S] (f : R →+* S) {a : R} (ha : a ∈ maximalIdeal R) :
    f a ≠ 1 := fun h =>
  ((isUnit_one_sub_self_of_mem_nonunits a ((mem_maximalIdeal a).mp ha)).map f).ne_zero
    (by rw [sub_eq_add_neg, map_add, map_one, ← h, ← map_add, add_neg_cancel, map_zero])
