/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.RingTheory.Ideal.Quotient.Submonoid
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Inverting submonoids modulo the Jacobson radical

`RingHom.isUnit_of_mem_addIdeal` extends a unit test on a submonoid to elements congruent
to its members modulo a two-sided ideal mapping into the Jacobson radical.
-/

public section

namespace RingHom

variable {R B : Type*} [Ring R] [Ring B] {S : Submonoid R} {I : Ideal R} [I.IsTwoSided]

/-- A map inverting `S` also inverts every element congruent to a member of `S` modulo
an ideal whose image lies in the Jacobson radical. -/
theorem isUnit_of_mem_addIdeal (f : R →+* B) (hI : I.map f ≤ Ring.jacobson B)
    (hS : ∀ s : S, IsUnit (f s)) (x : S.addIdeal I) : IsUnit (f x) := by
  obtain ⟨s, hs, hx⟩ := Submonoid.mem_addIdeal.mp x.property
  have hj := hI (Ideal.mem_map_of_mem f hx)
  rw [map_sub] at hj
  simpa only [add_sub_cancel] using
    (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson hj).mpr (hS ⟨s, hs⟩)

end RingHom
