/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# Trivial representations

Mathlib's `Representation.IsTrivial` says that every element of the monoid acts by the identity.
This holds for every representation of a monoid with one element, for instance of the fundamental
group of a simply connected space.

## Main results

* `Representation.isTrivial_of_subsingleton`: a representation of a monoid with at most one element
  is trivial.
-/

public section

namespace Representation

variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- Every representation of a monoid with at most one element is trivial. -/
instance (priority := 100) isTrivial_of_subsingleton [Subsingleton G] (ρ : Representation k G V) :
    ρ.IsTrivial where
  out g := by rw [Subsingleton.elim g 1, map_one, Module.End.one_eq_id]

end Representation
