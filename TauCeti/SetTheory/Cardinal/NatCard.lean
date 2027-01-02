/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Parity of and multiplication by a cardinality

A fact for parity counts by `Nat.card`, as in the counts of boundary points of one-dimensional
moduli spaces, and the fact that multiplication by the cardinality of a finite nonempty type does
not decrease a nonnegative element of an ordered semiring.

## Main results

* `TauCeti.imp_even_natCard_iff`: that the cardinality is even only has to be checked under a
  condition which holds whenever there is an element.
* `TauCeti.le_natCard_mul`: `r ≤ Nat.card α * r` for `0 ≤ r` and a finite nonempty type `α`.
-/

public section

namespace TauCeti

/-- If a proposition `P` holds whenever `α` is nonempty, then the cardinality of `α` is even as soon
as it is even under the assumption `P`, since the empty type has an even number of elements. -/
theorem imp_even_natCard_iff {α : Type*} {P : Prop} (h : Nonempty α → P) :
    (P → Even (Nat.card α)) ↔ Even (Nat.card α) := by
  refine ⟨fun hP ↦ ?_, fun hα _ ↦ hα⟩
  cases isEmpty_or_nonempty α
  · simp
  · exact hP (h ‹_›)

/-- Multiplication by the cardinality of a finite nonempty type does not decrease a nonnegative
element. -/
theorem le_natCard_mul {α R : Type*} [Finite α] [Nonempty α] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {r : R} (hr : 0 ≤ r) : r ≤ Nat.card α * r :=
  le_mul_of_one_le_left hr (by simpa using Nat.mono_cast (α := R) (Nat.card_pos (α := α)))

end TauCeti
