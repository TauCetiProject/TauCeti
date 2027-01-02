/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The parity of a cardinality

A fact for parity counts by `Nat.card`, as in the counts of boundary points of one-dimensional
moduli spaces.

## Main results

* `TauCeti.imp_even_natCard_iff`: that the cardinality is even only has to be checked under a
  condition which holds whenever there is an element.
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

end TauCeti
