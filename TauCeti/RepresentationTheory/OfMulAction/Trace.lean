/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Traces of permutation representations

`Representation.trace_ofMulAction` computes the trace of the linearization of a finite action.
This generalizes `TauCeti.char_ofMulAction`: over a commutative semiring, each acting element has
trace equal to its fixed-point count cast into the coefficient semiring.
-/

public section

namespace Representation

/-- The trace of `g` on the permutation module `R[X]` is the number of points fixed by `g`,
cast into the commutative coefficient semiring `R`. -/
@[simp]
theorem trace_ofMulAction (R : Type*) [CommSemiring R] {G X : Type*} [Monoid G]
    [MulAction G X] [Finite X] (g : G) :
    LinearMap.trace R _ (ofMulAction R G X g) = (Nat.card {x : X // g • x = x} : R) := by
  apply LinearMap.trace_eq_natCard_of_apply_basis_eq (MonoidAlgebra.basis X R)
  intro x
  simp only [MonoidAlgebra.basis_apply, ofMulAction_single]

end Representation
