/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Basic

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
  classical
  let : Fintype X := Fintype.ofFinite X
  let b := MonoidAlgebra.basis X R
  have h_basis (x : X) : ofMulAction R G X g (b x) = b (g • x) := by
    simp only [b, MonoidAlgebra.basis_apply, ofMulAction_single]
  have h_diag (x : X) : LinearMap.toMatrix b b (ofMulAction R G X g) x x =
      if g • x = x then 1 else 0 := by
    rw [LinearMap.toMatrix_apply, h_basis, Module.Basis.repr_self, Finsupp.single_apply]
  rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
  simp only [Matrix.diag_apply, h_diag, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end Representation
