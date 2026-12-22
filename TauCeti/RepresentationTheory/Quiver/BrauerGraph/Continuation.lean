/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.BrauerGraph.Relations

/-!
# Unique continuation in the Brauer quiver

The type III relations force every surviving pair of arrows to follow the rotation.
Since rotation is a permutation this controls predecessors as well as successors.

## References

* S. Schroll, *Brauer graph algebras*, [arXiv:1612.00061v3](https://arxiv.org/abs/1612.00061v3),
  Definition 1.2 and Theorem 2.6.
-/

public section

namespace TauCeti.BrauerGraph

open PathAlgebra

variable {D : Type*} {G : BrauerGraph D} {k : Type*} [Ring k] [Finite D]

/-- A nonzero composite must follow the rotation, even when both arrows are loops. -/
theorem dart_eq_rotate_of_mul_notMem {i j l : G.Node} {a : i ⟶ j} {b : j ⟶ l}
    (h : ofArrow b * ofArrow a ∉ G.relationIdeal k) : b.dart = G.map.σ a.dart := by
  by_contra hn
  exact h (Relation.forbidden a b hn).mem

/-- An arrow admits at most one surviving continuation in either direction. -/
theorem hasUniqueContinuation (G : BrauerGraph D) (k : Type*) [Ring k] :
    HasUniqueContinuation (G.relationIdeal k) where
  successor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext (outgoing_injective j ?_)⟩
    exact (dart_eq_rotate_of_mul_notMem b.property).trans
      (dart_eq_rotate_of_mul_notMem c.property).symm
  predecessor := by
    intro i j a
    refine ⟨fun b c => Subtype.ext (incoming_injective i (G.map.σ.injective ?_))⟩
    exact (dart_eq_rotate_of_mul_notMem b.property).symm.trans
      (dart_eq_rotate_of_mul_notMem c.property)

end TauCeti.BrauerGraph
