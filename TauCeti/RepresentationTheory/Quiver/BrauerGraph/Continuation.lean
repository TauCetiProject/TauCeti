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

variable {D : Type*} (G : BrauerGraph D) (k : Type*) [Ring k] [Finite D]

/-- The bisection is compatible with the relation ideal. A product of composable arrows
whose signs disagree at the intermediate vertex belongs to the ideal. -/
theorem compatible_bisection : G.bisection.Compatible (G.relationIdeal k) := by
  rw [Bisection.compatible_def]
  intro i j l a b hne
  apply Relation.mem
  apply Relation.forbidden a b
  intro h
  apply hne
  rw [Bool.eq_iff_iff, bisection_sourceSign, bisection_targetSign, h]

/-- An arrow admits at most one surviving continuation in either direction. -/
theorem hasUniqueContinuation : HasUniqueContinuation (G.relationIdeal k) :=
  (G.compatible_bisection k).hasUniqueContinuation

end TauCeti.BrauerGraph
