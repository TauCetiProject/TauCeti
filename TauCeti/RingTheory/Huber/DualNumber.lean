/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Topology.Instances.TrivSqZeroExt
public import TauCeti.RingTheory.Huber.Uniform
import TauCeti.Algebra.DualNumber.Basic

/-!
# Nonuniformity of dual numbers

`not_isUniform_dualNumber` shows that the dual numbers over a nontrivial Hausdorff
topological ring with a pseudo-uniformizer are not uniform. A Hausdorff uniform topological
ring with a pseudo-uniformizer is reduced, but the dual numbers have a nonzero square-zero element.
-/

public section

namespace TauCeti.Huber

/-- The dual numbers over a nontrivial Hausdorff commutative topological ring
with a pseudo-uniformizer are not uniform for the product topology. -/
theorem not_isUniform_dualNumber {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T0Space R] [Nontrivial R] {ϖ : R} (hϖ : IsPseudoUniformizer ϖ) :
    ¬ IsUniform (DualNumber R) := by
  intro huniform
  have hϖ' : IsPseudoUniformizer (TrivSqZeroExt.inlHom R R ϖ) :=
    hϖ.map (φ := TrivSqZeroExt.inlHom R R) TrivSqZeroExt.continuous_inl
  exact DualNumber.not_isReduced (IsUniform.isReduced_of_isPseudoUniformizer hϖ')

end TauCeti.Huber
