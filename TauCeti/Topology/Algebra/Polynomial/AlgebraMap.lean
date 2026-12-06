/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra
public import TauCeti.Algebra.Polynomial.Eval.AlgebraMap
import Mathlib.Topology.Algebra.Polynomial

/-!
# Continuity of evaluation at a central scalar

For a topological `R`-algebra `S`, evaluating a fixed polynomial with coefficients in `S` at
`algebraMap R S t` depends continuously on `t`. This lets polynomial identities in a possibly
noncommutative algebra define continuous families indexed by central scalars.
-/

public section

namespace Polynomial

/-- Evaluation of a fixed polynomial at `algebraMap R S t` is continuous in `t`. -/
theorem continuous_evalAlgebraMapRingHom {R S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalSemiring S]
    [ContinuousSMul R S] (p : S[X]) :
    Continuous fun t : R ↦ evalAlgebraMapRingHom S t p := by
  simp only [evalAlgebraMapRingHom_apply]
  exact p.continuous.comp (continuous_algebraMap R S)

end Polynomial
