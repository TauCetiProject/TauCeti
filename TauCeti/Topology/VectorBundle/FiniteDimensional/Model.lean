/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Finite-dimensionality of the model fibre of a vector bundle

The fibres of a vector bundle with finite-dimensional model fibre are finite-dimensional
(`VectorBundle.finiteDimensional`). Conversely, the model fibre is finite-dimensional if one of the
fibres is (`VectorBundle.finiteDimensional_model`), so an isomorphism between a fibre of one vector
bundle and a fibre of another transfers finite-dimensionality between the model fibres
(`TauCeti.finiteDimensional_of_equiv_fiber`).
-/

public section

open Bundle

/-- The model fibre of a vector bundle is finite-dimensional if one of the fibres is. -/
protected theorem VectorBundle.finiteDimensional_model (R : Type*) {B : Type*} (F : Type*)
    (E : B → Type*) [NontriviallyNormedField R] [TopologicalSpace B]
    [TopologicalSpace (TotalSpace F E)] [NormedAddCommGroup F] [NormedSpace R F]
    [(x : B) → TopologicalSpace (E x)] [FiberBundle F E] [(x : B) → AddCommGroup (E x)]
    [(x : B) → Module R (E x)] [VectorBundle R F E] (b : B) [FiniteDimensional R (E b)] :
    FiniteDimensional R F :=
  (continuousLinearEquivAt R F E b).finiteDimensional

namespace TauCeti

variable {R B F F' : Type*} {E E' : B → Type*} [NontriviallyNormedField R] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace R F] [TopologicalSpace (TotalSpace F E)]
  [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
  [(x : B) → AddCommGroup (E x)] [(x : B) → Module R (E x)] [VectorBundle R F E]
  [NormedAddCommGroup F'] [NormedSpace R F'] [TopologicalSpace (TotalSpace F' E')]
  [(x : B) → TopologicalSpace (E' x)] [FiberBundle F' E']
  [(x : B) → AddCommGroup (E' x)] [(x : B) → Module R (E' x)] [VectorBundle R F' E']

include F F'

/-- If a fibre of a vector bundle with finite-dimensional model fibre is isomorphic to a fibre of
another vector bundle, then the model fibre of the latter is finite-dimensional. -/
theorem finiteDimensional_of_equiv_fiber [FiniteDimensional R F] {x : B} (e : E x ≃ₗ[R] E' x) :
    FiniteDimensional R F' :=
  have := VectorBundle.finiteDimensional R F E x
  have := e.finiteDimensional
  VectorBundle.finiteDimensional_model R F' E' x

end TauCeti
