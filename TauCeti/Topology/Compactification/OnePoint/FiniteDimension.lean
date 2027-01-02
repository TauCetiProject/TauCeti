/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Compactification.OnePoint.Basic

/-!
# The one-point compactification of an infinite-dimensional space

By a theorem of Riesz, a Hausdorff topological vector space over a complete nontrivially normed
field is locally compact only if it is finite-dimensional. So the one-point compactification of an
infinite-dimensional topological vector space is not Hausdorff.

## Main declarations

* `OnePoint.not_t2Space_of_not_finiteDimensional`: the one-point compactification of an
  infinite-dimensional topological vector space over a complete nontrivially normed field is not
  Hausdorff.
-/

public section

/-- The one-point compactification of an infinite-dimensional topological vector space over a
complete nontrivially normed field is not Hausdorff. -/
theorem OnePoint.not_t2Space_of_not_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] (hE : ¬ FiniteDimensional 𝕜 E) : ¬ T2Space (OnePoint E) := fun h ↦
  have ⟨_, _⟩ := OnePoint.t2Space_iff.1 h
  hE (.of_locallyCompactSpace 𝕜)
