/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Locally compact topological vector spaces are second countable

A locally compact topological vector space over a complete nontrivially normed field is second
countable. The space need not be Hausdorff: its Hausdorff quotient is locally compact, hence
finite-dimensional by Riesz's theorem, and the topology of the space is induced from the quotient.
If the quotient is not trivial, the field is itself locally compact, hence proper and second
countable.

## Main results

* `SecondCountableTopology.of_locallyCompact_module`: a locally compact topological vector space
  over a complete nontrivially normed field is second countable.
-/

public section

/-- A locally compact topological vector space over a complete nontrivially normed field is
second countable. This is not an instance because `𝕜` cannot be inferred. -/
theorem SecondCountableTopology.of_locallyCompact_module (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [Module 𝕜 E] [ContinuousSMul 𝕜 E] [WeaklyLocallyCompactSpace E] :
    SecondCountableTopology E := by
  have : ContinuousNeg E := ContinuousNeg.of_continuousConstSMul 𝕜 E
  have : IsTopologicalAddGroup E := {}
  have : LocallyCompactSpace (SeparationQuotient E) :=
    SeparationQuotient.isOpenQuotientMap_mk.locallyCompactSpace
  have : FiniteDimensional 𝕜 (SeparationQuotient E) := .of_locallyCompactSpace 𝕜
  have : SecondCountableTopology (SeparationQuotient E) := by
    rcases subsingleton_or_nontrivial (SeparationQuotient E) with h | h
    · infer_instance
    have : ProperSpace 𝕜 := .of_locallyCompact_module 𝕜 (SeparationQuotient E)
    exact (Module.finBasis 𝕜
      (SeparationQuotient E)).equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  exact SeparationQuotient.isInducing_mk.secondCountableTopology
