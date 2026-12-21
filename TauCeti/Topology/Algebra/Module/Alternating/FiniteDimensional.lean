/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Continuous alternating maps between finite-dimensional spaces

Continuous alternating maps from a finite-dimensional space to a finite-dimensional space, over
a field, form a finite-dimensional space: forgetting continuity and the alternating property
embeds them linearly in the multilinear maps, which are finite-dimensional
(`Module.Finite.multilinearMap`). For instance, the bundle of `k`-forms of a finite-dimensional
manifold has a finite-dimensional model fibre.
-/

public section

namespace ContinuousAlternatingMap

variable {𝕜 E F ι : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul 𝕜 F] [Finite ι]

/-- Continuous alternating maps between finite-dimensional spaces form a finite-dimensional
space. -/
instance [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] :
    FiniteDimensional 𝕜 (E [⋀^ι]→L[𝕜] F) :=
  Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear.comp
    toContinuousMultilinearMapLinear)
    (ContinuousMultilinearMap.toMultilinearMap_injective.comp toContinuousMultilinearMap_injective)

end ContinuousAlternatingMap
