/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Riesz's theorem for a compact neighbourhood of any point

A Hausdorff topological vector space over a complete nontrivially normed field is
finite-dimensional as soon as one of its points has a compact neighbourhood
(`IsCompact.finiteDimensional_of_mem_nhds`). Mathlib has this for a locally compact space
(`FiniteDimensional.of_locallyCompactSpace`) and, when the topology comes from a uniformity making
the space a uniform additive group, for a totally bounded neighbourhood of any point
(`FiniteDimensional.of_totallyBounded_nhds`). The version here needs only a topology on the space,
not a uniformity.
-/

public section

open Topology

/-- **Riesz's theorem**: a Hausdorff topological vector space over a complete nontrivially normed
field is finite-dimensional if some point has a compact neighbourhood. -/
theorem IsCompact.finiteDimensional_of_mem_nhds (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] {K : Set E} {x : E} (hK : IsCompact K)
    (hx : K ∈ 𝓝 x) : FiniteDimensional 𝕜 E :=
  have := hK.locallyCompactSpace_of_mem_nhds_of_addGroup hx
  .of_locallyCompactSpace 𝕜
