/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Functions vanishing at infinity on an infinite-dimensional space

A continuous function on a Hausdorff topological vector space `E` that tends to zero along the
cocompact filter is zero unless `E` is finite-dimensional
(`Filter.Tendsto.eq_zero_or_finiteDimensional`). Mathlib has the case of compact support,
`HasCompactSupport.eq_zero_or_finiteDimensional`.
-/

public section

open Filter Topology

/-- If a continuous function tends to zero along the cocompact filter, then either the function is
zero or the space is finite-dimensional. -/
theorem Filter.Tendsto.eq_zero_or_finiteDimensional (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] {X : Type*} [TopologicalSpace X]
    [Zero X] [T2Space X] {f : E → X} (hf : Tendsto f (cocompact E) (𝓝 0)) (hfc : Continuous f) :
    f = 0 ∨ FiniteDimensional 𝕜 E := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  -- Near `x` the values of `f` stay away from `0`, so a neighbourhood of `x` lies in a compact set.
  obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds hx
  obtain ⟨K, hK, hKV⟩ := mem_cocompact.1 (hf hV)
  have hKx : K ∈ 𝓝 x := mem_of_superset (hfc.continuousAt hU) fun y hy ↦
    by_contra fun hyK ↦ hUV.notMem_of_mem_left hy (hKV hyK)
  have := hK.locallyCompactSpace_of_mem_nhds_of_addGroup hKx
  exact .of_locallyCompactSpace 𝕜
