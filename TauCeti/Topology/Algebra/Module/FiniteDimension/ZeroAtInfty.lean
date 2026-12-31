/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Functions vanishing at infinity on an infinite-dimensional space

Let `E` be a Hausdorff topological vector space over a complete nontrivially normed field. A
continuous function from `E` to a Hausdorff space that tends to zero along the cocompact filter is
zero unless `E` is finite-dimensional (`Filter.Tendsto.eq_zero_or_finiteDimensional`). Mathlib has
the case of compact support, `HasCompactSupport.eq_zero_or_finiteDimensional`.
-/

public section

open Filter Topology

/-- Let `E` be a Hausdorff topological vector space over a complete nontrivially normed field. If a
continuous function from `E` to a Hausdorff space tends to zero along the cocompact filter, then
either the function is zero or `E` is finite-dimensional. -/
theorem Filter.Tendsto.eq_zero_or_finiteDimensional (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] {X : Type*} [TopologicalSpace X]
    [Zero X] [T2Space X] {f : E → X} (hf : Tendsto f (cocompact E) (𝓝 0)) (hfc : Continuous f) :
    f = 0 ∨ FiniteDimensional 𝕜 E := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  obtain ⟨K, hK, hKx⟩ := ZeroAtInftyContinuousMap.exists_isCompact_mem_nhds_of_apply_ne_zero
    (f := ⟨⟨f, hfc⟩, hf⟩) hx
  have := hK.locallyCompactSpace_of_mem_nhds_of_addGroup hKx
  exact .of_locallyCompactSpace 𝕜
