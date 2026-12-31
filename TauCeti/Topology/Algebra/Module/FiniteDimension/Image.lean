/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Sets of continuous linear maps read as sets of linear maps

On a finite-dimensional Hausdorff topological vector space `E` over a complete field, every linear
map `E → F` is continuous. So a set `U` of continuous linear maps and its image
`ContinuousLinearMap.toLinearMap '' U`, a set of linear maps, carry the same information:
`LinearMap.mem_image_toLinearMap_iff` says that `f` is in the image exactly when its continuous
version `LinearMap.toContinuousLinearMap f` is in `U`. For instance, this translates between sets in
the continuous dual and sets in the algebraic dual.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜 F] [ContinuousSMul 𝕜 F]

/-- A linear map is the underlying linear map of an element of a set `U` of continuous linear maps
exactly when its continuous version is in `U`. -/
theorem mem_image_toLinearMap_iff {f : E →ₗ[𝕜] F} {U : Set (E →L[𝕜] F)} :
    f ∈ ContinuousLinearMap.toLinearMap '' U ↔ f.toContinuousLinearMap ∈ U :=
  ⟨fun ⟨T, hT, h⟩ ↦ by rwa [← h, toContinuousLinearMap_coe],
    fun h ↦ ⟨_, h, coe_toContinuousLinearMap f⟩⟩

end LinearMap
