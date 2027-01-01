/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The dimension of a space of continuous linear maps

Every linear map out of a finite-dimensional Hausdorff topological vector space `E` over a complete
nontrivially normed field `𝕜` is continuous. Hence the continuous `𝕜`-linear maps from `E` to `F`
have the same dimension as the linear ones, also over a second division ring `𝕜'` whose action on
`F` commutes with that of `𝕜`. For instance this computes the real dimension of a space of
complex-linear maps.

## Main results

* `ContinuousLinearMap.finrank_eq_mul`: the dimension of `E →L[𝕜] F` over `𝕜'` is
  `finrank 𝕜 E * finrank 𝕜' F`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [DivisionRing 𝕜']
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
  [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
  [ContinuousSMul 𝕜 F] [Module 𝕜' F] [SMulCommClass 𝕜 𝕜' F] [ContinuousConstSMul 𝕜' F]

/-- The space of continuous `𝕜`-linear maps from a finite-dimensional Hausdorff space `E` to a
space `F` with a second, commuting scalar action of a division ring `𝕜'` has dimension
`finrank 𝕜 E * finrank 𝕜' F` over `𝕜'`. It is the continuous companion of
`Module.finrank_linearMap`. -/
theorem finrank_eq_mul :
    Module.finrank 𝕜' (E →L[𝕜] F) = Module.finrank 𝕜 E * Module.finrank 𝕜' F := by
  rw [← Module.finrank_linearMap 𝕜 𝕜' E F]
  exact (LinearEquiv.ofBijective (coeLM 𝕜' : (E →L[𝕜] F) →ₗ[𝕜'] E →ₗ[𝕜] F)
    ⟨coe_injective, fun f ↦ ⟨f.toContinuousLinearMap, rfl⟩⟩).finrank_eq

end ContinuousLinearMap
