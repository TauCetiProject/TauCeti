/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.LinearPMap.ArrowCongr

/-!
# Density of the domain of a transported partial linear map

For a partial linear map `T : E →ₗ.[R] F`, a continuous linear equivalence `a : E ≃L[R] E'` and a
linear equivalence `c : F ≃ₗ[R] F'`, the domain of the transport `c T a⁻¹`
(`LinearPMap.arrowCongr`) is the image of the domain of `T` under the homeomorphism `a`, so it is
dense exactly when the domain of `T` is. Conjugation is the case `a = c`
(`LinearPMap.dense_conj_domain_iff`).

## Main results

* `LinearPMap.dense_arrowCongr_domain_iff`: the transport is densely defined exactly when `T` is.
-/

public section

namespace LinearPMap

variable {R E F E' F' : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [AddCommGroup E'] [Module R E'] [TopologicalSpace E']
  [AddCommGroup F'] [Module R F']

/-- The domain of the transport of `T` along a continuous linear equivalence `a` is dense exactly
when the domain of `T` is. -/
@[simp]
theorem dense_arrowCongr_domain_iff {T : E →ₗ.[R] F} (a : E ≃L[R] E') (c : F ≃ₗ[R] F') :
    Dense ((T.arrowCongr (a : E ≃ₗ[R] E') c).domain : Set E') ↔ Dense (T.domain : Set E) := by
  rw [arrowCongr_domain, Submodule.map_coe, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, ← ContinuousLinearEquiv.coe_toHomeomorph]
  exact a.toHomeomorph.isDenseEmbedding.dense_image

end LinearPMap
