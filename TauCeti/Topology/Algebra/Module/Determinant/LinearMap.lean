/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Determinant

import TauCeti.LinearAlgebra.Determinant.IdSub

/-!
# Determinants of continuous linear maps read from linear maps

The determinant of a continuous linear endomorphism is that of its underlying linear map, so the
determinant identities for linear maps hold for continuous linear maps as well. This file records
the factorization `det (1 - f ∘L f) = det (1 - f) * det (1 + f)`, from
`1 - f ∘L f = (1 - f) ∘L (1 + f)` (`LinearMap.det_one_sub_comp_self`), and, for an endomorphism
`f` of `n → R`, reads `det (1 ∓ f)` as the determinant of the matrix `1 ∓ LinearMap.toMatrix' f`.

## Main results

* `ContinuousLinearMap.det_one_sub_comp_self`: `det (1 - f ∘L f) = det (1 - f) * det (1 + f)`.
* `ContinuousLinearMap.det_one_sub_eq_det_toMatrix'`,
  `ContinuousLinearMap.det_one_add_eq_det_toMatrix'`: `det (1 ∓ f)` as a matrix determinant.
-/

public section

namespace ContinuousLinearMap

variable {R : Type*} [CommRing R]

/-- The determinant of `1 - f ∘L f` is `det (1 - f) * det (1 + f)`, by the factorization
`1 - f ∘L f = (1 - f) ∘L (1 + f)`. This is `LinearMap.det_one_sub_comp_self` for the underlying
linear map. -/
theorem det_one_sub_comp_self {M : Type*} [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module R M] (f : M →L[R] M) :
    (1 - f ∘L f).det = (1 - f).det * (1 + f).det := by
  rw [det, det, det, toLinearMap_sub, toLinearMap_sub, toLinearMap_add, toLinearMap_comp,
    toLinearMap_one]
  exact LinearMap.det_one_sub_comp_self (f : M →ₗ[R] M)

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace R] [IsTopologicalAddGroup R]

/-- The determinant of `1 - f`, for a continuous linear endomorphism `f` of `n → R`, is that of
the matrix `1 - LinearMap.toMatrix' f`. -/
theorem det_one_sub_eq_det_toMatrix' (f : (n → R) →L[R] n → R) :
    (1 - f).det = (1 - LinearMap.toMatrix' (f : (n → R) →ₗ[R] n → R)).det := by
  rw [det, ← LinearMap.det_toMatrix', toLinearMap_sub, toLinearMap_one, map_sub,
    LinearMap.toMatrix'_one]

/-- The determinant of `1 + f`, for a continuous linear endomorphism `f` of `n → R`, is that of
the matrix `1 + LinearMap.toMatrix' f`. -/
theorem det_one_add_eq_det_toMatrix' (f : (n → R) →L[R] n → R) :
    (1 + f).det = (1 + LinearMap.toMatrix' (f : (n → R) →ₗ[R] n → R)).det := by
  rw [det, ← LinearMap.det_toMatrix', toLinearMap_add, toLinearMap_one, map_add,
    LinearMap.toMatrix'_one]

end Matrix

end ContinuousLinearMap
