/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.Determinant

import TauCeti.LinearAlgebra.Determinant.IdSub

/-!
# Determinants of continuous linear maps read from linear maps and matrices

The determinant of a continuous linear endomorphism is that of its underlying linear map, so the
determinant identities for linear maps hold for continuous linear maps as well. This file records
two of them:

* `det (1 - f ∘L f) = det (1 - f) * det (1 + f)`, from the factorization
  `1 - f ∘L f = (1 - f) ∘L (1 + f)` (`LinearMap.det_one_sub_comp_self`);
* on `ι → R`, the determinant of `f` is the determinant of its matrix in the standard basis
  (`LinearMap.det_toMatrix'`), which turns statements about the determinants of continuous linear
  maps into statements about matrices.

## Main results

* `ContinuousLinearMap.det_one_sub_comp_self`: `det (1 - f ∘L f) = det (1 - f) * det (1 + f)`.
* `ContinuousLinearMap.det_toMatrix'`: the matrix of `f : (ι → R) →L[R] ι → R` has determinant
  `det f`.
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

/-- The matrix in the standard basis of a continuous linear endomorphism `f` of `ι → R` has
determinant `det f`. This is `LinearMap.det_toMatrix'` for the underlying linear map. -/
theorem det_toMatrix' {ι : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace R]
    (f : (ι → R) →L[R] ι → R) : (LinearMap.toMatrix' (f : (ι → R) →ₗ[R] ι → R)).det = f.det :=
  LinearMap.det_toMatrix' _

end ContinuousLinearMap
