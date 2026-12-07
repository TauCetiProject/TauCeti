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
`1 - f ∘L f = (1 - f) ∘L (1 + f)` (`LinearMap.det_one_sub_comp_self`).

## Main results

* `ContinuousLinearMap.det_one_sub_comp_self`: `det (1 - f ∘L f) = det (1 - f) * det (1 + f)`.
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

/-- The determinant of `1 - f` divides that of `1 - f ^ n`, since `1 - f` divides `1 - f ^ n`
(`one_sub_dvd_one_sub_pow`). In particular `1 - f` is nondegenerate when `1 - f ^ n` is. -/
theorem det_one_sub_dvd_det_one_sub_pow {M : Type*} [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module R M] (f : M →L[R] M) (n : ℕ) :
    (1 - f).det ∣ (1 - f ^ n).det := by
  obtain ⟨g, hg⟩ := one_sub_dvd_one_sub_pow f n
  exact ⟨g.det, by rw [hg, det, toLinearMap_mul, map_mul]⟩

end ContinuousLinearMap
