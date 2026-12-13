/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.CoefficientWindow

/-!
# Transition maps between symmetric Laurent windows

For the free coefficient module `Fin n → R`, the intermediate window `[-N,N+1)` projects
onto `[-N,N)` and includes into `[-N-1,N+1)`. This file names that projection, its
coefficient-linear section, and that inclusion, which connect the bounded-lattice charts of
the loop Grassmannian. The kernel of the projection and the cokernel of the inclusion are
each identified with `Fin n → R` by the general one-degree comparisons
`latticeQuotientProjectionKerSingleEquiv` and `latticeQuotientInclusionCokerSingleEquiv`.
-/

public section

namespace TauCeti.AffineGrassmannian

open TauCeti.HahnModule

section CoefficientMaps

variable (R : Type*) [Ring R] (n N : ℕ)

/-- The upper projection from the middle plus top degrees to the old window. -/
noncomputable abbrev windowTransitionProjection :
    latticeQuotient R (Fin n → R) (-(N : ℤ)) ((N : ℤ) + 1) →ₗ[R]
      latticeQuotient R (Fin n → R) (-(N : ℤ)) N :=
  latticeQuotientProjection R (Fin n → R) _ (by omega)

/-- The coefficient-linear section of the upper projection. It need not intertwine shifts. -/
noncomputable def windowTransitionSection :
    latticeQuotient R (Fin n → R) (-(N : ℤ)) N →ₗ[R]
      latticeQuotient R (Fin n → R) (-(N : ℤ)) ((N : ℤ) + 1) :=
  (latticeQuotientSplit R (Fin n → R)
    (by omega : -(N : ℤ) ≤ N) (by omega : (N : ℤ) ≤ N + 1)).symm.toLinearMap ∘ₗ
      LinearMap.inl R _ _

/-- The coefficient section is a right inverse of the window projection. -/
@[simp]
theorem windowTransitionProjection_comp_section :
    windowTransitionProjection R n N ∘ₗ windowTransitionSection R n N = LinearMap.id := by
  apply LinearMap.ext
  intro q
  simp only [windowTransitionSection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.inl_apply, LinearMap.id_apply, windowTransitionProjection]
  rw [← latticeQuotientSplit_fst R (Fin n → R) (by omega : -(N : ℤ) ≤ N),
    LinearEquiv.apply_symm_apply]

/-- The inclusion of the middle plus top degrees in the next symmetric window. -/
noncomputable abbrev windowTransitionInclusion :
    latticeQuotient R (Fin n → R) (-(N : ℤ)) ((N : ℤ) + 1) →ₗ[R]
      latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1) :=
  latticeQuotientInclusion R (Fin n → R) (by omega) _

end CoefficientMaps

end TauCeti.AffineGrassmannian
