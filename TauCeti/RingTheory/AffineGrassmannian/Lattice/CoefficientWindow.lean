/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.CoefficientWindow
import TauCeti.LinearAlgebra.Submodule.Correspondence
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Transition maps between symmetric Laurent windows

For the free coefficient module `Fin n → R`, the intermediate window `[-N,N+1)` projects
onto `[-N,N)` and includes into `[-N-1,N+1)`. This file names that projection, its
coefficient-linear section, and that inclusion, which connect the bounded-lattice charts of
the loop Grassmannian. The kernel of the projection and the cokernel of the inclusion are
each identified with `Fin n → R` by the general one-degree comparisons
`latticeQuotientProjectionKerSingleEquiv` and `latticeQuotientInclusionCokerSingleEquiv`.
The map `windowTransitionLowestCoeff` from `[-N-1,N+1)` onto `Fin n → R` reads the coefficient in
degree `-N-1`; its kernel is the image of the inclusion.

After extension of scalars to a commutative algebra `A`, a submodule `K` of the window `[-N,N)`
gives a submodule `K'` of the window `[-N-1,N+1)`, the image under the inclusion of the inverse
image of `K` under the projection. The coefficientwise lift of windows and the lowest coefficient
relate the quotients by `K` and `K'`: `K` is the inverse image of `K'`
(`TauCeti.AffineGrassmannian.comap_map_comap_baseChange_windowTransitionInclusion_comp_section`),
and the classes in the larger window without a term in degree `-N-1` are spanned by `K'` and the
lifts
(`TauCeti.AffineGrassmannian.ker_baseChange_windowTransitionLowestCoeff`).
-/

public section

namespace TauCeti.AffineGrassmannian

open TauCeti.HahnModule TensorProduct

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

/-- The map from the next symmetric window onto `R^n` that reads the coefficient in the lowest
degree `-N-1`. -/
noncomputable def windowTransitionLowestCoeff :
    latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1) →ₗ[R] (Fin n → R) :=
  (latticeQuotientInclusionCokerSingleEquiv R (Fin n → R)
      (by omega : -((N : ℤ) + 1) + 1 = -N) (by omega : -(N : ℤ) ≤ N + 1)).toLinearMap ∘ₗ
    (LinearMap.range (windowTransitionInclusion R n N)).mkQ

/-- `windowTransitionLowestCoeff` reads the coefficient in degree `-N-1`. -/
@[simp]
theorem windowTransitionLowestCoeff_apply
    (q : latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1)) :
    windowTransitionLowestCoeff R n N q = latticeQuotientEquiv R (Fin n → R) _ _ q
      ⟨-((N : ℤ) + 1), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ :=
  latticeQuotientInclusionCokerSingleEquiv_mk R (Fin n → R) _ _ q

/-- Every vector of `R^n` is the lowest coefficient of a class in the window. -/
theorem windowTransitionLowestCoeff_surjective :
    Function.Surjective (windowTransitionLowestCoeff R n N) :=
  (LinearEquiv.surjective _).comp (Submodule.mkQ_surjective _)

/-- The classes whose coefficient in degree `-N-1` vanishes are those of the middle plus top
degrees. -/
@[simp]
theorem ker_windowTransitionLowestCoeff :
    LinearMap.ker (windowTransitionLowestCoeff R n N) =
      LinearMap.range (windowTransitionInclusion R n N) := by
  rw [windowTransitionLowestCoeff, LinearEquiv.ker_comp, Submodule.ker_mkQ]

end CoefficientMaps

section BaseChange

/-! ### Submodules of consecutive windows

A submodule `K` of the scalar extension of the window `[-N,N)` gives the submodule of the scalar
extension of `[-N-1,N+1)` obtained by taking the inverse image under the upper projection and then
the image under the lower inclusion. The composite of the coefficient section and the lower
inclusion lifts classes coefficientwise from the smaller window to the larger one. -/

variable (R : Type*) [CommRing R] (n N : ℕ) (A : Type*) [CommRing A] [Algebra R A]

/-- After extension of scalars, the coefficient section is a right inverse of the window
projection. -/
@[simp]
theorem baseChange_windowTransitionProjection_comp_section :
    (windowTransitionProjection R n N).baseChange A ∘ₗ
      (windowTransitionSection R n N).baseChange A = .id := by
  rw [← LinearMap.baseChange_comp, windowTransitionProjection_comp_section,
    LinearMap.baseChange_id]

/-- A submodule `K` for the window `[-N,N)` is the inverse image, along the coefficientwise lift, of
the submodule which it gives for the window `[-N-1,N+1)`. -/
theorem comap_map_comap_baseChange_windowTransitionInclusion_comp_section
    (K : Submodule A (A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N)) :
    ((K.comap ((windowTransitionProjection R n N).baseChange A)).map
        ((windowTransitionInclusion R n N).baseChange A)).comap
      ((windowTransitionInclusion R n N ∘ₗ windowTransitionSection R n N).baseChange A) = K := by
  -- the splitting of the larger window gives a retraction of the lower inclusion
  have hi : (LinearMap.snd R _ _ ∘ₗ (latticeQuotientSplit R (Fin n → R)
      (by omega : -((N : ℤ) + 1) ≤ -N) (by omega : -(N : ℤ) ≤ N + 1)).toLinearMap) ∘ₗ
        windowTransitionInclusion R n N = .id := LinearMap.ext fun x ↦ by simp
  rw [LinearMap.baseChange_comp]
  exact K.comap_comp_map_comap (baseChange_windowTransitionProjection_comp_section R n N A)
    (LinearMap.baseChange_leftInverse hi).injective

/-- The kernel of the lowest coefficient on the window `[-N-1,N+1)` is spanned by the submodule
which `K` gives and by the coefficientwise lifts of the classes in the window `[-N,N)`. -/
theorem ker_baseChange_windowTransitionLowestCoeff
    (K : Submodule A (A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N)) :
    LinearMap.ker ((windowTransitionLowestCoeff R n N).baseChange A) =
      (K.comap ((windowTransitionProjection R n N).baseChange A)).map
          ((windowTransitionInclusion R n N).baseChange A) ⊔
        LinearMap.range
          ((windowTransitionInclusion R n N ∘ₗ windowTransitionSection R n N).baseChange A) := by
  rw [LinearMap.ker_baseChange_of_surjective A _ (windowTransitionLowestCoeff_surjective R n N),
    ker_windowTransitionLowestCoeff, ← LinearMap.range_baseChange, LinearMap.baseChange_comp,
    Submodule.map_comap_sup_range_comp (baseChange_windowTransitionProjection_comp_section R n N A)]

end BaseChange

end TauCeti.AffineGrassmannian
