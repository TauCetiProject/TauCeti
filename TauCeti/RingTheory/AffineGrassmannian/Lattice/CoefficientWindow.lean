/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.CoefficientWindow

/-!
# Boundary coefficients of symmetric Laurent windows

The intermediate window `[-N,N+1)` projects onto `[-N,N)` and includes into
`[-N-1,N+1)`. For the free coefficient module `Fin n → R`, the kernel of the
projection and the cokernel of the inclusion are each a copy of the coefficient module.
These are the boundary spaces in the bounded-lattice charts of the loop Grassmannian.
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

section FreeBoundary

variable (R : Type*) [Ring R]

/-- For the projection `[-N,N+1) → [-N,N)`, the kernel is a copy of `Rⁿ`.
The equivalence exhibits a basis with `n` elements even over the zero ring. -/
noncomputable def latticeQuotientProjectionKerFinEquiv (N n : ℕ) :
    LinearMap.ker (latticeQuotientProjection R (Fin n → R) (-(N : ℤ))
      (by omega : (N : ℤ) ≤ N + 1)) ≃ₗ[R] (Fin n → R) :=
  latticeQuotientProjectionKerSingleEquiv R (Fin n → R) (by omega : -(N : ℤ) ≤ N)

/-- The symmetric-window kernel comparison reads the coefficient of degree `N`. -/
@[simp]
theorem latticeQuotientProjectionKerFinEquiv_apply (N n : ℕ)
    (q : LinearMap.ker (latticeQuotientProjection R (Fin n → R) (-(N : ℤ))
      (by omega : (N : ℤ) ≤ N + 1))) :
    latticeQuotientProjectionKerFinEquiv R N n q =
      latticeQuotientEquiv R (Fin n → R) (-(N : ℤ)) (N + 1) q.val
        ⟨N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩ := by
  simp [latticeQuotientProjectionKerFinEquiv]

/-- The inverse symmetric-window kernel comparison inserts its top monomial. -/
@[simp]
theorem latticeQuotientProjectionKerFinEquiv_symm_coe (N n : ℕ) (v : Fin n → R) :
    ((latticeQuotientProjectionKerFinEquiv R N n).symm v :
      latticeQuotient R (Fin n → R) (-(N : ℤ)) (N + 1)) =
      Submodule.Quotient.mk ⟨_root_.HahnModule.of R (HahnSeries.single (N : ℤ) v),
        of_single_mem_lattice R (Fin n → R) (by omega : -(N : ℤ) ≤ N) v⟩ := by
  simp [latticeQuotientProjectionKerFinEquiv]

/-- For the inclusion `[-N,N+1) → [-N-1,N+1)`, the cokernel is a copy of `Rⁿ`. -/
noncomputable def latticeQuotientInclusionCokerFinEquiv (N n : ℕ) :
    (latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) (N + 1) ⧸
      LinearMap.range (latticeQuotientInclusion R (Fin n → R)
        (by omega : -((N : ℤ) + 1) ≤ -N) (N + 1))) ≃ₗ[R] (Fin n → R) := by
  exact latticeQuotientInclusionCokerSingleEquiv R (Fin n → R)
    (by omega : -((N : ℤ) + 1) + 1 = -N) (by omega : -(N : ℤ) ≤ N + 1)

/-- The symmetric-window cokernel comparison reads degree `-N-1` on representatives. -/
@[simp]
theorem latticeQuotientInclusionCokerFinEquiv_mk (N n : ℕ)
    (q : latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) (N + 1)) :
    latticeQuotientInclusionCokerFinEquiv R N n (Submodule.Quotient.mk q) =
      latticeQuotientEquiv R (Fin n → R) (-((N : ℤ) + 1)) (N + 1) q
        ⟨-((N : ℤ) + 1), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ := by
  simp [latticeQuotientInclusionCokerFinEquiv]

/-- The inverse symmetric-window cokernel comparison inserts its bottom monomial. -/
@[simp]
theorem latticeQuotientInclusionCokerFinEquiv_symm (N n : ℕ) (v : Fin n → R) :
    (latticeQuotientInclusionCokerFinEquiv R N n).symm v =
      Submodule.Quotient.mk (Submodule.Quotient.mk
        ⟨_root_.HahnModule.of R (HahnSeries.single (-((N : ℤ) + 1)) v),
          of_single_mem_lattice R (Fin n → R) le_rfl v⟩) := by
  apply (latticeQuotientInclusionCokerFinEquiv R N n).injective
  simp

end FreeBoundary

end TauCeti.AffineGrassmannian
