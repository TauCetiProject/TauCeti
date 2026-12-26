/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.WedgeLeft
public import TauCeti.RingTheory.KoszulComplex.ChangeOfRings
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Setting a coordinate and its Koszul generator to zero

A ring endomorphism setting one equation to zero and fixing the others lifts to a
semilinear chain endomorphism by killing the corresponding generator. Its action on
exterior basis elements is diagonal, even though its action on scalars need not be trivial.
-/

public section

noncomputable section

namespace TauCeti.koszulComplex

/-- A substitution setting the equation indexed by `i` to zero. -/
structure CoordinateProjection {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (φ : Module.Dual R M) (i : ι) where
  /-- Substitution on coefficients. -/
  subst : R →+* R
  /-- The selected equation vanishes after substitution. -/
  subst_self : subst (φ (b i)) = 0
  /-- All other equations are unchanged. -/
  subst_of_ne : ∀ j, j ≠ i → subst (φ (b j)) = φ (b j)

namespace CoordinateProjection

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {b : Module.Basis ι R M} {φ : Module.Dual R M} {i : ι} (p : CoordinateProjection b φ i)

/-- The semilinear substitution on the module of generators. -/
def onGenerators : M →ₛₗ[p.subst] M := by
  classical
  exact (b.semilinearMapEquivFun R p.subst).symm fun j ↦ if j = i then 0 else b j

@[simp] theorem onGenerators_self : p.onGenerators (b i) = 0 := by
  simp [onGenerators]

theorem onGenerators_of_ne {j : ι} (h : j ≠ i) : p.onGenerators (b j) = b j := by
  simp [onGenerators, h]

theorem apply_onGenerators (x : M) : φ (p.onGenerators x) = p.subst (φ x) := by
  have h : φ ∘ₛₗ p.onGenerators = p.subst.toSemilinearMap ∘ₛₗ φ := by
    apply b.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [p.subst_self]
    · simp [p.onGenerators_of_ne hj, p.subst_of_ne j hj]
  exact LinearMap.congr_fun h x

/-- The induced substitution in each exterior degree. -/
def project (n : ℕ) : ⋀[R]^n M →ₛₗ[p.subst] ⋀[R]^n M :=
  exteriorPower.semilinearMap n p.onGenerators

/-- Projection on a decomposable product acts on each factor. -/
@[simp] theorem project_ιMulti (n : ℕ) (v : Fin n → M) :
    p.project n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti R n (p.onGenerators ∘ v) := by
  rw [project, exteriorPower.semilinearMap_ιMulti]

/-- Setting one coordinate and its generator to zero commutes with the differential. -/
theorem koszulDifferential_project (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    koszulDifferential φ n (p.project (n + 1) x) =
      p.project n (koszulDifferential φ n x) :=
  koszulDifferential_semilinearMap p.onGenerators p.apply_onGenerators n x

@[simp] theorem zeroEquiv_project (x : ⋀[R]^0 M) :
    exteriorPower.zeroEquiv R M (p.project 0 x) =
      p.subst (exteriorPower.zeroEquiv R M x) := by
  rw [project, exteriorPower.zeroEquiv_semilinearMap]

section Basis

variable [LinearOrder ι] {n : ℕ} {s : Set.powersetCard ι n}

theorem project_basis_of_mem (h : i ∈ s.val) :
    p.project n (b.exteriorPower n s) = 0 := by
  obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr h
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, project_ιMulti]
  exact (exteriorPower.ιMulti R n).map_coord_zero j (by simp [hj])

theorem project_basis_of_notMem (h : i ∉ s.val) :
    p.project n (b.exteriorPower n s) = b.exteriorPower n s := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, project_ιMulti]
  congr 1
  funext j
  apply p.onGenerators_of_ne
  exact fun he ↦ h ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mp ⟨j, he⟩)

theorem wedgeLeft_project_basis (s : Set.powersetCard ι n) :
    ExteriorAlgebra.wedgeLeft (b i) n (p.project n (b.exteriorPower n s)) =
      ExteriorAlgebra.wedgeLeft (b i) n (b.exteriorPower n s) := by
  by_cases h : i ∈ s.val
  · rw [p.project_basis_of_mem h, map_zero, ExteriorAlgebra.wedgeLeft_exteriorPower_basis_of_mem h]
  · rw [p.project_basis_of_notMem h]

/-- For a single term only the change in its scalar coefficient survives wedging. -/
theorem wedgeLeft_sub_project_smul_basis (s : Set.powersetCard ι n) (r : R) :
    ExteriorAlgebra.wedgeLeft (b i) n (r • b.exteriorPower n s -
      p.project n (r • b.exteriorPower n s)) =
    (r - p.subst r) • ExteriorAlgebra.wedgeLeft (b i) n (b.exteriorPower n s) := by
  rw [map_smulₛₗ, map_sub, map_smul, map_smul, p.wedgeLeft_project_basis]
  exact (sub_smul _ _ _).symm

end Basis

end CoordinateProjection

end TauCeti.koszulComplex
