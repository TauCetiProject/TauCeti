/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Support
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-!
# The support of a finite module and the rank of its reductions

Let `M` be a finite module over a commutative ring `R` and `𝔭` a prime ideal of `R`. The reduction
`M ⧸ 𝔭 M` is a module over the domain `R ⧸ 𝔭`. By Nakayama's lemma `𝔭` lies in the support of
`M ⧸ 𝔭 M` exactly when it lies in the support of `M` (`Module.support_quotient`), and an element of
`M ⧸ 𝔭 M` survives localization at `𝔭` exactly when no nonzero scalar of `R ⧸ 𝔭` kills it. Hence
`𝔭` lies in the support of `M` exactly when `M ⧸ 𝔭 M` has positive rank over `R ⧸ 𝔭`.

Over a domain, a module that is not torsion has a vector killed by no nonzero scalar, so its
support is the whole prime spectrum.

The cokernel of a linear map `f` to a finite module is finite, so if `f` is surjective over the
residue field of `𝔭`, then `𝔭` does not lie in the support of the cokernel, and `f` is surjective
over a basic open neighbourhood of `𝔭`.

## Main results

* `Module.mem_support_iff_rank_quotient_smul_top_pos`: for a finite module `M`, `𝔭` lies in the
  support of `M` iff `M ⧸ 𝔭 M` has positive rank over `R ⧸ 𝔭`.
* `Module.mem_support_of_not_isTorsion`: over a domain, every prime lies in the support of a
  module that is not torsion.
* `LinearMap.exists_surjective_baseChange_away_of_residueField`: a map to a finite module which is
  surjective over the residue field of `𝔭` is surjective over some `R[1/f]` with `f ∉ 𝔭`.
* `LinearMap.surjective_of_surjective_baseChange_residueField`: over a local ring, a map to a finite
  module which is surjective over the residue field is surjective.
-/

public section

open TensorProduct

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A prime `𝔭` lies in the support of a finite module `M` exactly when the reduction `M ⧸ 𝔭 M`
has positive rank over `R ⧸ 𝔭`. -/
theorem mem_support_iff_rank_quotient_smul_top_pos [Module.Finite R M] (𝔭 : PrimeSpectrum R) :
    𝔭 ∈ support R M ↔
      0 < Module.rank (R ⧸ 𝔭.asIdeal) (M ⧸ 𝔭.asIdeal • (⊤ : Submodule R M)) := by
  have h𝔭 : 𝔭 ∈ support R M ↔ 𝔭 ∈ support R (M ⧸ 𝔭.asIdeal • (⊤ : Submodule R M)) := by
    simp [support_quotient]
  rw [h𝔭, mem_support_iff', pos_iff_ne_zero, Ne, rank_eq_zero_iff]
  push Not
  -- A scalar of `R ⧸ 𝔭` is nonzero exactly when its representatives lie outside `𝔭`.
  refine exists_congr fun m ↦ ⟨fun h a ha ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact h r (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem] at ha)
  · exact h (Ideal.Quotient.mk _ r) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])

/-- Over a domain, every prime lies in the support of a module that is not torsion. -/
theorem mem_support_of_not_isTorsion [IsDomain R] (hM : ¬ Module.IsTorsion R M)
    (𝔭 : PrimeSpectrum R) : 𝔭 ∈ support R M := by
  simp only [Module.IsTorsion, not_forall, not_exists] at hM
  obtain ⟨m, hm⟩ := hM
  refine mem_support_iff'.mpr ⟨m, fun r hr hrm ↦ hm ⟨r, mem_nonZeroDivisors_of_ne_zero ?_⟩ hrm⟩
  rintro rfl
  exact hr 𝔭.asIdeal.zero_mem

end Module

/-- **Surjectivity spreads out from a fibre.** A linear map to a finite module which is surjective
over the residue field of a prime `𝔭` is surjective over a basic open neighbourhood of `𝔭`. -/
theorem LinearMap.exists_surjective_baseChange_away_of_residueField {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (u : M →ₗ[R] N) (𝔭 : Ideal R) [𝔭.IsPrime]
    (hu : Function.Surjective (u.baseChange 𝔭.ResidueField)) :
    ∃ f ∉ 𝔭, Function.Surjective (u.baseChange (Localization.Away f)) := by
  have h : Subsingleton (𝔭.ResidueField ⊗[R] (N ⧸ range u)) :=
    (Submodule.baseChange_eq_top_iff_subsingleton _ _).1 <| by
      rw [← range_baseChange, range_eq_top.2 hu]
  obtain ⟨f, hf, hfN⟩ := Module.exists_algebraMap_ne_zero_and_smul_eq_zero h
  refine ⟨f, Ideal.algebraMap_residueField_eq_zero.not.1 hf,
    baseChange_surjective_of_isTorsion'_coker (S := .powers f) u ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow n
  · exact fun {x} ↦ ⟨⟨f, Submonoid.mem_powers f⟩, hfN x⟩

/-- **Surjectivity over a local ring is detected on the residue field.** A linear map to a finite
module over a local ring which is surjective over the residue field is surjective. -/
theorem LinearMap.surjective_of_surjective_baseChange_residueField {R M N : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (u : M →ₗ[R] N) (hu : Function.Surjective (u.baseChange (IsLocalRing.ResidueField R))) :
    Function.Surjective u := by
  rw [← range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    ← IsLocalRing.subsingleton_tensorProduct (R := R),
    ← Submodule.baseChange_eq_top_iff_subsingleton, ← range_baseChange, range_eq_top.2 hu]
