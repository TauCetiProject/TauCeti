/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Support
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Jacobson.Ring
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

Let `R` be an algebra over an algebraically closed field `k`. A maximal ideal `𝔪` of `R` that
contains the annihilator of a nonzero `s ∈ M` lies in the support of `M`, so `M ⧸ 𝔪 M` is nonzero.
If `R ⧸ 𝔪` is of finite type over `k`, then it is `k` by the Nullstellensatz, and a nonzero linear
form on `M ⧸ 𝔪 M` is a nonzero linear form on `M` on which `R` acts through a character `R → k`.

## Main results

* `Module.mem_support_iff_rank_quotient_smul_top_pos`: for a finite module `M`, `𝔭` lies in the
  support of `M` iff `M ⧸ 𝔭 M` has positive rank over `R ⧸ 𝔭`.
* `Module.mem_support_of_not_isTorsion`: over a domain, every prime lies in the support of a
  module that is not torsion.
* `Module.exists_algHom_linearMap_ne_zero`: a finite module over a commutative algebra over an
  algebraically closed field `k` has a nonzero linear form on which the algebra acts through a
  character that vanishes on the annihilator of a given nonzero `s`, if the quotient by this
  annihilator is of finite type over `k`.
* `LinearMap.exists_surjective_baseChange_away_of_residueField`: a map to a finite module which is
  surjective over the residue field of `𝔭` is surjective over some `R[1/f]` with `f ∉ 𝔭`.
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

/-- **Equivariant linear forms on a finite module.** Let `k` be an algebraically closed field, `R` a
commutative `k`-algebra and `M` a finite `R`-module. Let `s ∈ M` be nonzero, and suppose that the
quotient of `R` by the annihilator of `s` is of finite type over `k`. Then there are a `k`-algebra
homomorphism `χ : R → k` that vanishes on the annihilator of `s`, and a nonzero linear form `ℓ` on
`M` with `ℓ (r m) = χ r * ℓ m`. -/
theorem exists_algHom_linearMap_ne_zero {k : Type*} [Field k] [IsAlgClosed k] [Algebra k R]
    [Module k M] [IsScalarTower k R M] [Module.Finite R M] {s : M} (hs : s ≠ 0)
    [Algebra.FiniteType k (R ⧸ Ideal.torsionOf R M s)] :
    ∃ χ : R →ₐ[k] k, (∀ r : R, r • s = 0 → χ r = 0) ∧
      ∃ ℓ : M →ₗ[k] k, ℓ ≠ 0 ∧ ∀ (r : R) (m : M), ℓ (r • m) = χ r * ℓ m := by
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ <|
    (Ideal.torsionOf_eq_top_iff (R := R) s).not.2 hs
  have : Algebra.FiniteType k (R ⧸ 𝔪) :=
    .of_surjective (Ideal.Quotient.factorₐ k hle) (Ideal.Quotient.factor_surjective hle)
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Finite k (R ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ 𝔪)
  let e : k ≃ₐ[k] R ⧸ 𝔪 := .ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let χ : R →ₐ[k] k := (e.symm : (R ⧸ 𝔪) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k 𝔪)
  have hχ (r : R) : r - algebraMap k R (χ r) ∈ 𝔪 := by
    rw [← Ideal.Quotient.eq]
    exact (e.apply_symm_apply (Ideal.Quotient.mk 𝔪 r)).symm
  -- By Nakayama's lemma `M ⧸ 𝔪 M` is nonzero, as `𝔪` contains the annihilator of `s`.
  have hsupp : (⟨𝔪, h𝔪.isPrime⟩ : PrimeSpectrum R) ∈ support R M :=
    mem_support_iff'.2 ⟨s, fun r hr h ↦ hr (hle h)⟩
  obtain ⟨y, hy⟩ := (rank_pos_iff_exists_ne_zero.1
    ((mem_support_iff_rank_quotient_smul_top_pos _).1 hsupp))
  obtain ⟨f, hf⟩ := Projective.exists_dual_ne_zero k hy
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
  refine ⟨χ, fun r hr ↦ ?_, f ∘ₗ (Submodule.mkQ _).restrictScalars k,
    fun h ↦ hf (LinearMap.congr_fun h m), fun r m ↦ ?_⟩
  · simp [χ, Ideal.Quotient.eq_zero_iff_mem.2 (hle hr)]
  · have h : (Submodule.mkQ (𝔪 • (⊤ : Submodule R M))) (r • m) =
        χ r • (Submodule.mkQ (𝔪 • (⊤ : Submodule R M))) m := by
      rw [← algebraMap_smul R (χ r), ← map_smul, ← sub_eq_zero, ← map_sub, ← sub_smul,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (hχ r) trivial
    simp [h]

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
