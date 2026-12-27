/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.Divisor
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.Grassmannian.Dual
public import TauCeti.RingTheory.Grassmannian.SMulTop
import TauCeti.LinearAlgebra.Dual.Rank
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Grassmannian.BaseChange
import TauCeti.RingTheory.Ideal.Colon

/-!
# Elementary modifications from Grassmannian points

Given a surjection of `R`-algebras `B → A` cutting out a Cartier divisor and a Grassmannian
point over `A`, take the kernel of the composite from `B ⊗[R] M` to the given quotient.
This is a finite projective lattice if `M` is finite projective. Its image under reduction
recovers the point's submodule, so the construction reflects incidence conditions.

For a perfect pairing, two orthogonal points of complementary ranks give modified
lattices in perfect duality with values in the ideal of the divisor. This is the linear
algebra of the kernel construction of Scholze and Weinstein, *Berkeley Lectures on p-adic
Geometry*, Proposition 21.6.9.
-/

public section

universe w

open TensorProduct

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra B A]
  [IsScalarTower R B A] {k l : ℕ}

variable (B) in
/-- The kernel of reduction followed by the quotient classified by `N`. -/
noncomputable def modification (N : G(k, A ⊗[R] M; A)) : Submodule B (B ⊗[R] M) :=
  LinearMap.ker ((N.toSubmodule.mkQ.restrictScalars B).comp
    (AlgebraTensorModule.rTensor R M (Algebra.linearMap B A)))

variable (N : G(k, A ⊗[R] M; A))

/-- Express the modification as the kernel of the composite to the given quotient. -/
theorem modification_def :
    N.modification B = LinearMap.ker ((N.toSubmodule.mkQ.restrictScalars B).comp
      (AlgebraTensorModule.rTensor R M (Algebra.linearMap B A))) := (rfl)

/-- The modification is the preimage of the submodule on the divisor. -/
theorem modification_eq_comap :
    N.modification B = (N.toSubmodule.restrictScalars B).comap
      (AlgebraTensorModule.rTensor R M (Algebra.linearMap B A)) := by
  rw [modification_def, LinearMap.ker_comp, LinearMap.ker_restrictScalars, Submodule.ker_mkQ]

/-- Membership in the modified lattice is tested by reduction. -/
@[simp]
theorem mem_modification_iff {x : B ⊗[R] M} :
    x ∈ N.modification B ↔ (IsScalarTower.toAlgHom R B A).toLinearMap.rTensor M x ∈
      N.toSubmodule := by
  rw [modification_eq_comap, Submodule.mem_comap, Submodule.restrictScalars_mem,
    AlgebraTensorModule.rTensor_linearMap_apply]

/-- The modification contains the original module twisted by the ideal of the divisor. -/
theorem smul_top_le_modification :
    RingHom.ker (algebraMap B A) • (⊤ : Submodule B (B ⊗[R] M)) ≤ N.modification B := by
  refine Submodule.smul_le.mpr fun a ha x _ ↦ ?_
  rw [mem_modification_iff, AlgHom.rTensor_toLinearMap_apply_smul,
    IsScalarTower.coe_toAlgHom', RingHom.mem_ker.mp ha, zero_smul]
  exact Submodule.zero_mem _

section Incidence

variable {M' : Type*} [AddCommGroup M'] [Module R M'] (P : G(l, A ⊗[R] M'; A))

/-- A map preserving the submodules on the divisor preserves the modified lattices. -/
theorem map_modification_le (f : M →ₗ[R] M')
    (hf : N.toSubmodule.map (f.baseChange A) ≤ P.toSubmodule) :
    (N.modification B).map (f.baseChange B) ≤ P.modification B := by
  rw [Submodule.map_le_iff_le_comap] at hf ⊢
  intro x hx
  rw [Submodule.mem_comap, mem_modification_iff, LinearMap.rTensor_baseChange]
  exact hf (N.mem_modification_iff.mp hx)

/-- Incidence of two modifications under a linear map can be tested on the divisor. -/
theorem map_modification_le_iff (h : Function.Surjective (algebraMap B A))
    (f : M →ₗ[R] M') :
    (N.modification B).map (f.baseChange B) ≤ P.modification B ↔
      N.toSubmodule.map (f.baseChange A) ≤ P.toSubmodule := by
  refine ⟨fun H ↦ ?_, map_modification_le N P f⟩
  rw [Submodule.map_le_iff_le_comap] at H ⊢
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective M
    (g := (IsScalarTower.toAlgHom R B A).toLinearMap) h x
  simpa only [Submodule.mem_comap, mem_modification_iff, LinearMap.rTensor_baseChange] using
    H (N.mem_modification_iff.mpr hx)

end Incidence

/-- The modified lattice determines the Grassmannian point. -/
theorem modification_injective (h : Function.Surjective (algebraMap B A)) :
    Function.Injective (modification (R := R) (M := M) (k := k) (A := A) B) := by
  intro N P e
  ext x
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective M
    (g := (IsScalarTower.toAlgHom R B A).toLinearMap) h x
  rw [← mem_modification_iff, e, mem_modification_iff]

section Quotient

variable {A B : Type w} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra B A]
  [IsScalarTower R B A] (N : G(k, A ⊗[R] M; A))

/-- In a commutative square with `B → A` surjective and the kernel ideal extending to
the new kernel ideal, the modification after base change is spanned by the image of
the original modification. -/
theorem modification_map {A' B' : Type w} [CommRing A'] [CommRing B']
    [Algebra R A'] [Algebra R B'] [Algebra B' A'] [IsScalarTower R B' A']
    {f : A →ₐ[R] A'} {φ : B →ₐ[R] B'}
    (hsq : (IsScalarTower.toAlgHom R B' A').comp φ = f.comp (IsScalarTower.toAlgHom R B A))
    (h : Function.Surjective (algebraMap B A))
    (hker : RingHom.ker (algebraMap B' A') ≤ (RingHom.ker (algebraMap B A)).map φ) :
    (map f N).modification B' =
      Submodule.span B' (φ.toLinearMap.rTensor M '' N.modification B) := by
  have hN : (N.modification B : Set _) =
      {w | (IsScalarTower.toAlgHom R B A).toLinearMap.rTensor M w ∈ N.toSubmodule} :=
    Set.ext fun _ ↦ N.mem_modification_iff
  ext x
  rw [mem_modification_iff, hN]
  exact (mem_span_rTensor_image_iff hsq h hker N).symm

/-- A lattice between the divisor multiple and the original module is the modification
at `N` exactly when its image on the divisor is the submodule of `N`. -/
theorem modification_eq_iff (h : Function.Surjective (algebraMap B A))
    {L : Submodule B (B ⊗[R] M)} (hL : RingHom.ker (algebraMap B A) • ⊤ ≤ L) :
    N.modification B = L ↔ N.toSubmodule = (baseChangeMkQ A L).ker := by
  have hm (x : B ⊗[R] M) :
      (IsScalarTower.toAlgHom R B A).toLinearMap.rTensor M x ∈ (baseChangeMkQ A L).ker ↔
        x ∈ L := by
    have hinj := (mk_one_bijective_of_ker_le_annihilator h
      (Submodule.le_annihilator_quotient_iff.mpr hL)).injective
    rw [LinearMap.mem_ker, baseChangeMkQ_rTensor, ← mk_apply, LinearMap.map_eq_zero_iff _ hinj]
    exact Submodule.Quotient.mk_eq_zero L
  constructor
  · intro e
    ext x
    obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective M
      (g := (IsScalarTower.toAlgHom R B A).toLinearMap) h x
    rw [hm, ← e, mem_modification_iff]
  · intro e
    ext x
    rw [mem_modification_iff, e, hm]

/-- Transport to a quotient presentation of the divisor identifies the modified lattice
with the inverse image under the module quotient map. -/
theorem modification_eq_comapMkQ {I : Ideal B} (e : (B ⧸ I) ≃ₐ[R] A)
    (he : e.symm.toAlgHom.comp (IsScalarTower.toAlgHom R B A) = Ideal.Quotient.mkₐ R I) :
    N.modification B = ((reductionEquiv I).symm (map e.symm.toAlgHom N)).comapMkQ := by
  ext x
  rw [mem_modification_iff, ← rTensor_mem_reductionEquiv, Equiv.apply_symm_apply,
    ← he, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]
  exact (rTensor_mem_map_iff_of_injective e.symm.injective).symm

private theorem exists_modification_eq_comapMkQ (h : Function.Surjective (algebraMap B A)) :
    ∃ x : G(k, (B ⊗[R] M) ⧸ RingHom.ker (algebraMap B A) • (⊤ : Submodule B (B ⊗[R] M));
      B ⧸ RingHom.ker (algebraMap B A)), N.modification B = x.comapMkQ := by
  let e : (B ⧸ RingHom.ker (algebraMap B A)) ≃ₐ[R] A :=
    Ideal.quotientKerAlgEquivOfSurjective (f := IsScalarTower.toAlgHom R B A) h
  have he : e.symm.toAlgHom.comp (IsScalarTower.toAlgHom R B A) =
      Ideal.Quotient.mkₐ R (RingHom.ker (algebraMap B A)) :=
    AlgHom.ext fun b ↦ Ideal.quotientKerAlgEquivOfSurjective_symm_apply
      (f := IsScalarTower.toAlgHom R B A) h b
  exact ⟨_, modification_eq_comapMkQ N e he⟩

/-- A modification is finite when the ambient module and the kernel ideal are finite. -/
theorem finite_modification (h : Function.Surjective (algebraMap B A))
    [Module.Finite B (B ⊗[R] M)] [Module.Finite B (RingHom.ker (algebraMap B A))] :
    Module.Finite B (N.modification B) := by
  obtain ⟨x, hx⟩ := N.exists_modification_eq_comapMkQ h
  rw [hx]
  exact Module.Finite.iff_fg.mpr (x.fg_comapMkQ (Module.Finite.iff_fg.mp inferInstance))

/-- A modification is projective when the ambient module and the kernel ideal are projective. -/
theorem projective_modification (h : Function.Surjective (algebraMap B A))
    [Projective B (B ⊗[R] M)] [Projective B (RingHom.ker (algebraMap B A))] :
    Projective B (N.modification B) := by
  obtain ⟨x, hx⟩ := N.exists_modification_eq_comapMkQ h
  rw [hx]
  exact x.projective_comapMkQ

end Quotient

variable {M' : Type*} [AddCommGroup M'] [Module R M'] (P : G(l, A ⊗[R] M'; A))
  (ω : M →ₗ[R] M' →ₗ[R] R)

variable (B) in
/-- The restriction of the original pairing to the modified lattices, with values in
the ideal of the divisor. The two given submodules must be orthogonal on the divisor. -/
noncomputable def modificationPairing
    (hNP : ∀ x ∈ N.toSubmodule, ∀ y ∈ P.toSubmodule, ω.baseChangePairing A x y = 0) :
    N.modification B →ₗ[B] P.modification B →ₗ[B] RingHom.ker (algebraMap B A) :=
  ((ω.baseChangePairing B).domRestrict₁₂ (N.modification B) (P.modification B)).codRestrict₂
    _ (Submodule.injective_subtype _) fun x y ↦ by
      rw [Submodule.range_subtype, RingHom.mem_ker, LinearMap.domRestrict₁₂_apply]
      have H := hNP _ (N.mem_modification_iff.mp x.property) _
        (P.mem_modification_iff.mp y.property)
      rwa [LinearMap.baseChangePairing_rTensor_rTensor, IsScalarTower.coe_toAlgHom'] at H

variable (hNP : ∀ x ∈ N.toSubmodule, ∀ y ∈ P.toSubmodule, ω.baseChangePairing A x y = 0)

/-- Evaluation of the ideal-valued pairing in the ambient ring. -/
@[simp]
theorem coe_modificationPairing_apply (x : N.modification B) (y : P.modification B) :
    (modificationPairing B N P ω hNP x y : B) = ω.baseChangePairing B x y := by
  rw [modificationPairing, ← Submodule.subtype_apply, LinearMap.codRestrict₂_apply,
    LinearMap.domRestrict₁₂_apply]

include hNP in
/-- The orthogonal modulo the divisor ideal of the modified lattice of `N` is exactly
the modification of its complementary orthogonal point `P`. -/
theorem mem_modification_iff_forall_pairing_mem
    [Module.Finite A (A ⊗[R] M)] [Projective A (A ⊗[R] M)] [(ω.baseChangePairing A).IsPerfPair]
    (h : Function.Surjective (algebraMap B A))
    (hr : ∀ p, rankAtStalk (R := A) (A ⊗[R] M) p = k + l) (y : B ⊗[R] M') :
    y ∈ P.modification B ↔
      ∀ x ∈ N.modification B, ω.baseChangePairing B x y ∈ RingHom.ker (algebraMap B A) := by
  rw [mem_modification_iff, (eq_orthogonal_iff hr _ N P).mpr hNP,
    mem_toSubmodule_orthogonal]
  constructor
  · intro H x hx
    apply RingHom.mem_ker.mpr
    have he := H _ (N.mem_modification_iff.mp hx)
    rwa [LinearMap.baseChangePairing_rTensor_rTensor, IsScalarTower.coe_toAlgHom'] at he
  · intro H x hx
    obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective M
      (g := (IsScalarTower.toAlgHom R B A).toLinearMap) h x
    rw [LinearMap.baseChangePairing_rTensor_rTensor, IsScalarTower.coe_toAlgHom']
    exact RingHom.mem_ker.mp (H z (N.mem_modification_iff.mpr hx))

variable [Module.Finite A (A ⊗[R] M)] [Projective A (A ⊗[R] M)]
  [(ω.baseChangePairing A).IsPerfPair] [(ω.baseChangePairing B).IsPerfPair]
  [Module.Invertible B (RingHom.ker (algebraMap B A))]

/-- The ideal-valued pairing of the modifications is perfect in both arguments whenever
the pairing is perfect over `A` and `B` and the quotient ranks are complementary. -/
theorem bijective_modificationPairing (h : Function.Surjective (algebraMap B A))
    (hr : ∀ p, rankAtStalk (R := A) (A ⊗[R] M) p = k + l) :
    Function.Bijective (modificationPairing B N P ω hNP) ∧
      Function.Bijective (modificationPairing B N P ω hNP).flip := by
  have : (ω.flip.baseChangePairing A).IsPerfPair := by
    rw [← LinearMap.flip_baseChangePairing]
    exact LinearMap.IsPerfPair.flip inferInstance
  have : Projective A (A ⊗[R] M') := .of_equiv (ω.baseChangePairing A).flip.toPerfPair.symm
  have : Module.Finite A (A ⊗[R] M') := .equiv (ω.baseChangePairing A).flip.toPerfPair.symm
  have hr' (p) : rankAtStalk (R := A) (A ⊗[R] M') p = l + k := by
    rw [rankAtStalk_eq_of_equiv (ω.baseChangePairing A).flip.toPerfPair,
      TauCeti.Module.rankAtStalk_dual, hr, Nat.add_comm]
  have hPN : ∀ y ∈ P.toSubmodule, ∀ x ∈ N.toSubmodule, ω.flip.baseChangePairing A y x = 0 := by
    rw [← LinearMap.flip_baseChangePairing]
    exact fun y hy x hx ↦ hNP x hx y hy
  constructor
  · apply (ω.baseChangePairing B).bijective_of_restrict_pairing
      (LinearMap.IsPerfPair.bijective_left _) P.smul_top_le_modification
    · intro x hx
      apply (P.mem_modification_iff_forall_pairing_mem N ω.flip hPN h hr' x).mpr
      rw [← LinearMap.flip_baseChangePairing]
      exact hx
    · exact coe_modificationPairing_apply N P ω hNP
  · exact (ω.baseChangePairing B).flip.bijective_of_restrict_pairing
      (LinearMap.IsPerfPair.bijective_right _) N.smul_top_le_modification
      (fun y ↦ (N.mem_modification_iff_forall_pairing_mem P ω hNP h hr y).mpr) _
      (fun y x ↦ coe_modificationPairing_apply N P ω hNP x y)

end Module.Grassmannian
