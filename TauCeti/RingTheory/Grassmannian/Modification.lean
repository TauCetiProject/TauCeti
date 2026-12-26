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
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Projective.Preimage
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Elementary modifications from Grassmannian points

Given a surjection of `R`-algebras `B → A` cutting out a Cartier divisor and a Grassmannian
point over `A`, take the kernel of the composite from `B ⊗[R] M` to the given quotient.
This is a finite projective lattice if `M` is finite projective. Its image under reduction
recovers the point's submodule, so the construction reflects incidence conditions.

For a perfect bilinear form, two orthogonal points of complementary ranks give modified
lattices in perfect duality with values in the ideal of the divisor. This is the linear
algebra of the kernel construction of Scholze and Weinstein, *Berkeley Lectures on p-adic
Geometry*, Proposition 21.6.9.
-/

public section

universe w

open TensorProduct

namespace Module.Grassmannian

/-- Pulling back a quotient Grassmannian point along reduction modulo a projective ideal
gives a projective submodule of a projective module, without finiteness assumptions. -/
theorem projective_comapMkQ {B L : Type*} [CommRing B] [AddCommGroup L] [Module B L]
    [Projective B L] {I : Ideal B} [Projective B I] {k : ℕ}
    (x : G(k, L ⧸ I • (⊤ : Submodule B L); B ⧸ I)) : Projective B x.comapMkQ := by
  let q := (I • ⊤ : Submodule B L).mkQ
  have : Projective B q.ker := by
    rw [Submodule.ker_mkQ]
    exact Projective.of_equiv (I.tensorEquivSMulTop L
      (Flat.rTensor_preserves_injective_linearMap _ I.injective_subtype))
  obtain ⟨W, hW⟩ := x.toSubmodule.isComplemented_of_projective_quotient
  obtain ⟨i, p, hp⟩ := q.exists_split_comap_of_isComplemented (Submodule.mkQ_surjective _)
    ⟨W.restrictScalars B, (Submodule.isCompl_restrictScalars_iff B).mpr hW⟩
  rw [comapMkQ_def]
  exact Projective.of_split i p hp

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra B A]
  [IsScalarTower R B A] {k l : ℕ}

variable (B) in
/-- The kernel of reduction followed by the quotient classified by `N`. -/
noncomputable def modification (N : G(k, A ⊗[R] M; A)) : Submodule B (B ⊗[R] M) :=
  LinearMap.ker ((N.toSubmodule.mkQ.restrictScalars B).comp
    (AlgebraTensorModule.rTensor R M (Algebra.linearMap B A)))

variable (N : G(k, A ⊗[R] M; A)) (P : G(l, A ⊗[R] M; A))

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

/-- A lattice between the divisor multiple and the original module is the modification
at `N` exactly when its image on the divisor is the submodule of `N`. -/
theorem modification_eq_iff (h : Function.Surjective (algebraMap B A))
    {L : Submodule B (B ⊗[R] M)} (hL : RingHom.ker (algebraMap B A) • ⊤ ≤ L) :
    N.modification B = L ↔ N.toSubmodule = (baseChangeMkQ A L).ker := by
  have hm (x : B ⊗[R] M) :
      (IsScalarTower.toAlgHom R B A).toLinearMap.rTensor M x ∈ (baseChangeMkQ A L).ker ↔
        x ∈ L := by
    rw [LinearMap.mem_ker, baseChangeMkQ_rTensor, ← mk_apply,
      ← LinearMap.mem_ker, ker_mk_one_of_surjective h, ← Submodule.mem_comap,
      Submodule.comap_smul_top_of_surjective _ _ L.mkQ_surjective, Submodule.ker_mkQ,
      sup_eq_right.mpr hL]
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
    ← rTensor_mem_map_iff_of_injective (f := e.symm.toAlgHom) e.symm.injective,
    ← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap, he]

/-- A finite projective module remains finite projective after elementary modification.
It suffices that the kernel of the scalar surjection be finite projective. -/
theorem finite_projective_modification (h : Function.Surjective (algebraMap B A))
    [Module.Finite B (B ⊗[R] M)] [Projective B (B ⊗[R] M)]
    [Module.Finite B (RingHom.ker (algebraMap B A))]
    [Projective B (RingHom.ker (algebraMap B A))] :
    Module.Finite B (N.modification B) ∧ Projective B (N.modification B) := by
  let e : (B ⧸ RingHom.ker (algebraMap B A)) ≃ₐ[R] A :=
    Ideal.quotientKerAlgEquivOfSurjective (f := IsScalarTower.toAlgHom R B A) h
  have he : e.symm.toAlgHom.comp (IsScalarTower.toAlgHom R B A) =
      Ideal.Quotient.mkₐ R (RingHom.ker (algebraMap B A)) :=
    AlgHom.ext fun b ↦ Ideal.quotientKerAlgEquivOfSurjective_symm_apply
      (f := IsScalarTower.toAlgHom R B A) h b
  rw [modification_eq_comapMkQ N e he]
  exact ⟨Module.Finite.iff_fg.mpr (fg_comapMkQ (Module.Finite.iff_fg.mp inferInstance) _),
    projective_comapMkQ _⟩

end Quotient

variable (ω : LinearMap.BilinForm R M)

variable (B) in
/-- The restriction of the original pairing to the modified lattices, with values in
the ideal of the divisor. The two given submodules must be orthogonal on the divisor. -/
noncomputable def modificationPairing
    (hNP : ∀ x ∈ N.toSubmodule, ∀ y ∈ P.toSubmodule, ω.baseChange A x y = 0) :
    N.modification B →ₗ[B] P.modification B →ₗ[B] RingHom.ker (algebraMap B A) :=
  ((ω.baseChange B).domRestrict₁₂ (N.modification B) (P.modification B)).codRestrict₂
    _ (Submodule.injective_subtype _) fun x y ↦ by
      rw [Submodule.range_subtype, RingHom.mem_ker, LinearMap.domRestrict₁₂_apply]
      have H := hNP _ (N.mem_modification_iff.mp x.property) _
        (P.mem_modification_iff.mp y.property)
      rwa [LinearMap.BilinForm.baseChange_rTensor_rTensor, IsScalarTower.coe_toAlgHom'] at H

variable (hNP : ∀ x ∈ N.toSubmodule, ∀ y ∈ P.toSubmodule, ω.baseChange A x y = 0)

/-- Evaluation of the ideal-valued pairing in the ambient ring. -/
@[simp]
theorem coe_modificationPairing_apply (x : N.modification B) (y : P.modification B) :
    (modificationPairing B N P ω hNP x y : B) = ω.baseChange B x y := by
  rw [modificationPairing, ← Submodule.subtype_apply, LinearMap.codRestrict₂_apply,
    LinearMap.domRestrict₁₂_apply]

include hNP in
/-- The orthogonal modulo the divisor ideal of the modified lattice of `N` is exactly
the modification of its complementary orthogonal point `P`. -/
theorem mem_modification_iff_forall_pairing_mem
    [Module.Finite A (A ⊗[R] M)] [Projective A (A ⊗[R] M)] [(ω.baseChange A).IsPerfPair]
    (h : Function.Surjective (algebraMap B A))
    (hr : ∀ p, rankAtStalk (R := A) (A ⊗[R] M) p = k + l) (y : B ⊗[R] M) :
    y ∈ P.modification B ↔
      ∀ x ∈ N.modification B, ω.baseChange B x y ∈ RingHom.ker (algebraMap B A) := by
  rw [mem_modification_iff, (eq_orthogonal_iff hr _ N P).mpr hNP,
    mem_toSubmodule_orthogonal]
  constructor
  · intro H x hx
    have he := H _ (N.mem_modification_iff.mp hx)
    rwa [LinearMap.BilinForm.baseChange_rTensor_rTensor, IsScalarTower.coe_toAlgHom'] at he
  · intro H x hx
    obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective M
      (g := (IsScalarTower.toAlgHom R B A).toLinearMap) h x
    rw [LinearMap.BilinForm.baseChange_rTensor_rTensor, IsScalarTower.coe_toAlgHom']
    exact H z (N.mem_modification_iff.mpr hx)

variable [Module.Finite R M] [Projective R M] [ω.IsPerfPair]
  [Module.Invertible B (RingHom.ker (algebraMap B A))]

/-- The ideal-valued pairing of the modifications is perfect in both arguments whenever
the original pairing is perfect and the quotient ranks are complementary. -/
theorem bijective_modificationPairing (h : Function.Surjective (algebraMap B A))
    (hr : ∀ p, rankAtStalk (R := A) (A ⊗[R] M) p = k + l) :
    Function.Bijective (modificationPairing B N P ω hNP) ∧
      Function.Bijective (modificationPairing B N P ω hNP).flip := by
  have : ω.flip.IsPerfPair := LinearMap.IsPerfPair.flip ‹ω.IsPerfPair›
  have hPN : ∀ y ∈ P.toSubmodule, ∀ x ∈ N.toSubmodule, ω.flip.baseChange A y x = 0 := by
    intro y hy x hx
    simp only [LinearMap.BilinForm.baseChange_flip, LinearMap.BilinForm.flip,
      LinearMap.BilinForm.flip_apply]
    exact hNP x hx y hy
  constructor
  · apply (ω.baseChange B).bijective_of_restrict_pairing
      (LinearMap.IsPerfPair.bijective_left _) P.smul_top_le_modification
    · simpa only [LinearMap.BilinForm.baseChange_flip, LinearMap.BilinForm.flip,
        LinearMap.BilinForm.flip_apply] using
        P.mem_modification_iff_forall_pairing_mem N ω.flip hPN h
          (fun p ↦ (hr p).trans (Nat.add_comm k l))
    · exact coe_modificationPairing_apply N P ω hNP
  · exact (ω.baseChange B).flip.bijective_of_restrict_pairing
      (LinearMap.IsPerfPair.bijective_right _) N.smul_top_le_modification
      (N.mem_modification_iff_forall_pairing_mem P ω hNP h hr) _
      (fun y x ↦ coe_modificationPairing_apply N P ω hNP x y)

end Module.Grassmannian
