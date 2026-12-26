/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Unramified.Field
public import TauCeti.RingTheory.CongruenceModule.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenspace
import TauCeti.RingTheory.FiniteType.EqualizerIdeal
import TauCeti.RingTheory.Ideal.IsAugmentation
import TauCeti.RingTheory.Support.Basic

/-!
# The generic fibre of an augmented algebra and its congruence modules

For an augmentation `φ : A →ₐ[O] O` over a domain, write `I = ker φ` and
`η = φ (Ann I)`. When `I` is finitely generated, `η ≠ 0` exactly when the local ring
`A_I` is a field. In particular, this holds for a finite type algebra with étale generic
fibre. This tests the chosen factor even when the integral algebra has no projector onto it.

For every compatible module `M`, the ideal `η` kills both the kernel of
`M[I] → M / I M` and the congruence module `Ψ_φ(M)`. Thus if `η ≠ 0`, the map is an
isomorphism over the fraction field. Integrally the map to the torsion-free quotient has
kernel exactly the `O`-torsion of `M[I]`. This allows torsion in the original Hecke module.

## References

* S. B. Iyengar, C. B. Khare, J. Manning, *Congruence modules and the Wiles–Lenstra–Diamond
  numerical criterion in higher codimensions*, Invent. Math. 238 (2024), §2.2,
  Proposition 2.10, for the congruence functor in codimension zero.
-/

public section

open Submodule
open scoped TensorProduct nonZeroDivisors

namespace AlgHom

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] (φ : A →ₐ[O] O)

section GenericFiber

variable [IsDomain O]

attribute [local instance] RingHom.ker_isPrime

/-- For a finitely generated augmentation ideal, the congruence ideal is nonzero exactly
when the local ring at the augmentation ideal is a field. -/
theorem congruenceIdeal_ne_bot_iff_isField
    (hfg : (RingHom.ker (φ : A →+* O)).FG) :
    φ.congruenceIdeal ≠ ⊥ ↔ IsField (Localization.AtPrime (RingHom.ker (φ : A →+* O))) := by
  let I := RingHom.ker (φ : A →+* O)
  have : Module.Finite A I := .of_fg hfg
  rw [Ne, congruenceIdeal_def, Ideal.map_eq_bot_iff_le_ker, not_le_iff_exists_mem_notMem]
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_eq_bot_iff_le_ker]
  constructor
  · rintro ⟨a, ha, haI⟩ b hb
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff I.primeCompl]
    exact ⟨⟨a, haI⟩, Submodule.mem_annihilator.mp ha b hb⟩
  · intro h
    obtain ⟨a, ha, hkill⟩ := Module.exists_notMem_forall_smul_eq_zero (P := I) I fun b ↦ by
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff I.primeCompl _ _).mp
        (RingHom.mem_ker.mp (h b.property))
      exact ⟨s, s.property, Subtype.ext hs⟩
    exact ⟨a, Submodule.mem_annihilator.mpr fun b hb ↦
      congrArg Subtype.val (hkill ⟨b, hb⟩), ha⟩

/-- A reduced Artinian generic fibre suffices for nonvanishing of the congruence ideal.
The algebra itself can have torsion over the base. -/
theorem congruenceIdeal_ne_bot_of_isReduced_genericFiber (K : Type*)
    [Field K] [Algebra O K] [IsFractionRing O K]
    [IsArtinianRing (K ⊗[O] A)] [IsReduced (K ⊗[O] A)]
    (hfg : (RingHom.ker (φ : A →+* O)).FG) : φ.congruenceIdeal ≠ ⊥ := by
  let B := K ⊗[O] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  let S := Algebra.algebraMapSubmonoid A O⁰
  have : IsLocalization S B := IsLocalization.tensorRight K _
  let I := RingHom.ker (φ : A →+* O)
  have hd : Disjoint (S : Set A) (I : Set A) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ h
    exact nonZeroDivisors.ne_zero hx (by simpa [I, RingHom.mem_ker] using h)
  -- The generic prime above I has the same local ring.
  let J := I.map (algebraMap A B)
  have : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S B I inferInstance hd
  have hJ : J.under A = I := IsLocalization.under_map_of_isPrime_disjoint S B
    (RingHom.ker_isPrime _) hd
  have hloc : IsLocalization.AtPrime (Localization.AtPrime J) (J.under A) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S _ J
  have : IsLocalization.AtPrime (Localization.AtPrime J) I := by
    convert hloc using 1
    exact hJ.symm
  let e := IsLocalization.algEquiv I.primeCompl (Localization.AtPrime I) (Localization.AtPrime J)
  exact (φ.congruenceIdeal_ne_bot_iff_isField hfg).mpr
    (e.toRingEquiv.toMulEquiv.isField (IsArtinianRing.isField_of_isReduced_of_isLocalRing _))

/-- For a finite type algebra with formally unramified generic fibre (in particular a finite
generically étale Hecke algebra), every augmentation has nonzero congruence ideal. -/
theorem congruenceIdeal_ne_bot_of_formallyUnramified_genericFiber (K : Type*)
    [Field K] [Algebra O K] [IsFractionRing O K] [Algebra.FiniteType O A]
    [Algebra.FormallyUnramified K (K ⊗[O] A)] : φ.congruenceIdeal ≠ ⊥ := by
  have := Algebra.FormallyUnramified.finite_of_free K (K ⊗[O] A)
  have := IsArtinianRing.of_finite K (K ⊗[O] A)
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[O] A)
  exact φ.congruenceIdeal_ne_bot_of_isReduced_genericFiber K φ.fg_ker_of_finiteType

end GenericFiber

variable (M : Type*) [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower O A M]

/-- The congruence ideal annihilates the congruence module of every module, without
freeness or finiteness assumptions. -/
theorem congruenceIdeal_le_annihilator_congruenceModule :
    φ.congruenceIdeal ≤ Module.annihilator O (φ.congruenceModule M) := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := φ.mem_congruenceIdeal.mp hc
  refine Module.mem_annihilator.mpr fun x ↦ ?_
  obtain ⟨m, rfl⟩ := φ.congruenceModuleMk_surjective M x
  rw [← map_smul, congruenceModuleMk_eq_zero_iff]
  refine ⟨a • m, (mem_torsionBySet_iff _ _).mpr fun b ↦ ?_, 1, one_mem _, ?_⟩
  · rw [← mul_smul, ha b b.property, zero_smul]
  · rw [one_smul, ← neg_sub]
    exact neg_mem (φ.smul_sub_smul_mem_smul_top a m)

/-- The congruence ideal also kills the intersection of the eigenspace with the augmentation
ideal times the module, the kernel before passage to the torsion-free quotient. -/
theorem congruenceIdeal_le_annihilator_ker_mkQ_comp_subtype :
    φ.congruenceIdeal ≤ (LinearMap.ker
      ((RingHom.ker (φ : A →+* O) • ⊤ : Submodule A M).mkQ.restrictScalars O ∘ₗ
        (torsionBySet A M (RingHom.ker (φ : A →+* O))).subtype.restrictScalars O)).annihilator := by
  intro c hc
  refine Submodule.mem_annihilator.mpr fun m hI ↦ ?_
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    subtype_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero] at hI
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, Submodule.coe_zero]
  rw [congruenceIdeal_def, Ideal.mem_map_iff_of_surjective (φ : A →+* O)
    φ.augmentation_surjective] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  rw [RingHom.coe_coe, ← φ.mem_torsionBySet_ker_iff.mp m.property a]
  have hmem := Submodule.smul_mem_smul ha hI
  rwa [← Submodule.mul_smul, annihilator_mul, bot_smul, mem_bot] at hmem

variable [IsDomain O]

/-- Nonvanishing of the congruence ideal makes every congruence module torsion. -/
theorem isTorsion_congruenceModule_of_congruenceIdeal_ne_bot (h : φ.congruenceIdeal ≠ ⊥) :
    Module.IsTorsion O (φ.congruenceModule M) := by
  obtain ⟨c, hc, hc0⟩ := exists_mem_ne_zero_of_ne_bot h
  exact fun x ↦ ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩,
    Module.mem_annihilator.mp (φ.congruenceIdeal_le_annihilator_congruenceModule M hc) x⟩

private theorem ker_mkQ_comp_subtype_le_torsion (h : φ.congruenceIdeal ≠ ⊥) :
    LinearMap.ker
      ((RingHom.ker (φ : A →+* O) • ⊤ : Submodule A M).mkQ.restrictScalars O ∘ₗ
        (torsionBySet A M (RingHom.ker (φ : A →+* O))).subtype.restrictScalars O) ≤
      torsion O _ := by
  obtain ⟨c, hc, hc0⟩ := exists_mem_ne_zero_of_ne_bot h
  exact fun m hm ↦ (mem_torsion_iff _).mpr ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩,
    Submodule.mem_annihilator.mp
      (φ.congruenceIdeal_le_annihilator_ker_mkQ_comp_subtype M hc) m hm⟩

/-- When the congruence ideal is nonzero, the comparison between the eigenspace and the
augmentation quotient is a generic isomorphism, even before removing torsion. -/
theorem bijective_localizedMap_of_congruenceIdeal_ne_bot (h : φ.congruenceIdeal ≠ ⊥) :
    Function.Bijective (LocalizedModule.map O⁰
      ((RingHom.ker (φ : A →+* O) • ⊤ : Submodule A M).mkQ.restrictScalars O ∘ₗ
        (torsionBySet A M (RingHom.ker (φ : A →+* O))).subtype.restrictScalars O)) := by
  refine ⟨?_, (φ.isTorsion_congruenceModule_iff_surjective M).mp
    (φ.isTorsion_congruenceModule_of_congruenceIdeal_ne_bot M h)⟩
  rw [LinearMap.localizedMap_injective_iff_subsingleton_localized_ker,
    LocalizedModule.subsingleton_iff]
  intro m
  obtain ⟨c, hc⟩ := (mem_torsion_iff _).mp (φ.ker_mkQ_comp_subtype_le_torsion M h m.property)
  exact ⟨c, c.property, Subtype.ext hc⟩

/-- If the congruence ideal is nonzero, passage to the torsion-free augmentation quotient
loses exactly the base torsion in the eigenspace. -/
theorem ker_congruenceMap_of_congruenceIdeal_ne_bot (h : φ.congruenceIdeal ≠ ⊥) :
    LinearMap.ker (φ.congruenceMap M) =
      torsion O (torsionBySet A M (RingHom.ker (φ : A →+* O))) := by
  let f := (RingHom.ker (φ : A →+* O) • ⊤ : Submodule A M).mkQ.restrictScalars O ∘ₗ
    (torsionBySet A M (RingHom.ker (φ : A →+* O))).subtype.restrictScalars O
  have hf : LinearMap.ker f ≤ torsion O _ := φ.ker_mkQ_comp_subtype_le_torsion M h
  ext m
  rw [LinearMap.mem_ker, congruenceMap_apply, Submodule.Quotient.mk_eq_zero,
    ← f.comap_torsion_of_ker_le hf, mem_comap]
  simp only [f, LinearMap.comp_apply, LinearMap.restrictScalars_apply, subtype_apply, mkQ_apply]

end AlgHom
