/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.PartitionQuotient
public import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Length
import TauCeti.LinearAlgebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Quotient.BaseChange
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-!
# Base change of partition quotients

Extending the coefficient ring transports an embedding kernel to the kernel indexed by the
composite embedding. Flat extension commutes with finite intersections, so it also transports
partition kernels. When the embedding set is finite and every embedding into the larger ring
comes from a unique embedding into the smaller ring, flat extension transports both parts of
the partition and commutes with the partition quotient.

For an extension of discrete valuation rings containing the same embeddings, the length of
the partition quotient is multiplied by the ramification index. This compares the lengths
used in local CM height calculations when enlarging the splitting ring.

## References

* F. Andreatta, E. Z. Goren, B. Howard and K. Madapusi Pera, *Faltings heights of abelian
  varieties with complex multiplication*, Ann. of Math. 187 (2018), §9.4, Lemma 9.4.4.
-/

public section

open TensorProduct TensorProduct.AlgebraTensorModule

namespace TauCeti

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D] [Algebra C D] [IsScalarTower A C D]
  (M : Type*) [AddCommGroup M] [Module A M] [Module B M]

/-- Extending coefficients carries the embedding kernel for `η` to the embedding kernel for
its composite with the coefficient map. -/
theorem map_cancelBaseChange_embeddingKernel (η : B →ₐ[A] C) :
    ((embeddingKernel M η).baseChange D).map (cancelBaseChange A C D D M).toLinearMap =
      embeddingKernel M ((IsScalarTower.toAlgHom A C D).comp η) := by
  refine le_antisymm ?_ (embeddingKernel_le_iff.mpr fun b m ↦ ?_)
  · rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_le_iff_le_comap,
      embeddingKernel_le_iff]
    intro b m
    simpa [Algebra.smul_def, TensorProduct.tmul_sub] using
      sub_mem_embeddingKernel ((IsScalarTower.toAlgHom A C D).comp η) b m
  · have hx := Submodule.tmul_mem_baseChange_of_mem (1 : D) (sub_mem_embeddingKernel η b m)
    simpa [Algebra.smul_def, TensorProduct.tmul_sub] using
      Submodule.mem_map_of_mem (f := (cancelBaseChange A C D D M).toLinearMap) hx

/-- Flat extension of coefficients carries the partition kernel of a finite set of embeddings
to the partition kernel of their composites with the coefficient map. -/
theorem map_cancelBaseChange_partitionKernel [Module.Flat C D] (Υ : Set (B →ₐ[A] C))
    (hΥ : Υ.Finite) :
    ((partitionKernel M Υ).baseChange D).map (cancelBaseChange A C D D M).toLinearMap =
      partitionKernel M ((fun η ↦ (IsScalarTower.toAlgHom A C D).comp η) '' Υ) := by
  let : Finite Υ := hΥ.to_subtype
  have hker : partitionKernel M Υ = ⨅ η : Υ, embeddingKernel M η.val := by
    ext x
    simp
  rw [hker, Submodule.baseChange_iInf_of_flat, ← Submodule.orderIsoMapComap_apply,
    OrderIso.map_iInf]
  simp only [Submodule.orderIsoMapComap_apply, map_cancelBaseChange_embeddingKernel]
  ext x
  simp

namespace PartitionQuotient

variable [Finite (B →ₐ[A] C)] (Υ : Set (B →ₐ[A] C))

/-- The partition quotient commutes with flat extension of coefficients when composition
with the coefficient map bijects the two sets of embeddings. -/
noncomputable def baseChangeEquiv [Module.Flat C D]
    (h : Function.Bijective (fun η : B →ₐ[A] C ↦ (IsScalarTower.toAlgHom A C D).comp η)) :
    D ⊗[C] PartitionQuotient M Υ ≃ₗ[D]
      PartitionQuotient M ((fun η ↦ (IsScalarTower.toAlgHom A C D).comp η) '' Υ) :=
  Submodule.baseChangeQuotientEquiv (partitionKernel M Υ ⊔ partitionKernel M Υᶜ)
    (cancelBaseChange A C D D M) <| by
      rw [Submodule.restrictScalars_self, Submodule.restrictScalars_self,
        Submodule.baseChange_sup, Submodule.map_sup,
        map_cancelBaseChange_partitionKernel M Υ (Set.toFinite _),
        map_cancelBaseChange_partitionKernel M Υᶜ (Set.toFinite _), Set.image_compl_eq h]

/-- The coefficient extension equivalence takes `d ⊗ [x]` to the class of the tensor `d ⊗ x`
read in `D ⊗[A] M`. -/
@[simp] theorem baseChangeEquiv_tmul_mk [Module.Flat C D]
    (h : Function.Bijective (fun η : B →ₐ[A] C ↦ (IsScalarTower.toAlgHom A C D).comp η))
    (d : D) (x : C ⊗[A] M) :
    baseChangeEquiv M Υ h (d ⊗ₜ[C] mk M Υ x) =
      mk M _ (cancelBaseChange A C D D M (d ⊗ₜ[C] x)) := by
  rw [baseChangeEquiv, mk_apply, Submodule.baseChangeQuotientEquiv_tmul_mk, mk_apply]

/-- The inverse coefficient extension equivalence takes the class of `y` to the image of
`y` under the base-changed projection. -/
@[simp] theorem baseChangeEquiv_symm_mk [Module.Flat C D]
    (h : Function.Bijective (fun η : B →ₐ[A] C ↦ (IsScalarTower.toAlgHom A C D).comp η))
    (y : D ⊗[A] M) :
    (baseChangeEquiv M Υ h).symm (mk M _ y) =
      ((mk M Υ).baseChange D) ((cancelBaseChange A C D D M).symm y) := by
  exact (cancelBaseChange A C D D M).symm_apply_apply_eq_baseChange
    (baseChangeEquiv M Υ h) (mk M Υ) (mk M _) (baseChangeEquiv_tmul_mk M Υ h) y

open _root_.IsLocalRing in
/-- For a flat local extension preserving the set of embeddings, the length of a partition
quotient is multiplied by the length of the closed fiber. -/
theorem length_baseChange [Module.Flat C D] [IsLocalRing C] [IsLocalRing D]
    [IsLocalHom (algebraMap C D)]
    (h : Function.Bijective (fun η : B →ₐ[A] C ↦ (IsScalarTower.toAlgHom A C D).comp η)) :
    Module.length D (PartitionQuotient M ((fun η ↦ (IsScalarTower.toAlgHom A C D).comp η) '' Υ)) =
      Module.length C (PartitionQuotient M Υ) *
        Module.length D (D ⧸ (maximalIdeal C).map (algebraMap C D)) := by
  rw [← (baseChangeEquiv M Υ h).length_eq, _root_.IsLocalRing.length_baseChange]

open _root_.IsLocalRing in
/-- For a local extension of discrete valuation rings `C → D`, if every embedding into `D`
already takes values in `C`, the partition quotient length is multiplied by the ramification
index. -/
theorem length_baseChange_eq_mul_ramificationIdx [IsDomain C] [IsDomain D]
    [_root_.IsDiscreteValuationRing C] [_root_.IsDiscreteValuationRing D]
    [IsLocalHom (algebraMap C D)] (hinj : Function.Injective (algebraMap C D))
    (hsurj : Function.Surjective (fun η : B →ₐ[A] C ↦ (IsScalarTower.toAlgHom A C D).comp η)) :
    Module.length D (PartitionQuotient M ((fun η ↦ (IsScalarTower.toAlgHom A C D).comp η) '' Υ)) =
      Module.length C (PartitionQuotient M Υ) * (maximalIdeal D).ramificationIdx C := by
  let : FaithfulSMul C D := (faithfulSMul_iff_algebraMap_injective C D).mpr hinj
  have hbij : Function.Bijective
      (fun η : B →ₐ[A] C ↦ (IsScalarTower.toAlgHom A C D).comp η) :=
    ⟨fun _ _ he ↦ AlgHom.ext fun b ↦ hinj (DFunLike.congr_fun he b), hsurj⟩
  have hmap : (maximalIdeal C).map (algebraMap C D) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr
      (_root_.IsDiscreteValuationRing.not_a_field C)
  rw [length_baseChange M Υ hbij,
    TauCeti.IsDiscreteValuationRing.map_maximalIdeal_eq_pow_ramificationIdx hmap,
    _root_.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

end PartitionQuotient

end TauCeti
