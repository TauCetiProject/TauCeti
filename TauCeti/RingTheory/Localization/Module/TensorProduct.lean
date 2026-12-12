/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor kernels after localization

Localization makes a tensor map injective exactly when every element of the original tensor
kernel is killed by an element of the localization submonoid.

The ideal version applies to the tensor product after changing the coefficient ring.
A denominator that annihilates a multiplication kernel gives regularity on the localized
tensor product.

* `IsLocalizedModule.lTensor_injective_iff` characterizes injectivity after localization.
* `Ideal.lTensor_injective_localization_tensor` applies that criterion to an ideal inclusion.
* `Ideal.isSMulRegular_localized_tensor_of_kernel` gives regularity after localization.
-/

public section

open TensorProduct LinearMap

namespace IsLocalizedModule

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- A tensor map is injective after localization exactly when its original kernel is torsion
with respect to the localization submonoid. -/
theorem lTensor_injective_iff (T : Submonoid S)
    {Mp : Type*} [AddCommGroup Mp] [Module R Mp] [Module S Mp] [IsScalarTower R S Mp]
    (l : M →ₗ[S] Mp) [IsLocalizedModule T l]
    {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') :
    Function.Injective (f.lTensor Mp) ↔
      ∀ t : M ⊗[R] N, f.lTensor M t = 0 → ∃ s ∈ T, s • t = 0 := by
  let g := AlgebraTensorModule.rTensor R N l
  let h := AlgebraTensorModule.rTensor R N' l
  have : IsLocalizedModule T g := IsLocalizedModule.rTensor (A := S) T l
  have : IsLocalizedModule T h := IsLocalizedModule.rTensor (A := S) T l
  have square (t : M ⊗[R] N) : f.lTensor Mp (g t) = h (f.lTensor M t) := by
    simp only [g, h, AlgebraTensorModule.coe_rTensor]
    exact LinearMap.lTensor_rTensor_comm (l.restrictScalars R) f t
  constructor
  · intro hf t ht
    have hg : g t = 0 := hf (by rw [square, ht, map_zero, map_zero])
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff T (f := g)).mp hg
    exact ⟨s, s.property, hs⟩
  · intro hf
    refine IsLocalizedModule.injective_of_map_zero T g (g :=
      AlgebraTensorModule.lTensor S Mp f) fun t ht ↦ ?_
    have hh : h (f.lTensor M t) = 0 := (square t).symm.trans ht
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff T (f := h)).mp hh
    obtain ⟨u, hu, hut⟩ := hf (s.val • t) (by
      rw [← AlgebraTensorModule.coe_lTensor (A := S), map_smul]
      exact hs)
    apply IsLocalizedModule.smul_injective g (⟨u, hu⟩ * s)
    simp only [Submonoid.smul_def, Submonoid.coe_mul]
    rw [← map_smul, mul_smul, hut, map_zero, smul_zero]

end IsLocalizedModule

namespace Ideal

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R₀ R₁ S₀ : Type*} [CommRing R₀] [CommRing R₁] [CommRing S₀] [Algebra R₀ R₁]
  [Algebra R₀ S₀]

/-- Injectivity at the prime of the original algebra persists at a prime after base change. -/
theorem lTensor_injective_localization_tensor (q₁ : Ideal (R₁ ⊗[R₀] S₀)) [q₁.IsPrime]
    {M N' : Type*} [AddCommGroup M] [Module R₀ M]
        [Module R₁ M] [IsScalarTower R₀ R₁ M]
    [AddCommGroup N'] [Module R₀ N'] [Module R₁ N'] [IsScalarTower R₀ R₁ N'] (f : N' →ₗ[R₁]
        M)
    (h : Function.Injective ((f.restrictScalars R₀).lTensor
      (Localization.AtPrime (q₁.comap Algebra.TensorProduct.includeRight.toRingHom)))) :
    Function.Injective (f.lTensor (Localization.AtPrime q₁)) := by
  set q₀ := q₁.comap (Algebra.TensorProduct.includeRight.toRingHom : S₀ →+* R₁ ⊗[R₀] S₀)
  rw [IsLocalizedModule.lTensor_injective_iff q₀.primeCompl
    (Algebra.linearMap S₀ (Localization.AtPrime q₀))] at h
  rw [IsLocalizedModule.lTensor_injective_iff q₁.primeCompl
    (Algebra.linearMap _ (Localization.AtPrime q₁))]
  intro y hy
  obtain ⟨t, ht, hty⟩ := h
      (Algebra.IsPushout.cancelBaseChange R₀ S₀ R₁ (R₁ ⊗[R₀] S₀) N' y)
      (by
    rw [← Algebra.IsPushout.cancelBaseChange_lTensor, hy, map_zero])
  refine ⟨1 ⊗ₜ t, ht, ?_⟩
  apply (Algebra.IsPushout.cancelBaseChange R₀ S₀ R₁ (R₁ ⊗[R₀] S₀) N').injective
  rw [← Algebra.TensorProduct.right_algebraMap_apply, algebraMap_smul,
    map_smul, hty, map_zero]

/-- A denominator annihilating the tensor kernel gives regularity after localization. -/
lemma isSMulRegular_localized_tensor_of_kernel
    {R B N : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup N] [Module R N] (q : Ideal B) [q.IsPrime]
    (b t : B) (ht : t ∉ q)
    (hker : ∀ x : B ⊗[R] N, b • x = 0 → t • x = 0) :
    IsSMulRegular (Localization.AtPrime q ⊗[R] N)
      (algebraMap B (Localization.AtPrime q) b) := by
  let L := Localization.AtPrime q
  let ℓ := AlgebraTensorModule.rTensor R N (Algebra.linearMap B L)
  have : IsLocalizedModule q.primeCompl ℓ := IsLocalizedModule.rTensor (A := B) _ _
  have hloc (a : B) : IsLocalizedModule.map q.primeCompl ℓ ℓ (lsmul B (B ⊗[R] N) a) =
      lsmul B (L ⊗[R] N) a := by
    apply IsLocalizedModule.linearMap_ext q.primeCompl ℓ ℓ
    rw [IsLocalizedModule.map_comp]
    exact LinearMap.ext fun z ↦ ℓ.map_smul a z
  have hle : ker (lsmul B (B ⊗[R] N) b) ≤ ker (lsmul B (B ⊗[R] N) t) :=
    fun z hz ↦ mem_ker.mpr (hker z (mem_ker.mp hz))
  have hle' := ker_localizedMap_le_ker_localizedMap q.primeCompl ℓ ℓ ℓ hle
  rw [hloc, hloc] at hle'
  refine IsSMulRegular.of_right_eq_zero_of_smul (R := L) (M := L ⊗[R] N) fun z hz ↦ ?_
  have hz' : z ∈ ker (lsmul B (L ⊗[R] N) b) := by
    rw [mem_ker, lsmul_apply, ← algebraMap_smul L]
    exact hz
  have ht' := mem_ker.mp (hle' hz')
  refine ((Module.End.isUnit_iff _).mp
    (IsLocalizedModule.map_units (S := q.primeCompl) ℓ ⟨t, ht⟩)).1 ?_
  simpa only [Module.algebraMap_end_apply, map_zero, lsmul_apply] using ht'

end Ideal
