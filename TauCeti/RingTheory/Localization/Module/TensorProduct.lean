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
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Tensor kernels after localization

Localization makes a tensor map injective exactly when every element of the original tensor
kernel is killed by an element of the localization submonoid.

Kernel bounds survive localization of the module factor. Injectivity at the contracted
prime transfers to the localized base change of the module. A denominator that annihilates
a multiplication kernel gives regularity on the localized tensor product.

* `IsLocalizedModule.lTensor_injective_iff` characterizes injectivity after localization.
* `IsLocalizedModule.ker_lTensor_le_of_ker_le` preserves a kernel bound after localization.
* `LocalizedModule.lTensor_injective_of_injective_of_ker_of_smul` transfers localized tensor
  injectivity through an injective comparison respecting kernels and denominators.
* `LocalizedModule.ridEquiv` identifies the localization of `T ⊗[S] S` with the
  localization of `T`.
* `Ideal.lTensor_injective_localizedModule_tensor_of_comap` transfers injectivity from
  the localization over an intermediate coefficient ring.
* `Ideal.lTensor_injective_localizedModule_tensor` transfers injectivity to the
  localized base change of a module.
* `Ideal.isSMulRegular_localized_tensor_of_ker_le` gives regularity after localization.
-/

public section

open TensorProduct LinearMap

namespace LocalizedModule

/-- The tensor unit isomorphism identifies the localization of `T ⊗[S] S` with the
localization of `T`. -/
noncomputable def ridEquiv {S T : Type*} [CommSemiring S] [CommSemiring T] [Algebra S T]
    (U : Submonoid T) : LocalizedModule U (T ⊗[S] S) ≃ₗ[T] Localization U :=
  IsLocalizedModule.iso U
    (Algebra.linearMap T (Localization U) ∘ₗ AlgebraTensorModule.rid S T T)

/-- The localized tensor unit isomorphism sends a fraction with pure tensor numerator
`t ⊗ s` to the fraction with numerator `s • t` and the same denominator. -/
@[simp]
theorem ridEquiv_mk_tmul {S T : Type*} [CommSemiring S] [CommSemiring T] [Algebra S T]
    (U : Submonoid T) (t : T) (s : S) (u : U) :
    ridEquiv U (LocalizedModule.mk (t ⊗ₜ[S] s) u) =
      IsLocalization.mk' (Localization U) (s • t) u := by
  apply (ridEquiv (S := S) U).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  symm
  apply IsLocalizedModule.iso_symm_apply'
  simp [Submonoid.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

end LocalizedModule

namespace IsLocalizedModule

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- A containment of tensor kernels is preserved by localizing the module factor. -/
theorem ker_lTensor_le_of_ker_le (T : Submonoid S)
    {Mp N N' N'' : Type*} [AddCommGroup Mp] [Module R Mp] [Module S Mp]
    [IsScalarTower R S Mp] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    [AddCommGroup N''] [Module R N''] (l : M →ₗ[S] Mp) [IsLocalizedModule T l]
    (f : N →ₗ[R] N') (g : N →ₗ[R] N'')
    (h : ker (AlgebraTensorModule.lTensor S M f) ≤ ker (AlgebraTensorModule.lTensor S M g)) :
    ker (AlgebraTensorModule.lTensor S Mp f) ≤ ker (AlgebraTensorModule.lTensor S Mp g) := by
  let lN := AlgebraTensorModule.rTensor R N l
  let lN' := AlgebraTensorModule.rTensor R N' l
  let lN'' := AlgebraTensorModule.rTensor R N'' l
  have : IsLocalizedModule T lN := IsLocalizedModule.rTensor (A := S) T l
  have : IsLocalizedModule T lN' := IsLocalizedModule.rTensor (A := S) T l
  have : IsLocalizedModule T lN'' := IsLocalizedModule.rTensor (A := S) T l
  have hloc := lN.ker_localizedMap_le_ker_localizedMap T lN' lN'' h
  rw [IsLocalizedModule.map_lTensor (R := R) (A := S) T f l,
    IsLocalizedModule.map_lTensor (R := R) (A := S) T g l] at hloc
  exact hloc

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

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {B : Type*} [CommRing B] [Algebra R B]

/-- Transfer injectivity of a localized tensor map through an injective comparison of the
underlying tensor products that preserves zero, maps the second kernel into the first,
and transports the action of each denominator in the first localization to the second. -/
theorem _root_.LocalizedModule.lTensor_injective_of_injective_of_ker_of_smul
    {A T U P Q N N' W W' : Type*} [CommRing A] [CommRing T] [CommRing U]
    [Algebra A T] [Algebra B U]
    [AddCommGroup P] [Module A P] [Module T P] [IsScalarTower A T P]
    [AddCommGroup Q] [Module B Q] [Module U Q] [IsScalarTower B U Q]
    [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    [AddCommGroup W] [Module B W] [AddCommGroup W'] [Module B W']
    (p : Submonoid T) (q : Submonoid U) (φ : T →+* U)
    (f : N →ₗ[A] N') (g : W →ₗ[B] W')
    (e : Q ⊗[B] W → P ⊗[A] N) (he : Function.Injective e) (he₀ : e 0 = 0)
    (hmem : ∀ s ∈ p, φ s ∈ q)
    (hker : ∀ x, g.lTensor Q x = 0 → f.lTensor P (e x) = 0)
    (hsmul : ∀ s ∈ p, ∀ x, e (φ s • x) = s • e x)
    (h : Function.Injective (f.lTensor (LocalizedModule p P))) :
    Function.Injective (g.lTensor (LocalizedModule q Q)) := by
  rw [IsLocalizedModule.lTensor_injective_iff p (LocalizedModule.mkLinearMap p P)] at h
  rw [IsLocalizedModule.lTensor_injective_iff q (LocalizedModule.mkLinearMap q Q)]
  intro x hx
  obtain ⟨s, hs, hsx⟩ := h (e x) (hker x hx)
  exact ⟨φ s, hmem s hs, he ((hsmul s hs x).trans (hsx.trans he₀.symm))⟩

/-- Injectivity after tensoring with the localization at the contracted prime survives
extension of the coefficient ring and localization at the original prime. -/
theorem _root_.Ideal.lTensor_injective_localizedModule_tensor_of_comap {A : Type*} [CommRing A]
    [Algebra R A] [Algebra A B] [IsScalarTower R A B]
    (q : Ideal (B ⊗[R] S)) [q.IsPrime]
    {N N' : Type*} [AddCommGroup N] [Module R N] [Module A N] [Module B N]
    [IsScalarTower R A N] [IsScalarTower R B N] [IsScalarTower A B N]
    [AddCommGroup N'] [Module R N'] [Module A N'] [Module B N']
    [IsScalarTower R A N'] [IsScalarTower R B N'] [IsScalarTower A B N']
    (g : N →ₗ[B] N')
    (h : Function.Injective ((g.restrictScalars A).lTensor (LocalizedModule
      (q.comap (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B)
        (AlgHom.id R S)).toRingHom).primeCompl ((A ⊗[R] S) ⊗[S] M)))) :
    Function.Injective (g.lTensor (LocalizedModule q.primeCompl ((B ⊗[R] S) ⊗[S] M))) := by
  let f := IsScalarTower.toAlgHom R A B
  let I := Algebra.TensorProduct.map f (AlgHom.id R S)
  let e := Algebra.TensorProduct.baseChangeTensorEquiv (R := R) (S := S) (M := M)
    (B := B) (A := A) (N := N)
  refine LocalizedModule.lTensor_injective_of_injective_of_ker_of_smul
    (q.comap I.toRingHom).primeCompl q.primeCompl
    I.toRingHom (g.restrictScalars A) g e e.injective
    (map_zero _) (fun _ hs ↦ hs) ?_ ?_ h
  · intro x hx
    rw [← g.baseChangeTensorEquiv_lTensor (A := A), hx, map_zero]
  · intro a _ x
    simpa only [e, I, f, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
      Algebra.TensorProduct.baseChangeTensorEquiv_smul a x

/-- Injectivity after localizing at the contracted prime implies injectivity after
base change and localization at the original prime. -/
theorem _root_.Ideal.lTensor_injective_localizedModule_tensor (q : Ideal (B ⊗[R] S)) [q.IsPrime]
    {N N' : Type*} [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    [AddCommGroup N'] [Module R N'] [Module B N'] [IsScalarTower R B N']
    (f : N →ₗ[B] N')
    (h : Function.Injective ((f.restrictScalars R).lTensor
      (LocalizedModule (q.comap (algebraMap S (B ⊗[R] S))).primeCompl M))) :
    Function.Injective (f.lTensor
      (LocalizedModule q.primeCompl ((B ⊗[R] S) ⊗[S] M))) := by
  let e := TensorProduct.cancelBaseChangeBoth R S B M N
  refine LocalizedModule.lTensor_injective_of_injective_of_ker_of_smul
    (q.comap (algebraMap S (B ⊗[R] S))).primeCompl q.primeCompl
    (algebraMap S (B ⊗[R] S)) (f.restrictScalars R) f e e.injective (map_zero e)
    (fun _ hs ↦ hs) ?_ ?_ h
  · intro x hx
    simp only [e]
    rw [← cancelBaseChangeBoth_lTensor, hx, map_zero]
  · intro s _ x
    rw [Algebra.TensorProduct.right_algebraMap_apply]
    simpa only [e] using cancelBaseChangeBoth_one_tmul_smul s x

end IsLocalizedModule

namespace Ideal

/-- A denominator annihilating the tensor kernel gives regularity after localization. -/
lemma isSMulRegular_localized_tensor_of_ker_le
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
  have hle' := ℓ.ker_localizedMap_le_ker_localizedMap q.primeCompl ℓ ℓ hle
  rw [hloc, hloc] at hle'
  refine IsSMulRegular.of_right_eq_zero_of_smul (R := L) (M := L ⊗[R] N) fun z hz ↦ ?_
  have hz' : z ∈ ker (lsmul B (L ⊗[R] N) b) := by
    rw [mem_ker, lsmul_apply, ← algebraMap_smul L]
    exact hz
  have ht' := mem_ker.mp (hle' hz')
  apply IsLocalizedModule.smul_injective ℓ (⟨t, ht⟩ : q.primeCompl)
  simpa only [Submonoid.smul_def, smul_zero, lsmul_apply] using ht'

end Ideal
