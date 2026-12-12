/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Localization.Module.TensorProduct
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Flatness over finitely generated coefficient subalgebras

When `A ⊗[R₀] S₀` is flat over `A`, an element killed by tensoring the inclusion of an
ideal can be killed over a model obtained by adjoining finitely many coefficients.
For a finite-type algebra over a Noetherian ring, one can choose a finitely generated
model whose localization at the contracted prime is flat over the model.

## Main results

* `Ideal.exists_fg_idealMap_tensor_eq_zero`: tensor-kernel descent to a finite submodule.
* `Ideal.exists_finset_le_range_comp_idealMap_eq_idealMap`: descent of that submodule to a
  coefficient model.
* `Ideal.exists_finset_lTensor_eq_zero`: finite coefficients witnessing kernel vanishing.
* `Ideal.lTensor_localization_eq_zero_of_ker_le`: kernel vanishing after localization.
* `Ideal.map_comap_le_jacobson_bot_localization_tensor`: the Jacobson bound for the extended ideal.
* `Ideal.exists_fg_flat_localization_tensor`: flat localization after coefficient descent.
-/

public noncomputable section

universe u

open TensorProduct

open LinearMap
open scoped Pointwise

namespace Module

variable {R₀ A S₀ : Type*} [CommRing R₀] [CommRing A] [Algebra R₀ A]
    [CommRing S₀]
  [Algebra R₀ S₀]

/-- If `A ⊗[R₀] S₀` is flat over `A`, a tensor killed by the ideal inclusion still vanishes
after applying the extended ideal map in some finitely generated submodule containing its
image. -/
theorem _root_.Ideal.exists_fg_idealMap_tensor_eq_zero
    [Flat A (A ⊗[R₀] S₀)] (I : Ideal R₀) [Module.Finite R₀ I]
    (ξ : S₀ ⊗[R₀] I)
    (hξ : TensorProduct.rid R₀ S₀ (I.subtype.lTensor S₀ ξ) = 0) :
    let τ := Algebra.idealMap A I
    ∃ (Q : Submodule R₀ (I.map (algebraMap R₀ A))) (hPQ : LinearMap.range τ ≤ Q),
      Q.FG ∧ (Submodule.inclusion hPQ).rTensor S₀
        (τ.rangeRestrict.rTensor S₀ (TensorProduct.comm R₀ S₀ I ξ)) = 0 := by
  classical
  let τ := Algebra.idealMap A I
  have himage : ∀ x : S₀ ⊗[R₀] I,
      AlgebraTensorModule.rTensor R₀ S₀ (I.map (algebraMap R₀ A)).subtype
        (τ.rTensor S₀ (TensorProduct.comm R₀ S₀ I x)) =
          (1 : A) ⊗ₜ TensorProduct.rid R₀ S₀ (I.subtype.lTensor S₀ x) := by
    intro x
    induction x with
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, map_add, map_add, tmul_add]
    | tmul s a =>
      rw [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, AlgebraTensorModule.rTensor_tmul]
      simp only [τ, Submodule.subtype_apply, Algebra.idealMap_apply_coe]
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul]
      simp
  have hPfg : (LinearMap.range τ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map τ
  have ht : (LinearMap.range τ).subtype.rTensor S₀
      (τ.rangeRestrict.rTensor S₀ (TensorProduct.comm R₀ S₀ I ξ)) = 0 := by
    apply Ideal.rTensor_ideal_subtype_injective_of_flat_baseChange
      (I.map (algebraMap R₀ A))
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      LinearMap.subtype_comp_rangeRestrict, himage, hξ, tmul_zero]
  exact TensorProduct.eq_zero_of_fg_of_subtype_eq_zero hPfg ht

/-- A finitely generated submodule of an extended ideal descends after adjoining finitely many
coefficients. -/
theorem _root_.Ideal.exists_finset_le_range_comp_idealMap_eq_idealMap (I : Ideal R₀)
    (Q : Submodule R₀ (I.map (algebraMap R₀ A))) (hQ : Q.FG) :
    ∃ T : Finset A, ∀ R₁ : Subalgebra R₀ A, (T : Set A) ⊆ R₁ →
      ∃ κ : I.map (algebraMap R₀ R₁) →ₗ[R₀] I.map (algebraMap R₀ A),
        Function.Injective κ ∧ Q ≤ LinearMap.range κ ∧
          κ ∘ₗ Algebra.idealMap R₁ I = Algebra.idealMap A I := by
  classical
  obtain ⟨generators, hG⟩ := hQ
  have hrep : ∀ a : I.map (algebraMap R₀ A),
      ∃ (n : ℕ) (c : Fin n → A) (x : Fin n → I),
        ∑ i, c i * algebraMap R₀ A (x i) = a := by
    intro a
    obtain ⟨n, c, x, hcx⟩ := Submodule.mem_span_set'.mp a.property
    choose y hy hxy using fun i ↦ (x i).property
    exact ⟨n, c, fun i ↦ ⟨y i, hy i⟩, by rw [← hcx]; simp [hxy, smul_eq_mul]⟩
  choose n c x hcx using hrep
  refine ⟨generators.biUnion fun a ↦ Finset.univ.image (c a), fun R₁ hT ↦ ?_⟩
  let J := I.map (algebraMap R₀ R₁)
  have hmem : ∀ a ∈ J, ((a : R₁) : A) ∈ I.map (algebraMap R₀ A) := by
    intro a ha
    have := Ideal.mem_map_of_mem R₁.val.toRingHom ha
    have hcomp : R₁.val.toRingHom.comp (algebraMap R₀ R₁) = algebraMap R₀ A :=
      IsScalarTower.algebraMap_eq R₀ R₁ A
    rwa [Ideal.map_map, hcomp] at this
  let κ : J →ₗ[R₀] I.map (algebraMap R₀ A) :=
    { toFun := fun a ↦ ⟨((a : R₁) : A), hmem a a.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Algebra.smul_def]) }
  refine ⟨κ, fun a b hab ↦ Subtype.ext (Subtype.ext congr(($hab : A))), ?_, ?_⟩
  · rw [← hG, Submodule.span_le]
    intro a ha
    have hc : ∀ i, c a i ∈ R₁ := fun i ↦
      hT (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    refine ⟨⟨∑ i, ⟨c a i, hc i⟩ * algebraMap R₀ R₁ (x a i), ?_⟩, Subtype.ext ?_⟩
    · exact Submodule.sum_mem _ fun i _ ↦
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (x a i).property)
    · simp [κ, ← hcx a]
  · ext a
    -- Both ideal maps have the same value in the larger ring after the subtype inclusions.
    rfl

/-- If `A ⊗[R₀] S₀` is flat over `A`, adjoining finitely many coefficients suffices for an
element of the multiplication kernel to vanish after tensoring the extended ideal map. -/
theorem _root_.Ideal.exists_finset_lTensor_eq_zero
    [Flat A (A ⊗[R₀] S₀)] (I : Ideal R₀)
    (ξ : S₀ ⊗[R₀] I) (hξ : TensorProduct.rid R₀ S₀ (I.subtype.lTensor S₀ ξ) = 0) :
    ∃ T : Finset A, ∀ R₁ : Subalgebra R₀ A, (T : Set A) ⊆ R₁ →
      (Algebra.idealMap R₁ I).lTensor S₀ ξ = 0 := by
  classical
  obtain ⟨J, hJ, hJI, ξJ, hinc, hξJ⟩ := I.exists_fg_ideal_tensor_kernel ξ hξ
  have : Module.Finite R₀ J := Module.Finite.of_fg hJ
  let τ := Algebra.idealMap A J
  obtain ⟨Q, hPQ, hQfg, hQ⟩ :=
    J.exists_fg_idealMap_tensor_eq_zero (A := A) ξJ hξJ
  obtain ⟨T, hT⟩ := J.exists_finset_le_range_comp_idealMap_eq_idealMap Q hQfg
  refine ⟨T, fun R₁ hTR ↦ ?_⟩
  obtain ⟨κ, hκ, hQκ, hκτ⟩ := hT R₁ hTR
  let ψ := (LinearEquiv.ofInjective κ hκ).symm.toLinearMap ∘ₗ Submodule.inclusion hQκ
  have hψ : ψ ∘ₗ Submodule.inclusion hPQ ∘ₗ τ.rangeRestrict =
      Algebra.idealMap R₁ J := by
    refine LinearMap.ext fun a ↦ hκ ?_
    simp only [LinearMap.comp_apply, ψ, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofInjective_symm_apply, Submodule.inclusion_apply,
      LinearMap.codRestrict_apply]
    exact (LinearMap.congr_fun hκτ a).symm
  have key : (ψ ∘ₗ Submodule.inclusion hPQ ∘ₗ τ.rangeRestrict).rTensor S₀
      (TensorProduct.comm R₀ S₀ J ξJ) = ψ.rTensor S₀ ((Submodule.inclusion hPQ).rTensor S₀
        (τ.rangeRestrict.rTensor S₀ (TensorProduct.comm R₀ S₀ J ξJ))) := by
    simp only [LinearMap.rTensor_comp, LinearMap.comp_apply]
  have hzero : (Algebra.idealMap R₁ J).rTensor S₀
      (TensorProduct.comm R₀ S₀ J ξJ) = 0 := by
    rw [← hψ, key, hQ, map_zero]
  have hzeroJ : (Algebra.idealMap R₁ J).lTensor S₀ ξJ = 0 := by
    apply (TensorProduct.comm R₀ S₀ (J.map (algebraMap R₀ R₁))).injective
    exact (LinearMap.rTensor_comm (Algebra.idealMap R₁ J) ξJ).symm.trans
      (hzero.trans (TensorProduct.comm R₀ S₀ (J.map (algebraMap R₀ R₁))).map_zero.symm)
  let inclusion : J.map (algebraMap R₀ R₁) →ₗ[R₀] I.map (algebraMap R₀ R₁) :=
    (Submodule.inclusion (Ideal.map_mono (f := algebraMap R₀ R₁) hJI)).restrictScalars R₀
  have hmap : inclusion ∘ₗ Algebra.idealMap R₁ J =
      Algebra.idealMap R₁ I ∘ₗ Submodule.inclusion hJI := by
    ext a
    -- Both composites apply the algebra map to the underlying element of `J`.
    rfl
  rw [← hinc, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← hmap,
    LinearMap.lTensor_comp, LinearMap.comp_apply, hzeroJ, map_zero]

end Module

namespace Ideal

variable {R₀ R₁ S₀ : Type u} [CommRing R₀] [CommRing R₁] [CommRing S₀]
  [Algebra R₀ R₁] [Algebra R₀ S₀]

/-- A tensor map that kills the multiplication kernel continues to kill that kernel
after localizing the algebra at a prime. -/
theorem lTensor_localization_eq_zero_of_ker_le
    (q : Ideal S₀) [q.IsPrime] (I : Ideal R₀) {N : Type*} [AddCommGroup N] [Module R₀ N]
    (σ : I →ₗ[R₀] N)
    (h : ∀ ξ : S₀ ⊗[R₀] I,
      TensorProduct.rid R₀ S₀ (I.subtype.lTensor S₀ ξ) = 0 → σ.lTensor S₀ ξ = 0)
    (ξ : Localization.AtPrime q ⊗[R₀] I)
    (hk : TensorProduct.rid R₀ (Localization.AtPrime q)
      (I.subtype.lTensor (Localization.AtPrime q) ξ) = 0) :
    σ.lTensor (Localization.AtPrime q) ξ = 0 := by
  let M := Localization.AtPrime q
  let ℓ : S₀ →ₗ[S₀] M := Algebra.linearMap S₀ M
  let g' : S₀ ⊗[R₀] I →ₗ[S₀] M ⊗[R₀] I := AlgebraTensorModule.rTensor R₀ I ℓ
  let gL : S₀ ⊗[R₀] N →ₗ[S₀] M ⊗[R₀] N := AlgebraTensorModule.rTensor R₀ N ℓ
  have : IsLocalizedModule q.primeCompl g' := IsLocalizedModule.rTensor (A := S₀) _ ℓ
  have : IsLocalizedModule q.primeCompl gL := IsLocalizedModule.rTensor (A := S₀) _ ℓ
  let μ : M ⊗[R₀] I →ₗ[S₀] M := (AlgebraTensorModule.rid R₀ S₀ M).toLinearMap ∘ₗ
    AlgebraTensorModule.lTensor S₀ M I.subtype
  let μ' : S₀ ⊗[R₀] I →ₗ[S₀] S₀ := (AlgebraTensorModule.rid R₀ S₀ S₀).toLinearMap ∘ₗ
    AlgebraTensorModule.lTensor S₀ S₀ I.subtype
  have hnat : IsLocalizedModule.map q.primeCompl g' ℓ μ' = μ := by
    apply IsLocalizedModule.linearMap_ext q.primeCompl g' ℓ
    rw [IsLocalizedModule.map_comp]
    apply AlgebraTensorModule.ext
    intro s a
    simp [μ, μ', g', ℓ, Algebra.smul_def, IsScalarTower.algebraMap_apply R₀ S₀ M]
  have hnatσ :
      IsLocalizedModule.map q.primeCompl g' gL (AlgebraTensorModule.lTensor S₀ S₀ σ) =
        AlgebraTensorModule.lTensor S₀ M σ := by
    apply IsLocalizedModule.linearMap_ext q.primeCompl g' gL
    rw [IsLocalizedModule.map_comp]
    apply AlgebraTensorModule.ext
    intro s a
    simp only [comp_apply, g', gL, AlgebraTensorModule.rTensor_tmul,
      AlgebraTensorModule.lTensor_tmul]
  have hle : ker μ' ≤ ker (AlgebraTensorModule.lTensor S₀ S₀ σ) := by
    intro x hx
    rw [mem_ker, AlgebraTensorModule.coe_lTensor]
    apply h
    have hx' := mem_ker.mp hx
    rw [← restrictScalars_apply R₀ μ'] at hx'
    dsimp only [μ'] at hx'
    rw [AlgebraTensorModule.restrictScalars_rid_lTensor_subtype, comp_apply] at hx'
    exact hx'
  have hle' := ker_localizedMap_le_ker_localizedMap q.primeCompl g' ℓ gL hle
  rw [hnat, hnatσ] at hle'
  have hξ : ξ ∈ ker μ := by
    rw [mem_ker, ← restrictScalars_apply R₀ μ]
    dsimp only [μ]
    rw [AlgebraTensorModule.restrictScalars_rid_lTensor_subtype, comp_apply]
    exact hk
  simpa only [mem_ker, AlgebraTensorModule.coe_lTensor] using hle' hξ

/-- Contracting a prime of a tensor product to the base and extending it to the
localized tensor product gives an ideal in the Jacobson radical. -/
theorem map_comap_le_jacobson_bot_localization_tensor
    (q : Ideal (R₁ ⊗[R₀] S₀)) [q.IsPrime] :
    (((q.comap Algebra.TensorProduct.includeRight.toRingHom).comap (algebraMap R₀ S₀)).map
      (algebraMap R₀ R₁)).map (algebraMap R₁ (Localization.AtPrime q)) ≤ Ideal.jacobson ⊥ := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.map_le_iff_le_comap,
    Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, Ideal.mem_comap,
    IsScalarTower.algebraMap_apply R₁ (R₁ ⊗[R₀] S₀) (Localization.AtPrime q),
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q,
    ← IsScalarTower.algebraMap_apply R₀ R₁ (R₁ ⊗[R₀] S₀),
    ← (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R₁ ⊗[R₀] S₀).commutes r]
  exact hr

end Ideal

namespace Module

variable {R₀ S₀ : Type u} [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]

/-- A kernel condition over the contracted prime suffices for flatness of the localization of
the tensor-product algebra. -/
theorem _root_.Ideal.flat_localization_tensor_of_ker_le {R₁ : Type u} [CommRing R₁]
    [Algebra R₀ R₁] [IsNoetherianRing R₁]
    [Algebra.FiniteType R₀ S₀] (q₁ : Ideal (R₁ ⊗[R₀] S₀)) [q₁.IsPrime]
    (h : ∀ ξ : S₀ ⊗[R₀] ((q₁.comap Algebra.TensorProduct.includeRight.toRingHom).comap
        (algebraMap R₀ S₀)),
      TensorProduct.rid R₀ S₀ (Submodule.subtype _ |>.lTensor S₀ ξ) = 0 →
      (Algebra.idealMap R₁ ((q₁.comap Algebra.TensorProduct.includeRight.toRingHom).comap
        (algebraMap R₀ S₀))).lTensor S₀ ξ = 0) :
    Flat R₁ (Localization.AtPrime q₁) := by
  classical
  set q₀ := q₁.comap (Algebra.TensorProduct.includeRight.toRingHom : S₀ →+* R₁ ⊗[R₀] S₀)
  set p₀ := q₀.comap (algebraMap R₀ S₀)
  set I₁ : Ideal R₁ := p₀.map (algebraMap R₀ R₁)
  set M₀ := Localization.AtPrime q₀
  have : IsNoetherianRing (R₁ ⊗[R₀] S₀) := Algebra.FiniteType.isNoetherianRing R₁ _
  have hbij : ∀ r ∉ p₀, Function.Bijective (fun m : M₀ ↦ r • m) := by
    intro r hr
    have hu : IsUnit (algebraMap R₀ M₀ r) := by
      rw [IsScalarTower.algebraMap_apply R₀ S₀ M₀]
      exact IsLocalization.map_units M₀ (⟨algebraMap R₀ S₀ r, hr⟩ : q₀.primeCompl)
    simp_rw [Algebra.smul_def]
    exact ⟨fun x y hxy ↦ hu.mul_left_cancel hxy, fun y ↦ ⟨hu.unit⁻¹ * y, by
      simp only
      rw [← mul_assoc, hu.mul_val_inv, one_mul]⟩⟩
  have hQ₀ : ∀ (N : Type u) [AddCommGroup N] [Module R₀ N],
      (∀ r ∈ p₀, ∀ n : N, r • n = 0) →
        ∀ N' : Submodule R₀ N, Function.Injective (N'.subtype.lTensor M₀) :=
    fun N _ _ hN N' ↦ Ideal.lTensor_subtype_injective_of_bijective_smul p₀ hbij hN N'
  have hI₀ := p₀.map_subtype_lTensor_injective (R₁ := R₁) hbij
    (q₀.lTensor_localization_eq_zero_of_ker_le p₀ _ h)
  have hQ (N : Type u) [AddCommGroup N] [Module R₁ N]
      (hN : ∀ r ∈ I₁, ∀ n : N, r • n = 0) (N' : Submodule R₁ N) :
      Function.Injective (N'.subtype.lTensor (Localization.AtPrime q₁)) := by
    let : Module R₀ N := Module.compHom N (algebraMap R₀ R₁)
    have : IsScalarTower R₀ R₁ N := ⟨fun r s n ↦ by
      -- Both base actions on the restricted module are induced through the intermediate ring.
      change (r • s) • n = algebraMap R₀ R₁ r • s • n
      rw [Algebra.smul_def, mul_smul]⟩
    apply q₁.lTensor_injective_localization_tensor N'.subtype
    exact hQ₀ N (fun r hr n ↦ hN _ (Ideal.mem_map_of_mem _ hr) n) (N'.restrictScalars R₀)
  have := Flat.quotient_of_lTensor_injective I₁ hQ
  refine Flat.of_subtype_rTensor_injective (S := Localization.AtPrime q₁) (I := I₁) ?_ ?_
  · simpa only [Ideal.jacobson_bot] using q₁.map_comap_le_jacobson_bot_localization_tensor
  · exact (I₁.subtype.lTensor_inj_iff_rTensor_inj _).mp
      (q₁.lTensor_injective_localization_tensor I₁.subtype hI₀)

/-- Over a Noetherian ring `R₀`, let `S₀` be an algebra of finite type and assume
`A ⊗[R₀] S₀` is flat over `A`. There is a finitely generated coefficient model whose
localization at the contraction of the given prime is flat over that model. -/
theorem _root_.Ideal.exists_fg_flat_localization_tensor {A : Type u} [CommRing
    A] [Algebra R₀ A]
    [IsNoetherianRing R₀] [Algebra.FiniteType R₀ S₀] [Flat A (A ⊗[R₀] S₀)]
    (prime : Ideal (A ⊗[R₀] S₀)) [prime.IsPrime] :
    ∃ R₁ : Subalgebra R₀ A, R₁.FG ∧ IsNoetherianRing R₁ ∧
      Flat R₁ (Localization.AtPrime
        (prime.comap (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom)) := by
  classical
  have : IsNoetherianRing S₀ := Algebra.FiniteType.isNoetherianRing R₀ S₀
  set q₀ : Ideal S₀ := prime.comap (Algebra.TensorProduct.includeRight.toRingHom)
  set p₀ : Ideal R₀ := q₀.comap (algebraMap R₀ S₀)
  let μ' : S₀ ⊗[R₀] p₀ →ₗ[S₀] S₀ := (AlgebraTensorModule.rid R₀ S₀ S₀).toLinearMap ∘ₗ
    AlgebraTensorModule.lTensor S₀ S₀ p₀.subtype
  have hμ' (x) : μ' x = TensorProduct.rid R₀ S₀ (p₀.subtype.lTensor S₀ x) :=
    LinearMap.congr_fun
      (AlgebraTensorModule.restrictScalars_rid_lTensor_subtype R₀ S₀ S₀ p₀) x
  obtain ⟨Ξ, hΞ⟩ : (LinearMap.ker μ').FG := IsNoetherian.noetherian _
  have hV : ∀ ξ ∈ Ξ, ∃ T : Finset A, ∀ R₁ : Subalgebra R₀ A,
      (T : Set A) ⊆ R₁ →
      (Algebra.idealMap R₁ p₀).lTensor S₀ ξ = 0 := fun ξ hξ ↦
    p₀.exists_finset_lTensor_eq_zero ξ (by
      have h : ξ ∈ LinearMap.ker μ' := hΞ ▸ Submodule.subset_span hξ
      rw [LinearMap.mem_ker, hμ'] at h
      exact h)
  choose! T hT using hV
  set R₁ := Algebra.adjoin R₀ ((Ξ.biUnion T : Finset A) : Set A)
  have : Algebra.FiniteType R₀ R₁ := Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet _)
  have : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing R₀ R₁
  refine ⟨R₁, Subalgebra.fg_adjoin_finset _, this, ?_⟩
  set q₁ := prime.comap (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom
  have hq : q₁.comap (Algebra.TensorProduct.includeRight.toRingHom) = q₀ := by
    have hm : (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).comp
        Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight := by
      rw [Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]
    rw [Ideal.comap_comap]
    exact congrArg (fun m : S₀ →+* A ⊗[R₀] S₀ ↦ prime.comap m)
      ((AlgHom.comp_toRingHom (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀))
        (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R₁ ⊗[R₀] S₀)).symm.trans
        (congrArg AlgHom.toRingHom hm))
  apply q₁.flat_localization_tensor_of_ker_le
  rw [hq]
  intro ξ hξ
  have hμ : μ' ξ = 0 := by
    rw [hμ']
    exact hξ
  have hξ' : ξ ∈ Submodule.span S₀ (Ξ : Set (S₀ ⊗[R₀] p₀)) :=
    hΞ ▸ LinearMap.mem_ker.mpr hμ
  set σ := Algebra.idealMap R₁ p₀
  rw [← AlgebraTensorModule.restrictScalars_lTensor (A := S₀) (M := S₀) σ,
    LinearMap.restrictScalars_apply]
  clear hξ hμ
  induction hξ' using Submodule.span_induction with
  | zero => exact map_zero _
  | mem x hx =>
    exact hT x hx R₁ (subset_trans (Finset.subset_biUnion_of_mem T hx)
        Algebra.subset_adjoin)
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

end Module
