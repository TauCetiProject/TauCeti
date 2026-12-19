/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.Fiber.Regular
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Localization.Module.TensorProduct

/-!
# Flatness over finitely generated coefficient subalgebras

When `A ⊗[R₀] S₀` is flat over `A`, an element killed by tensoring the inclusion of an
ideal can be killed over a model obtained by adjoining finitely many coefficients.
For a finite-type algebra over a Noetherian ring, one can choose a finitely generated
model whose localization at the contracted prime is flat over the model.

## Main results

* `Ideal.map_comap_le_jacobson_bot_localization_tensor`: the Jacobson bound for the extended ideal.
* `Ideal.exists_fg_flat_localization_tensor`: flat localization after coefficient descent.
* `Ideal.exists_notMem_forall_pow_mul_mem_map_of_tensor`: uniform denominator for a fibre
  kernel bound from a Noetherian coefficient model.
-/

public noncomputable section

universe u

open TensorProduct

open LinearMap
open scoped Pointwise

namespace Ideal

variable {R₀ R₁ S₀ : Type u} [CommRing R₀] [CommRing R₁] [CommRing S₀]
  [Algebra R₀ R₁] [Algebra R₀ S₀]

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
    simpa only [Submonoid.smul_def, algebraMap_smul] using
      IsLocalization.smul_bijective M₀ (⟨algebraMap R₀ S₀ r, hr⟩ : q₀.primeCompl)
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
    have : IsScalarTower R₀ R₁ N := IsScalarTower.of_compHom R₀ R₁ N
    apply q₁.lTensor_injective_localization_tensor N'.subtype
    exact hQ₀ N (fun r hr n ↦ hN _ (Ideal.mem_map_of_mem _ hr) n) (N'.restrictScalars R₀)
  exact Module.Flat.of_lTensor_injective (S := Localization.AtPrime q₁) I₁
    (by simpa only [Ideal.jacobson_bot] using q₁.map_comap_le_jacobson_bot_localization_tensor)
    hQ (q₁.lTensor_injective_localization_tensor I₁.subtype hI₀)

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
  -- Choose finitely many generators of the tensor kernel and collect their coefficients.
  obtain ⟨Ξ, hΞ⟩ : (LinearMap.ker μ').FG := IsNoetherian.noetherian _
  have hV : ∀ ξ ∈ Ξ, ∃ T : Finset A, ∀ R₁ : Subalgebra R₀ A,
      (T : Set A) ⊆ R₁ →
      (Algebra.idealMap R₁ p₀).lTensor S₀ ξ = 0 := fun ξ hξ ↦
    p₀.exists_finset_lTensor_idealMap_eq_zero_of_injective (A := A)
      ((LinearMap.injective_lTensor_iff_injective_lTensor_restrictScalars S₀ _).mp
        (Module.Flat.lTensor_preserves_injective_linearMap
          (M := A ⊗[R₀] S₀) (p₀.map (algebraMap R₀ A)).subtype Subtype.val_injective)) (by
        have h : ξ ∈ LinearMap.ker μ' := hΞ ▸ Submodule.subset_span hξ
        rw [LinearMap.mem_ker, hμ'] at h
        exact (TensorProduct.rid R₀ S₀).map_eq_zero_iff.mp h)
  choose! T hT using hV
  set R₁ := Algebra.adjoin R₀ ((Ξ.biUnion T : Finset A) : Set A)
  have hR₁ : R₁.FG := Subalgebra.fg_adjoin_finset _
  have : IsNoetherianRing R₁ := isNoetherianRing_of_fg hR₁
  refine ⟨R₁, hR₁, this, ?_⟩
  -- The two contractions to the original coefficient algebra agree.
  set q₁ := prime.comap (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom
  have hq : q₁.comap (Algebra.TensorProduct.includeRight.toRingHom) = q₀ := by
    ext s
    simp [q₁, q₀, Ideal.mem_comap]
  -- Extend vanishing from the chosen generators to the whole kernel.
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
  simpa only [LinearMap.zero_apply] using
    (LinearMap.eqOn_span (f := AlgebraTensorModule.lTensor S₀ S₀ σ) (g := 0)
      (fun x hx ↦ hT x hx R₁ (subset_trans (Finset.subset_biUnion_of_mem T hx)
        Algebra.subset_adjoin)) hξ')

end Module

namespace Ideal

/-- Given a finite-type algebra over a Noetherian coefficient ring, a fibre-kernel bound
gives a single principal neighbourhood on which powers of its denominator kill the corresponding
kernels modulo every extended ideal. -/
theorem exists_notMem_forall_pow_mul_mem_map_of_tensor {R₀ A S₀ : Type u}
    [CommRing R₀] [CommRing A] [CommRing S₀] [Algebra R₀ A] [Algebra R₀ S₀]
    [IsNoetherianRing R₀] [Algebra.FiniteType R₀ S₀] [Module.Flat A (A ⊗[R₀] S₀)]
    (prime : Ideal (A ⊗[R₀] S₀)) [prime.IsPrime] (f t : S₀)
    (ht : (1 ⊗ₜ t : A ⊗[R₀] S₀) ∉ prime) {K : Type*} [CommRing K] [Algebra A K]
    (hK : RingHom.ker (algebraMap A K) = prime.comap (algebraMap A (A ⊗[R₀] S₀)))
    (hfib : ∀ x : (A ⊗[R₀] S₀) ⊗[A] K,
      (1 ⊗ₜ f : A ⊗[R₀] S₀) • x = 0 → (1 ⊗ₜ t : A ⊗[R₀] S₀) • x = 0) :
    ∃ g ∉ prime, ∀ (I : Ideal A) (x : A ⊗[R₀] S₀),
      (1 ⊗ₜ f) * x ∈ I.map (algebraMap A _) → ∃ n : ℕ, g ^ n * x ∈ I.map (algebraMap A _) := by
  classical
  obtain ⟨R₁, -, hR₁, hflat⟩ := prime.exists_fg_flat_localization_tensor (S₀ := S₀)
  set B := A ⊗[R₀] S₀
  set S₁ := R₁ ⊗[R₀] S₀
  let ι : S₁ →ₐ[R₀] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀)
  have hval : R₁.val = IsScalarTower.toAlgHom R₀ R₁ A := by
    ext x
    simp [IsScalarTower.toAlgHom_apply]
  have hι : Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀) = ι :=
    congrArg (Algebra.TensorProduct.map · (AlgHom.id R₀ S₀)) hval
  rw [hι] at hflat
  set q₁ := prime.comap ι.toRingHom
  set f₁ : S₁ := 1 ⊗ₜ f
  set t₁ : S₁ := 1 ⊗ₜ t
  have hιf : ι f₁ = 1 ⊗ₜ f := by
    simpa only [map_one, AlgHom.id_apply] using
      Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀) 1 f
  have hιt : ι t₁ = 1 ⊗ₜ t := by
    simpa only [map_one, AlgHom.id_apply] using
      Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀) 1 t
  have ht₁ : t₁ ∉ q₁ := by
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hιt]
    exact ht
  let : Algebra R₀ K := ((algebraMap A K).comp (algebraMap R₀ A)).toAlgebra
  have : IsScalarTower R₀ A K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R₀ R₁ K := IsScalarTower.subalgebra' R₀ A K R₁
  have H₁ := Algebra.TensorProduct.smul_eq_zero_imp_of_baseChange
    (A := A) K f₁ t₁ (by
      -- The tensor base-change map is the local abbreviation `ι`.
      change ∀ x : B ⊗[A] K,
        ι f₁ • x = 0 → ι t₁ • x = 0
      simpa only [hιf, hιt] using hfib)
  set p₁ := q₁.comap (algebraMap R₁ S₁)
  have hker : ∀ r : R₁, algebraMap R₁ K r = 0 ↔ r ∈ p₁ := by
    intro r
    rw [← RingHom.mem_ker, R₁.ker_algebraMap_eq_comap_comap_tensorProductMap_val prime hK, hι]
  have hfib₁ := q₁.mem_map_of_mul_mem_map_of_tensor hflat hker f₁ t₁ ht₁ H₁
  obtain ⟨g, hg, hP⟩ := Ideal.exists_notMem_forall_pow_smul_eq_zero q₁ f₁ hfib₁
  refine ⟨ι g, hg, fun I x hx ↦ ?_⟩
  exact Algebra.TensorProduct.exists_pow_map_mul_mem_map_of_universal_kernel f₁ g hP I x
    (by rwa [hιf])

end Ideal
