/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Algebra.Module.Injective.Cogenerator.Basic
public import TauCeti.Topology.Algebra.Module.Compact
public import TauCeti.Topology.Algebra.Module.PontryaginDual.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.MatlisDuality.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Topology.Algebra.Module.Submodule
import TauCeti.Topology.Algebra.Ring.Compact
import TauCeti.Topology.Maps.Strict.Module

/-!
# Compact–discrete Pontryagin duality for modules over a compact local ring

For a compact totally disconnected commutative local topological ring `R` and a discrete injective
`R`-module `E` with continuous `R`-action and `length_R(Hom_R(R ⧸ 𝔪, E)) = 1`,
`TauCeti.ModulePontryaginDual R E` gives an exact contravariant equivalence between discrete
`R`-modules with continuous `R`-action and compact `R`-modules (`TauCeti.IsCompactModule R`).

## References

* A. Brumer, *Pseudocompact algebras, profinite groups and class formations*, J. Algebra 4 (1966),
  §1.
* V. Paškūnas, *The image of Colmez's Montreal functor*, Publ. Math. IHÉS 118 (2013), §2.
-/

public section
noncomputable section

open Filter Topology

namespace TauCeti

universe u v w w'

namespace ModulePontryaginDual

section General

variable {R : Type u} {E : Type v}
  [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul R E]

omit [IsTopologicalAddGroup E] [ContinuousConstSMul R E] in
/-- When `E` is discrete, the kernel of every element of `ModulePontryaginDual R E M` is open. -/
theorem isOpen_ker [DiscreteTopology E] {M : Type w} [AddCommGroup M] [Module R M]
    [TopologicalSpace M] (φ : ModulePontryaginDual R E M) :
    IsOpen (LinearMap.ker φ.toContinuousLinearMap.toLinearMap : Set M) :=
  (isOpen_discrete {(0 : E)}).preimage (map_continuous φ)

/-- A surjective continuous linear map induces an injective dual map. -/
theorem pontryaginDualMap_injective_of_surjective {M N : Type*} [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [AddCommGroup N] [Module R N] [TopologicalSpace N]
    {f : M →L[R] N} (hf : Function.Surjective f) :
    Function.Injective (f.pontryaginDualMap (E := E)) := fun _ _ h ↦ ext fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y
  simpa only [ContinuousLinearMap.pontryaginDualMap_apply] using DFunLike.congr_fun h x

/-- An injective continuous linear map into a discrete module induces a surjective dual map when `E`
is injective. -/
theorem pontryaginDualMap_surjective_of_injective_of_discrete [Module.Injective R E] [Small.{v} R]
    {M N : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [AddCommGroup N] [Module R N]
    [TopologicalSpace N] [DiscreteTopology N] {f : M →L[R] N} (hf : Function.Injective f) :
    Function.Surjective (f.pontryaginDualMap (E := E)) := fun φ ↦ by
  obtain ⟨g, hg⟩ := Module.Injective.extension_property R E M N f.toLinearMap hf
    φ.toContinuousLinearMap.toLinearMap
  exact ⟨⟨⟨g, continuous_of_discreteTopology⟩⟩,
    ext fun x ↦ by
      simpa [ContinuousLinearMap.pontryaginDualMap_apply] using LinearMap.congr_fun hg x⟩

section ExactHelper

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁]
  [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂]
  [AddCommGroup M₃] [Module R M₃] [TopologicalSpace M₃]

private theorem exact_pontryaginDualMap_of_lift {f : M₁ →L[R] M₂} {g : M₂ →L[R] M₃}
    (hex : Function.Exact f.toLinearMap g.toLinearMap)
    (hlift : ∀ φ : ModulePontryaginDual R E M₂, f.pontryaginDualMap (E := E) φ = 0 →
      ∃ ψ : ModulePontryaginDual R E M₃, g.pontryaginDualMap (E := E) ψ = φ) :
    Function.Exact (g.pontryaginDualMap (E := E)).toLinearMap
      (f.pontryaginDualMap (E := E)).toLinearMap := by
  rw [LinearMap.exact_iff]; ext φ
  simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨hlift φ, fun ⟨ψ, hψ⟩ ↦ hψ ▸ ext fun x ↦ by
    have hgf : g (f x) = 0 := hex.apply_apply_eq_zero x
    simp [ContinuousLinearMap.pontryaginDualMap_apply, hgf]⟩

end ExactHelper

/-- Exactness of `ModulePontryaginDual R E` on continuous linear maps ending in a discrete module
when `E` is injective. -/
theorem exact_pontryaginDualMap_of_discrete [Module.Injective R E] [Small.{v} R] {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁]
    [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂]
    [AddCommGroup M₃] [Module R M₃] [TopologicalSpace M₃] [DiscreteTopology M₃]
    {f : M₁ →L[R] M₂} {g : M₂ →L[R] M₃} (hex : Function.Exact f.toLinearMap g.toLinearMap) :
    Function.Exact (g.pontryaginDualMap (E := E)).toLinearMap
      (f.pontryaginDualMap (E := E)).toLinearMap :=
  exact_pontryaginDualMap_of_lift hex fun φ hφ ↦ by
    have hφ' : φ.toContinuousLinearMap.toLinearMap ∘ₗ f.toLinearMap = 0 :=
      LinearMap.ext fun x ↦ by
        simpa [ContinuousLinearMap.pontryaginDualMap_apply] using DFunLike.congr_fun hφ x
    obtain ⟨ψ, hψ⟩ := Module.Injective.extension_property R E _ M₃
      (LinearMap.range g.toLinearMap).subtype (Submodule.subtype_injective _)
      (hex.liftRange φ.toContinuousLinearMap.toLinearMap hφ')
    refine ⟨⟨⟨ψ, continuous_of_discreteTopology⟩⟩, ext fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun hψ ⟨g.toLinearMap x, x, rfl⟩
    rw [LinearMap.comp_apply, Submodule.coe_subtype, hex.liftRange_apply] at hx
    simpa [ContinuousLinearMap.pontryaginDualMap_apply] using hx

end General

end ModulePontryaginDual

end TauCeti

/-- For a submodule `U` of `N`, a continuous functional lies in the range of
`U.mkQL.pontryaginDualMap` if and only if it vanishes on `U`. -/
theorem Submodule.mem_range_pontryaginDualMap_mkQL_iff {R : Type u} {E : Type v} {N : Type w}
    [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (U : Submodule R N) (φ : TauCeti.ModulePontryaginDual R E N) :
    φ ∈ LinearMap.range (U.mkQL.pontryaginDualMap (E := E)).toLinearMap ↔
      U ≤ LinearMap.ker φ.toContinuousLinearMap.toLinearMap := by
  refine ⟨fun ⟨ψ, hψ⟩ x hx ↦ by
      rw [← hψ]; simp [LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero U).mpr hx],
    fun hle ↦ ⟨⟨U.liftQL φ.toContinuousLinearMap hle⟩,
      TauCeti.ModulePontryaginDual.ext fun x ↦ by simp⟩⟩

namespace TauCeti

namespace ModulePontryaginDual

section General

variable {R : Type u} {E : Type v}
  [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul R E]

/-- **Colimit compatibility over open quotients**: when `E` is discrete, the images of
`(N ⧸ U)^∨ → N^∨` over open submodules `U` span `N^∨`. -/
theorem iSup_range_pontryaginDualMap_mkQL_eq_top [DiscreteTopology E] {N : Type w}
    [AddCommGroup N] [Module R N] [TopologicalSpace N] :
    ⨆ U : {U : Submodule R N // IsOpen (U : Set N)},
      LinearMap.range (U.val.mkQL.pontryaginDualMap (E := E)).toLinearMap = ⊤ :=
  eq_top_iff.mpr fun φ _ ↦
    Submodule.mem_iSup_of_mem ⟨LinearMap.ker φ.toContinuousLinearMap.toLinearMap, isOpen_ker φ⟩
      ((Submodule.mem_range_pontryaginDualMap_mkQL_iff _ φ).mpr le_rfl)

/-- **Inverse-limit compatibility over finitely generated submodules**: a compatible family of
elements in `K^∨` for finitely generated submodules `K` of a discrete module `M` comes from a
unique element of `M^∨`. -/
theorem existsUnique_forall_restrict_fg_eq {M : Type w} [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [DiscreteTopology M]
    (φ : ∀ K : {K : Submodule R M // K.FG}, ModulePontryaginDual R E K.val)
    (hφ : ∀ ⦃K K' : {K : Submodule R M // K.FG}⦄ (h : K.val ≤ K'.val) (x : K.val),
      φ K' ⟨x.val, h x.property⟩ = φ K x) :
    ∃! ψ : ModulePontryaginDual R E M,
      ∀ K, K.val.subtypeL.pontryaginDualMap (E := E) ψ = φ K := by
  classical
  have hφ' : ∀ (K K' : {K : Submodule R M // K.FG}) (h : K ≤ K') (x : K.val),
      (φ K').toContinuousLinearMap.toLinearMap (Submodule.inclusion h x) =
        (φ K).toContinuousLinearMap.toLinearMap x :=
    fun _ _ h x ↦ hφ h x
  let fLim := Module.DirectLimit.lift R {K : Submodule R M // K.FG} (fun K ↦ K.val)
    (fun ⦃_ _⦄ h ↦ Submodule.inclusion h)
    (fun K ↦ (φ K).toContinuousLinearMap.toLinearMap) hφ'
  let f : M →ₗ[R] E := fLim.comp (Submodule.FG.directLimit R M).symm.toLinearMap
  have hof (K : {K : Submodule R M // K.FG}) (x : K.val) :
      Submodule.FG.directLimit R M
        (Module.DirectLimit.of R {K : Submodule R M // K.FG} (fun K ↦ K.val)
          (fun ⦃_ _⦄ h ↦ Submodule.inclusion h) K x) = K.val.subtype x := by
    dsimp only [Submodule.FG.directLimit]
    exact (LinearEquiv.ofBijective_apply _ _).trans <|
      Module.DirectLimit.lift_of
        (G := fun K : {K : Submodule R M // K.FG} ↦ K.val)
        (f := fun ⦃_ _⦄ h ↦ Submodule.inclusion h)
        (fun P ↦ P.val.subtype) _ x
  have hof_symm (K : {K : Submodule R M // K.FG}) (x : K.val) :
      (Submodule.FG.directLimit R M).symm (K.val.subtype x) =
        Module.DirectLimit.of R {K : Submodule R M // K.FG} (fun K ↦ K.val)
          (fun ⦃_ _⦄ h ↦ Submodule.inclusion h) K x :=
    (Submodule.FG.directLimit R M).symm_apply_eq.mpr (hof K x).symm
  refine ⟨(equivLinearMap R E M).symm f, fun K ↦ ext fun x ↦ ?_, fun ψ' hψ' ↦ ?_⟩
  · simp only [equivLinearMap_symm_apply, ContinuousLinearMap.pontryaginDualMap_apply,
      Submodule.subtypeL_apply, f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← Submodule.subtype_apply, hof_symm K x]
    exact Module.DirectLimit.lift_of _ hφ' x
  · refine (equivLinearMap R E M).injective <| LinearMap.ext fun x ↦ ?_
    have hcomp : (equivLinearMap R E M ψ').comp (Submodule.FG.directLimit R M).toLinearMap =
        fLim := Module.DirectLimit.hom_ext fun K ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hof K z]
      have h1 : fLim (Module.DirectLimit.of R {K : Submodule R M // K.FG} (fun K ↦ K.val)
          (fun ⦃_ _⦄ h ↦ Submodule.inclusion h) K z) = (φ K) z :=
        Module.DirectLimit.lift_of _ hφ' z
      rw [h1]
      simpa [ContinuousLinearMap.pontryaginDualMap_apply] using
        DFunLike.congr_fun (hψ' K) z
    simpa [f] using LinearMap.congr_fun hcomp ((Submodule.FG.directLimit R M).symm x)

private def discreteEquivMatlisDual (R : Type u) (E : Type v) (M : Type w)
    [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [DiscreteTopology M] :
    ModulePontryaginDual R E M ≃ₗ[R] MatlisDual R E M :=
  (equivLinearMap R E M).trans (MatlisDual.equivLinearMap R E M).symm

/-- When `E` is an injective `R`-module such that `R ⧸ 𝔪 →ₗ[R] E` is nontrivial for every maximal
ideal `𝔪`, a discrete module is subsingleton iff its Pontryagin dual is subsingleton. -/
theorem subsingleton_iff_of_discrete [Module.Injective R E] [Small.{v} R]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M] :
    Subsingleton (ModulePontryaginDual R E M) ↔ Subsingleton M :=
  (discreteEquivMatlisDual R E M).toEquiv.subsingleton_congr.trans
    (subsingleton_matlisDual_iff hE)

/-- Full faithfulness of `ContinuousLinearMap.pontryaginDualMap` follows directly from continuous
biduality equivalences. -/
private theorem pontryaginDualMap_bijective_of_evalEquiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁]
    [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂]
    (e₁ : M₁ ≃L[R] ModulePontryaginDual R E (ModulePontryaginDual R E M₁))
    (e₂ : M₂ ≃L[R] ModulePontryaginDual R E (ModulePontryaginDual R E M₂))
    (he₁ : ∀ x φ, e₁ x φ = φ x) (he₂ : ∀ x φ, e₂ x φ = φ x) :
    Function.Bijective
      (ContinuousLinearMap.pontryaginDualMap (R := R) (E := E) (M := M₁) (N := M₂)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun g ↦
    e₂.symm.toContinuousLinearMap.comp
      ((g.pontryaginDualMap (E := E)).comp e₁.toContinuousLinearMap),
    fun f ↦ ContinuousLinearMap.ext fun x ↦ e₂.injective <| by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e₂.apply_symm_apply]
      exact ext fun φ ↦ by simp [he₁, he₂],
    fun g ↦ ContinuousLinearMap.ext fun φ ↦ ext fun x ↦ by
      simp only [ContinuousLinearMap.pontryaginDualMap_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
      rw [← he₂ _ φ, e₂.apply_symm_apply, ContinuousLinearMap.pontryaginDualMap_apply, he₁]⟩

end General

section CompactExact

variable {R : Type u} {E : Type v}
  [CommRing R] [TopologicalSpace R] [CompactSpace R]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [DiscreteTopology E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul R E] [Module.Injective R E] [Small.{v} R]

/-- Over a compact ring `R` and a discrete injective `R`-module `E` with continuous operations, an
injective continuous linear map between compact `R`-modules induces a surjective dual map. -/
theorem pontryaginDualMap_surjective_of_injective_of_compact {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module R N₁] [TopologicalSpace N₁]
    [AddCommGroup N₂] [Module R N₂] [TopologicalSpace N₂]
    (hN₁ : IsCompactModule R N₁) (hN₂ : IsCompactModule R N₂)
    {f : N₁ →L[R] N₂} (hf : Function.Injective f) :
    Function.Surjective (f.pontryaginDualMap (E := E)) := by
  have := hN₁.compactSpace; have := hN₂.t2Space
  have := hN₂.isTopologicalAddGroup; have := hN₂.isLinearTopology
  intro φ
  let K := LinearMap.ker φ.toContinuousLinearMap.toLinearMap
  have hfK : IsClosed (f '' (K : Set N₁)ᶜ) :=
    ((isOpen_ker φ).isClosed_compl.isCompact.image f.continuous).isClosed
  have h0 : (0 : N₂) ∈ (f '' (K : Set N₁)ᶜ)ᶜ := fun ⟨x, hx, hfx⟩ ↦
    hx (hf (hfx.trans (map_zero f).symm) ▸ K.zero_mem)
  obtain ⟨U, hUopen, hUsub⟩ := (IsLinearTopology.hasBasis_open_submodule R (M := N₂)).mem_iff.mp
    (hfK.isOpen_compl.mem_nhds h0)
  have hcomap : U.comap f.toLinearMap ≤ K := fun x hx ↦ by_contra fun hxK ↦ hUsub hx ⟨x, hxK, rfl⟩
  let fbar := Submodule.mapQ (U.comap f.toLinearMap) U f.toLinearMap le_rfl
  have hfbar : Function.Injective fbar := by
    rw [← LinearMap.ker_eq_bot]
    dsimp only [fbar]
    rw [Submodule.ker_mapQ, Submodule.mkQ_map_self]
  obtain ⟨ψbar, hψbar⟩ := Module.Injective.extension_property R E _ _ fbar hfbar
    ((U.comap f.toLinearMap).liftQ φ.toContinuousLinearMap.toLinearMap hcomap)
  have : DiscreteTopology (N₂ ⧸ U) := Submodule.Quotient.discreteTopology_of_isOpen U hUopen
  exact ⟨U.mkQL.pontryaginDualMap (E := E) ⟨⟨ψbar, continuous_of_discreteTopology⟩⟩, ext fun x ↦ by
    simpa [fbar, ContinuousLinearMap.pontryaginDualMap_apply] using
      LinearMap.congr_fun hψbar (Submodule.Quotient.mk x)⟩

/-- Exactness of `ModulePontryaginDual R E` on compact `R`-modules when `R` is compact and `E` is
discrete and injective with continuous operations. -/
theorem exact_pontryaginDualMap_of_compact {N₁ N₂ N₃ : Type*}
    [AddCommGroup N₁] [Module R N₁] [TopologicalSpace N₁]
    [AddCommGroup N₂] [Module R N₂] [TopologicalSpace N₂]
    [AddCommGroup N₃] [Module R N₃] [TopologicalSpace N₃]
    (hN₂ : IsCompactModule R N₂) (hN₃ : IsCompactModule R N₃)
    {f : N₁ →L[R] N₂} {g : N₂ →L[R] N₃} (hex : Function.Exact f.toLinearMap g.toLinearMap) :
    Function.Exact (g.pontryaginDualMap (E := E)).toLinearMap
      (f.pontryaginDualMap (E := E)).toLinearMap :=
  exact_pontryaginDualMap_of_lift hex fun φ hφ ↦ by
    have := hN₂.compactSpace; have := hN₃.t2Space; have := hN₃.isTopologicalAddGroup
    have := hN₃.continuousSMul; have := hN₃.totallyDisconnectedSpace
    have hφ' : φ.toContinuousLinearMap.toLinearMap ∘ₗ f.toLinearMap = 0 :=
      LinearMap.ext fun x ↦ by
        simpa [ContinuousLinearMap.pontryaginDualMap_apply] using DFunLike.congr_fun hφ x
    let K := LinearMap.range g.toLinearMap
    let ψ₀ := hex.liftRange φ.toContinuousLinearMap.toLinearMap hφ'
    have hg'_surj : Function.Surjective g.rangeRestrict := by
      simpa only [← ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.toLinearMap_rangeRestrict] using
        g.toLinearMap.surjective_rangeRestrict
    have hcomp : ψ₀ ∘ g.rangeRestrict = φ := funext (hex.liftRange_apply _ hφ')
    have hψ₀_cont : Continuous ψ₀ :=
      (g.rangeRestrict.continuous.isClosedMap.isQuotientMap
        g.rangeRestrict.continuous hg'_surj).continuous_iff.mpr <| by
        rw [hcomp]; exact map_continuous φ
    have hKmod : IsCompactModule R K :=
      ⟨inferInstance, inferInstance,
        ⟨Set.image_univ_of_surjective hg'_surj ▸ isCompact_univ.image g.rangeRestrict.continuous⟩,
        inferInstance⟩
    obtain ⟨ψ, hψ⟩ := pontryaginDualMap_surjective_of_injective_of_compact (E := E) hKmod hN₃
      (f := K.subtypeL) (Submodule.subtype_injective K) ⟨⟨ψ₀, hψ₀_cont⟩⟩
    refine ⟨ψ, ext fun x ↦ ?_⟩
    have hψg : ψ (g x) = ψ₀ (g.rangeRestrict x) := by
      have h1 := DFunLike.congr_fun hψ (g.rangeRestrict x)
      rw [ContinuousLinearMap.pontryaginDualMap_apply, Submodule.subtypeL_apply] at h1
      exact h1
    have hcomp' := LinearMap.congr_fun (hex.liftRange_comp_rangeRestrict _ hφ') x
    rw [LinearMap.comp_apply, ← ContinuousLinearMap.toLinearMap_rangeRestrict] at hcomp'
    rw [ContinuousLinearMap.pontryaginDualMap_apply]
    exact hψg.trans hcomp'

omit [DiscreteTopology E] in
/-- When `E` is an injective `R`-module such that `R ⧸ 𝔪 →ₗ[R] E` is nontrivial for every maximal
ideal `𝔪`, every nonzero element of a compact module is detected by a continuous functional into
`E`. -/
theorem exists_apply_ne_zero_of_compact
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (hN : IsCompactModule R N) {x : N} (hx : x ≠ 0) :
    ∃ φ : ModulePontryaginDual R E N, φ x ≠ 0 := by
  have ⟨U, hUopen, hxU⟩ : ∃ U : Submodule R N, IsOpen (U : Set N) ∧ x ∉ U := by
    by_contra h; push Not at h; exact hx (hN.eq_zero_of_forall_mem_of_isOpen h)
  have := hN.isTopologicalAddGroup
  have := Submodule.Quotient.discreteTopology_of_isOpen U hUopen
  obtain ⟨ψ, hψ⟩ := exists_apply_ne_zero_of_forall_isMaximal hE
    (m := U.mkQ x) (by rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero])
  exact ⟨U.mkQL.pontryaginDualMap (E := E) ⟨⟨ψ, continuous_of_discreteTopology⟩⟩, by
    simpa [ContinuousLinearMap.pontryaginDualMap_apply] using hψ⟩

omit [DiscreteTopology E] in
/-- When `E` is an injective `R`-module such that `R ⧸ 𝔪 →ₗ[R] E` is nontrivial for every maximal
ideal `𝔪`, a compact module is subsingleton iff its Pontryagin dual is subsingleton. -/
theorem subsingleton_iff_of_compact
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] (hN : IsCompactModule R N) :
    Subsingleton (ModulePontryaginDual R E N) ↔ Subsingleton N := by
  refine ⟨fun h ↦ ⟨fun x y ↦ by_contra fun hxy ↦ ?_⟩,
    fun _ ↦ ⟨fun _ _ ↦ ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩⟩
  obtain ⟨φ, hφ⟩ := exists_apply_ne_zero_of_compact hE hN (sub_ne_zero.mpr hxy)
  exact hφ (by rw [Subsingleton.elim φ 0, zero_apply])

variable (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)
include hE

omit [TopologicalSpace R] [CompactSpace R] [DiscreteTopology E] in
/-- Every `R`-linear functional on the Pontryagin dual of a finite discrete `R`-module is evaluation
at an element of the module. -/
private theorem exists_eval_eq_of_finite_discrete {N : Type*}
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N] [Finite N]
    (Ψ : ModulePontryaginDual R E N →ₗ[R] E) :
    ∃ x : N, ∀ ψ : ModulePontryaginDual R E N, ψ x = Ψ ψ := by
  obtain ⟨x, hx⟩ := (bijective_applyₗ_of_forall_isMaximal hE isFiniteLength_of_finiteUnderlying).2
    (Ψ ∘ₗ (equivLinearMap R E N).symm.toLinearMap)
  exact ⟨x, fun ψ ↦ by
    simpa [LinearMap.applyₗ_apply_apply] using LinearMap.congr_fun hx (equivLinearMap R E N ψ)⟩

omit [CompactSpace R] [DiscreteTopology E] in
/-- Compatibility of finite-quotient biduality witnesses under `Submodule.factor` along open
submodules of a compact `R`-module. -/
private theorem factor_eval_witness_of_compact {N : Type w} [AddCommGroup N] [Module R N]
    [TopologicalSpace N] (hN : IsCompactModule R N)
    (Φ : ModulePontryaginDual R E (ModulePontryaginDual R E N))
    {U V : {U : Submodule R N // IsOpen (U : Set N)}} (h : U.val ≤ V.val)
    {xU : N ⧸ U.val} {xV : N ⧸ V.val}
    (hxU : ∀ ψ : ModulePontryaginDual R E (N ⧸ U.val),
      ψ xU = Φ (U.val.mkQL.pontryaginDualMap (E := E) ψ))
    (hxV : ∀ ψ : ModulePontryaginDual R E (N ⧸ V.val),
      ψ xV = Φ (V.val.mkQL.pontryaginDualMap (E := E) ψ)) :
    Submodule.factor h xU = xV := by
  have := hN.isTopologicalAddGroup
  have := Submodule.Quotient.discreteTopology_of_isOpen U.val U.property
  have := Submodule.Quotient.discreteTopology_of_isOpen V.val V.property
  refine injective_applyₗ_of_forall_isMaximal (nontrivial_linearMap_of_isMaximal hE) <|
    LinearMap.ext fun f ↦ ?_
  let ψ := (equivLinearMap R E (N ⧸ V.val)).symm f
  let fL : (N ⧸ U.val) →L[R] (N ⧸ V.val) :=
    ⟨Submodule.factor h, continuous_of_discreteTopology⟩
  have hcomp : U.val.mkQL.pontryaginDualMap (E := E) (fL.pontryaginDualMap (E := E) ψ) =
      V.val.mkQL.pontryaginDualMap (E := E) ψ := ext fun x ↦ by
    simp only [ContinuousLinearMap.pontryaginDualMap_apply, Submodule.mkQL_apply, fL,
      ContinuousLinearMap.coe_mk']
    exact congrArg ψ (Submodule.factor_mk h x)
  calc
    LinearMap.applyₗ (Submodule.factor h xU) f
      = (fL.pontryaginDualMap (E := E) ψ) xU := by
          simp [fL, ψ, LinearMap.applyₗ_apply_apply]
    _ = Φ (U.val.mkQL.pontryaginDualMap (E := E) (fL.pontryaginDualMap (E := E) ψ)) :=
        hxU (fL.pontryaginDualMap (E := E) ψ)
    _ = Φ (V.val.mkQL.pontryaginDualMap (E := E) ψ) := by rw [hcomp]
    _ = ψ xV := (hxV ψ).symm
    _ = LinearMap.applyₗ xV f := by simp [ψ, LinearMap.applyₗ_apply_apply]

omit [DiscreteTopology E] in
/-- Evaluation `N → (N^∨)^∨` is injective for every compact `R`-module `N`. -/
private theorem injective_eval_of_compact {N : Type w} [AddCommGroup N] [Module R N]
    [TopologicalSpace N] (hN : IsCompactModule R N) :
    Function.Injective (eval R E N) := fun x y hxy ↦ by_contra fun hne ↦ by
  obtain ⟨φ, hφ⟩ := exists_apply_ne_zero_of_compact (nontrivial_linearMap_of_isMaximal hE) hN
    (sub_ne_zero.mpr hne)
  exact hφ (by rw [map_sub, sub_eq_zero]; simpa [eval_apply] using DFunLike.congr_fun hxy φ)

/-- Evaluation `N → (N^∨)^∨` is surjective for every compact `R`-module `N`: finite-quotient
witnesses glue via `IsCompactModule.existsUnique_forall_mkQ_eq`. -/
private theorem surjective_eval_of_compact {N : Type w} [AddCommGroup N] [Module R N]
    [TopologicalSpace N] (hN : IsCompactModule R N) :
    Function.Surjective (eval R E N) := fun Φ ↦ by
  have := hN.compactSpace; have := hN.isTopologicalAddGroup
  choose xU hxU using fun U : {U : Submodule R N // IsOpen (U : Set N)} ↦ by
    have := Submodule.Quotient.discreteTopology_of_isOpen U.val U.property
    have : Finite (N ⧸ U.val) :=
      AddSubgroup.quotient_finite_of_isOpen U.val.toAddSubgroup U.property
    exact exists_eval_eq_of_finite_discrete hE
      (Φ.toContinuousLinearMap.toLinearMap ∘ₗ
        (U.val.mkQL.pontryaginDualMap (E := E)).toLinearMap)
  have hcompat ⦃U V : {U : Submodule R N // IsOpen (U : Set N)}⦄ (h : U.val ≤ V.val) :
      Submodule.factor h (xU U) = xU V :=
    factor_eval_witness_of_compact hE hN Φ h (hxU U) (hxU V)
  obtain ⟨x, hx, -⟩ := hN.existsUnique_forall_mkQ_eq xU hcompat
  refine ⟨x, ext fun φ ↦ ?_⟩
  let U : {U : Submodule R N // IsOpen (U : Set N)} := ⟨_, isOpen_ker φ⟩
  obtain ⟨ψ, hψ⟩ := (U.val.mem_range_pontryaginDualMap_mkQL_iff (E := E) φ).mpr le_rfl
  rw [eval_apply, ← hψ]
  simpa [hx U] using hxU U ψ

/-- **Biduality for compact `R`-modules**: the canonical continuous `R`-linear equivalence
`x ↦ (φ ↦ φ x)` from a compact `R`-module `N` to its double dual `(N^∨)^∨`. -/
def evalEquivOfCompact {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (hN : IsCompactModule R N) : N ≃L[R] ModulePontryaginDual R E (ModulePontryaginDual R E N) :=
  have := hN.compactSpace
  let e := LinearEquiv.ofBijective (eval R E N)
    ⟨injective_eval_of_compact hE hN, surjective_eval_of_compact hE hN⟩
  let eh := (continuous_eval_of_compact (R := R) (E := E) (M := N)).homeoOfEquivCompactToT2
    (f := e.toEquiv)
  ⟨e, eh.continuous_toFun, eh.continuous_invFun⟩
@[simp] theorem evalEquivOfCompact_apply {N : Type w} [AddCommGroup N] [Module R N]
    [TopologicalSpace N] (hN : IsCompactModule R N) (x : N) (φ : ModulePontryaginDual R E N) :
    evalEquivOfCompact hE hN x φ = φ x := eval_apply x φ

/-- Naturality of `evalEquivOfCompact` under continuous linear maps. -/
theorem evalEquivOfCompact_comp {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module R N₁] [TopologicalSpace N₁]
    [AddCommGroup N₂] [Module R N₂] [TopologicalSpace N₂]
    (hN₁ : IsCompactModule R N₁) (hN₂ : IsCompactModule R N₂) (f : N₁ →L[R] N₂) :
    (evalEquivOfCompact (E := E) hE hN₂).toContinuousLinearMap.comp f =
      ((f.pontryaginDualMap (E := E)).pontryaginDualMap (E := E)).comp
        (evalEquivOfCompact (E := E) hE hN₁).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun x ↦ ext fun φ ↦ by simp

/-- **Full faithfulness on compact modules**: `ContinuousLinearMap.pontryaginDualMap` is a
bijection on continuous linear maps between compact `R`-modules. -/
theorem pontryaginDualMap_bijective_of_compact {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module R N₁] [TopologicalSpace N₁]
    [AddCommGroup N₂] [Module R N₂] [TopologicalSpace N₂]
    (hN₁ : IsCompactModule R N₁) (hN₂ : IsCompactModule R N₂) :
    Function.Bijective
      (ContinuousLinearMap.pontryaginDualMap (R := R) (E := E) (M := N₁) (N := N₂)) :=
  pontryaginDualMap_bijective_of_evalEquiv (evalEquivOfCompact hE hN₁) (evalEquivOfCompact hE hN₂)
    (evalEquivOfCompact_apply hE hN₁) (evalEquivOfCompact_apply hE hN₂)

end CompactExact

section CompactLocalRing

variable {R : Type u} {E : Type v}
  [CommRing R] [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [DiscreteTopology E]
  [ContinuousSMul R E] [Module.Injective R E] [Small.{v} R]

variable (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)
include hE

omit [TopologicalSpace E] [DiscreteTopology E] [ContinuousSMul R E] in
/-- Over a compact totally disconnected commutative local topological ring `R` and an injective
cogenerator `E` with `length_R(Hom_R(R ⧸ 𝔪, E)) = 1`, the `I`-torsion in `E` is finite for every
open ideal `I` of `R`. -/
theorem finite_torsionBySet_of_isOpen {I : Ideal R} (hI : IsOpen (I : Set R)) :
    Finite (Submodule.torsionBySet R E (I : Set R)) := by
  have : Finite (R ⧸ I) := AddSubgroup.quotient_finite_of_isOpen I.toAddSubgroup hI
  exact (isFiniteLength_torsionBySet hE I isFiniteLength_of_finiteUnderlying).finite

section SingleDiscrete

variable {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul R M]

/-- Over a compact totally disconnected commutative local topological ring `R` and a discrete
injective cogenerator `E` with continuous `R`-action and `length_R(Hom_R(R ⧸ 𝔪, E)) = 1`, the dual
of a discrete module with continuous `R`-action is a compact `R`-module. -/
theorem isCompactModule_dual_of_discrete : IsCompactModule R (ModulePontryaginDual R E M) := by
  let T (m : M) : Type v := Submodule.torsionBySet R E (Ideal.torsionOf R M m : Set R)
  let ι : ModulePontryaginDual R E M → ∀ m : M, T m := fun φ m ↦
    ⟨φ m, (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨r, hr⟩ ↦ by
      have hrm : r • m = 0 := (Ideal.mem_torsionOf_iff m r).mp hr
      dsimp only
      rw [← map_smul, hrm, map_zero]⟩
  let valPi : (∀ m : M, T m) → M → E := fun f m ↦ (f m : E)
  have hvalPi : IsEmbedding valPi := .piMap fun _ ↦ .subtypeVal
  have hcoe : IsClosedEmbedding (valPi ∘ ι) := isClosedEmbedding_coe (R := R) (E := E) (M := M)
  have hclosed : IsClosedEmbedding ι := IsClosedEmbedding.of_comp hvalPi hcoe
  have (m : M) : CompactSpace (T m) :=
    have := finite_torsionBySet_of_isOpen hE (isOpen_torsionOf m); Finite.compactSpace
  have (m : M) : TotallyDisconnectedSpace (T m) :=
    inferInstanceAs (TotallyDisconnectedSpace {x : E // _})
  exact ⟨inferInstance, inferInstance, hclosed.compactSpace,
    hclosed.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

omit [IsLocalRing R] [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R]
  [ContinuousSMul R M] in
/-- Evaluation `M → (M^∨)^∨` is injective for every discrete `R`-module `M`. -/
private theorem injective_eval_of_discrete : Function.Injective (eval R E M) := fun x y hxy ↦
  MatlisDual.injective_evalₗ (R := R) (E := E) (N := M) (nontrivial_linearMap_of_isMaximal hE) <|
    MatlisDual.ext fun f ↦ by
      simpa [MatlisDual.evalₗ_apply, discreteEquivMatlisDual] using
        DFunLike.congr_fun hxy ((discreteEquivMatlisDual R E M).symm f)

omit [IsLocalRing R] [IsTopologicalRing R] [TotallyDisconnectedSpace R] in
/-- Evaluation `M → (M^∨)^∨` is surjective for every discrete `R`-module `M` with continuous
`R`-action. -/
private theorem surjective_eval_of_discrete : Function.Surjective (eval R E M) := fun Φ ↦ by
  obtain ⟨U, hUopen, hUeq⟩ :=
    (isEmbedding_coe (R := R) (E := E) (M := M)).isInducing.isOpen_iff.mp (isOpen_ker Φ)
  have h0_mem : (0 : ModulePontryaginDual R E M) ∈ (⇑) ⁻¹' U := by
    rw [hUeq]; exact Submodule.zero_mem _
  obtain ⟨s, V, hV, hsub⟩ := isOpen_pi_iff.mp hUopen 0 h0_mem
  let M₀ := Submodule.span R (s : Set M)
  have : Finite M₀ := (Submodule.fg_span s.finite_toSet).finite_of_discrete
  have hker : LinearMap.ker (M₀.subtypeL.pontryaginDualMap (E := E)).toLinearMap ≤
      LinearMap.ker Φ.toContinuousLinearMap.toLinearMap := fun φ hφ ↦ by
    rw [← SetLike.mem_coe, ← hUeq]
    exact hsub fun m hm ↦ by
      have hφm : φ m = 0 := by
        simpa [ContinuousLinearMap.pontryaginDualMap_apply] using
          DFunLike.congr_fun hφ ⟨m, Submodule.subset_span hm⟩
      rw [hφm]; exact (hV m hm).right
  let Φ₀ : ModulePontryaginDual R E M₀ →ₗ[R] E :=
    (M₀.subtypeL.pontryaginDualMap (E := E)).toLinearMap.liftOfSurjective
      (pontryaginDualMap_surjective_of_injective_of_discrete (Submodule.subtype_injective M₀))
      ⟨Φ.toContinuousLinearMap.toLinearMap, hker⟩
  obtain ⟨x₀, hx₀⟩ := exists_eval_eq_of_finite_discrete hE Φ₀
  refine ⟨x₀.val, ext fun φ ↦ ?_⟩
  have hx := hx₀ (M₀.subtypeL.pontryaginDualMap (E := E) φ)
  rw [ContinuousLinearMap.pontryaginDualMap_apply, Submodule.subtypeL_apply] at hx
  rw [eval_apply, hx]
  exact LinearMap.equivOfSurjective_apply
    (pontryaginDualMap_surjective_of_injective_of_discrete (Submodule.subtype_injective M₀))
    hker (m := φ)

/-- **Biduality for discrete modules with continuous `R`-action**: `M ≃L[R] (M^∨)^∨`. -/
def evalEquivOfDiscrete : M ≃L[R] ModulePontryaginDual R E (ModulePontryaginDual R E M) :=
  have := (isCompactModule_dual_of_discrete hE (M := M)).compactSpace
  ⟨LinearEquiv.ofBijective (eval R E M)
      ⟨injective_eval_of_discrete hE, surjective_eval_of_discrete hE⟩,
    continuous_eval_of_discrete, continuous_of_discreteTopology⟩
@[simp] theorem evalEquivOfDiscrete_apply (x : M) (φ : ModulePontryaginDual R E M) :
    evalEquivOfDiscrete hE x φ = φ x := eval_apply x φ

end SingleDiscrete

/-- Naturality of `evalEquivOfDiscrete` under continuous linear maps. -/
theorem evalEquivOfDiscrete_comp {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [ContinuousSMul R M₁]
    [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [ContinuousSMul R M₂] (f : M₁ →L[R] M₂) :
    (evalEquivOfDiscrete (R := R) (E := E) hE (M := M₂)).toContinuousLinearMap.comp f =
      ((f.pontryaginDualMap (E := E)).pontryaginDualMap (E := E)).comp
        (evalEquivOfDiscrete (R := R) (E := E) hE (M := M₁)).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun x ↦ ext fun φ ↦ by simp

/-- **Full faithfulness on discrete modules**: `ContinuousLinearMap.pontryaginDualMap` is a
bijection on continuous linear maps between discrete `R`-modules with continuous `R`-action. -/
theorem pontryaginDualMap_bijective_of_discrete {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [ContinuousSMul R M₁]
    [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [ContinuousSMul R M₂] :
    Function.Bijective
      (ContinuousLinearMap.pontryaginDualMap (R := R) (E := E) (M := M₁) (N := M₂)) :=
  pontryaginDualMap_bijective_of_evalEquiv (evalEquivOfDiscrete hE) (evalEquivOfDiscrete hE)
    (evalEquivOfDiscrete_apply hE) (evalEquivOfDiscrete_apply hE)

end CompactLocalRing

end ModulePontryaginDual

end TauCeti

section SubmoduleQuotientEquiv

open TauCeti TauCeti.ModulePontryaginDual

/-- **Quotient identification on duals of discrete modules**:
`M^∨ ⧸ ker(M^∨ → M₀^∨) ≃L[R] M₀^∨`. -/
def Submodule.quotKerPontryaginDualMapSubtypeEquiv {R : Type u} {E : Type v} {M : Type w}
    [CommRing R] [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [DiscreteTopology E]
    [ContinuousSMul R E] [Module.Injective R E] [Small.{v} R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul R M]
    (M₀ : Submodule R M)
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    (ModulePontryaginDual R E M ⧸
      LinearMap.ker (M₀.subtypeL.pontryaginDualMap (E := E)).toLinearMap) ≃L[R]
      ModulePontryaginDual R E M₀ :=
  have := (isCompactModule_dual_of_discrete hE (M := M)).compactSpace
  let f := (M₀.subtypeL.pontryaginDualMap (E := E)).toLinearMap
  have hfcont : Continuous f := (M₀.subtypeL.pontryaginDualMap (E := E)).continuous
  have hf : Topology.IsStrictMap f := hfcont.isClosedMap.isStrictMap hfcont
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr
      (pontryaginDualMap_surjective_of_injective_of_discrete (Submodule.subtype_injective M₀))
  ((ContinuousLinearEquiv.quotKerEquivRange hf).trans
    (ContinuousLinearEquiv.ofEq _ _ hrange)).trans Submodule.topContEquiv

@[simp] theorem Submodule.quotKerPontryaginDualMapSubtypeEquiv_mk {R : Type u} {E : Type v}
    {M : Type w} [CommRing R] [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [DiscreteTopology E]
    [ContinuousSMul R E] [Module.Injective R E] [Small.{v} R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul R M]
    (M₀ : Submodule R M)
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)
    (φ : ModulePontryaginDual R E M) :
    M₀.quotKerPontryaginDualMapSubtypeEquiv hE (Submodule.Quotient.mk φ) =
      M₀.subtypeL.pontryaginDualMap (E := E) φ := by
  simp [Submodule.quotKerPontryaginDualMapSubtypeEquiv]

end SubmoduleQuotientEquiv
