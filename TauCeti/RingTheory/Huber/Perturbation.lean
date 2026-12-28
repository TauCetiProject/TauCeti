/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.OpenMapping
public import TauCeti.Topology.Algebra.Module.Bounded

import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
import TauCeti.Topology.Algebra.Nonarchimedean.Pi

/-!
# Small perturbations of surjections over a Tate ring

A continuous surjective linear map from a complete nonarchimedean module over a
Tate ring to a Hausdorff Baire module stays surjective under small perturbations. So a finite
generating family of a Hausdorff Baire module over a complete Tate ring stays generating when its
members move a little. These are analogues over a Tate ring of Kiehl's Lemma 1.3: smallness is
expressed by a neighbourhood of `0` instead of a norm bound.

## Main results

* `LinearMap.exists_mem_nhds_forall_surjective_sub`: for a surjection `f` as above and a bounded
  neighbourhood `S` of `0`, the map `f - ε` is surjective for each linear `ε` which sends `S` into a
  suitable neighbourhood of `0`.
* `TauCeti.Huber.IsTateRing.eventually_span_range_eq_top`: over a complete Tate ring, a family
  close to a finite generating family of a Hausdorff Baire module generates.

## References

* R. Kiehl, *Der Endlichkeitssatz für eigentliche Abbildungen in der nichtarchimedischen
  Funktionentheorie*, Invent. Math. 2 (1967), 191–214, §1, Lemma 1.3, p. 198.
-/

public section

open Filter Set Pointwise TauCeti.Huber
open scoped Topology

namespace LinearMap

variable {A M N : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
  [NonarchimedeanAddGroup M] [Module A M] [ContinuousSMul A M]
  [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T0Space N] [BaireSpace N]
  [Module A N] [ContinuousConstSMul A N]

/-- **Surjectivity is stable under small perturbations over a Tate ring**: let `f : M → N` be a
continuous surjective linear map and `S` a bounded neighbourhood of `0` in `M`. There is a
neighbourhood `U` of `0` in `N` such that `f - ε` is surjective for each linear `ε` with
`ε '' S ⊆ U`. No continuity assumption on `ε` is required. -/
theorem exists_mem_nhds_forall_surjective_sub (f : M →ₗ[A] N) (hf : Continuous f)
    (hsurj : Function.Surjective f) {S : Set M} (hS₀ : S ∈ 𝓝 0)
    (hS : TauCeti.IsModuleBounded A S) :
    ∃ U ∈ 𝓝 (0 : N), ∀ ε : M →ₗ[A] N, MapsTo ε S U → Function.Surjective (f - ε) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hpow (U : Set M) (hU : U ∈ 𝓝 0) : ∀ᶠ k in atTop, ∀ m ∈ S, ϖ ^ k • m ∈ U :=
    hS.eventually_smul_mem hϖ.isTopologicallyNilpotent hU
  have hmem (k : ℕ) : ϖ ^ k • S ∈ 𝓝 0 := by
    simpa using (hϖ.isUnit.pow k).smul_mem_nhds_smul_iff.mpr hS₀
  have hb : (𝓝 (0 : M)).HasBasis (fun _ : ℕ ↦ True) (fun k ↦ ϖ ^ k • S) := by
    rw [Filter.hasBasis_iff]
    intro U
    refine ⟨fun hU ↦ ?_, fun ⟨k, _, hk⟩ ↦ mem_of_superset (hmem k) hk⟩
    obtain ⟨k, hk⟩ := (hpow U hU).exists
    refine ⟨k, trivial, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact hk m hm
  have : (𝓝 (0 : M)).IsCountablyGenerated := hb.isCountablyGenerated
  have hfS : f '' S ∈ 𝓝 (0 : N) :=
    map_zero f ▸ (f.isOpenMap_of_isTateRing hsurj hf.continuousAt).image_mem_nhds hS₀
  refine ⟨ϖ • f '' S, by simpa using hϖ.isUnit.smul_mem_nhds_smul_iff.mpr hfS, fun ε hεS ↦ ?_⟩
  have hεf : ∀ m ∈ S, ∃ m' ∈ S, ε m = f (ϖ • m') := fun m hm ↦ by
    obtain ⟨_, ⟨m', hm', rfl⟩, h⟩ := hεS hm
    exact ⟨m', hm', by rw [map_smul, ← h]⟩
  refine surjective_sub_of_forall_exists f ε hf ?_ hϖ.isUnit hpow hεf fun y ↦ ?_
  · -- `ε` sends the neighbourhood `ϖ ^ k • S` of `0` into `f '' (ϖ ^ (k + 1) • S)`.
    refine continuous_of_continuousAt_zero ε ?_
    rw [ContinuousAt, map_zero]
    intro W hW
    have hfW : f ⁻¹' W ∈ 𝓝 0 := hf.continuousAt.preimage_mem_nhds (by rwa [map_zero])
    obtain ⟨k, hk⟩ := ((tendsto_add_atTop_nat 1).eventually (hpow _ hfW)).exists
    refine mem_map.mpr (mem_of_superset (hmem k) ?_)
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨m', hm', h⟩ := hεf m hm
    simpa only [mem_preimage, map_smul, h, pow_succ, mul_smul] using hk m' hm'
  · obtain ⟨x, rfl⟩ := hsurj y
    have hx : Tendsto (fun k ↦ ϖ ^ k • x) atTop (𝓝 0) := by
      simpa using hϖ.isTopologicallyNilpotent.smul_const x
    obtain ⟨k, hk⟩ := (hx.eventually_mem hS₀).exists
    exact ⟨k, _, hk, map_smul f _ x⟩

end LinearMap

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [IsTopologicalRing A] [IsTateRing A]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [T0Space N] [BaireSpace N] [Module A N] [ContinuousSMul A N]
  {ι : Type*} [Finite ι]

/-- **A family close to a finite generating family generates**, for a Hausdorff Baire topological
module over a complete Tate ring. -/
theorem IsTateRing.eventually_span_range_eq_top (g : ι → N)
    (hg : Submodule.span A (range g) = ⊤) :
    ∀ᶠ g' in 𝓝 g, Submodule.span A (range g') = ⊤ := by
  have := Fintype.ofFinite ι
  obtain ⟨ϖ, P, hϖ, -⟩ := IsTateRing.exists_hasBasis_nhds_zero A
  set S : Set (ι → A) := univ.pi fun _ ↦ (P.ringOfDefinition : Set A)
  have hS₀ : S ∈ 𝓝 0 := set_pi_mem_nhds finite_univ fun _ _ ↦
    P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem
  have hS : IsModuleBounded A S := isModuleBounded_univ_pi fun _ ↦
    isModuleBounded_self_iff.mpr P.isBounded_ringOfDefinition
  obtain ⟨U, hU, hsurj⟩ := (Fintype.linearCombination A g).exists_mem_nhds_forall_surjective_sub
    (IsModuleTopology.continuous_of_linearMap _)
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination A g).mp hg) hS₀ hS
  -- `(a, h) ↦ ∑ i, a i • h i` is continuous at zero, and `ϖ ^ k` moves `S` into any neighbourhood.
  have hcont : Continuous fun p : (ι → A) × (ι → N) ↦ Fintype.linearCombination A p.2 p.1 := by
    simp only [Fintype.linearCombination_apply]
    fun_prop
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (x := (0, 0)) (by simpa using hU))
  obtain ⟨k, hk⟩ := (hS.eventually_smul_mem hϖ.isTopologicallyNilpotent hV).exists
  have hsub : Tendsto (fun g' : ι → N ↦ g - g') (𝓝 g) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (sub_self g)
  have hkW : ϖ ^ k • W ∈ 𝓝 0 := by simpa using (hϖ.isUnit.pow k).smul_mem_nhds_smul_iff.mpr hW
  filter_upwards [hsub hkW] with g' ⟨h, hh, hgh⟩
  rw [span_range_eq_top_iff_surjective_fintypeLinearCombination]
  convert hsurj (Fintype.linearCombination A (g - g')) fun a ha ↦ ?_ using 2
  · ext a
    simp [Fintype.linearCombination_apply, smul_sub]
  · have := hVW (mk_mem_prod (hk a ha) hh)
    simpa [← hgh, Fintype.linearCombination_apply, smul_smul, mul_comm] using this

end TauCeti.Huber
