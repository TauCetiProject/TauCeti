/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Uniform control of translates

Compact support permits uniform estimates over the whole space, including
the part of a trajectory that leaves a fixed compact set.
-/

public section

open Filter Set
open scoped Topology Uniformity

namespace HasCompactMulSupport

variable {G X : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

variable {E : Type*} [UniformSpace E] [One E] {f : X → E}

/-- Translates of a compactly supported continuous function converge uniformly
as the translating element varies. -/
@[to_additive (dont_translate := G) HasCompactSupport.tendstoUniformly_smul]
theorem tendstoUniformly_smul (hk : HasCompactMulSupport f)
    (hf : Continuous f) (g : G) :
    TendstoUniformly (fun h : G ↦ fun x ↦ f (h • x)) (fun x ↦ f (g • x)) (𝓝 g) := by
  intro t ht
  obtain ⟨s, ⟨hs, ho, hsymm⟩, hst : s ⊆ t⟩ :=
    uniformity_hasBasis_open_symmetric.mem_iff.mp ht
  have hop : IsOpen {p : G × X | (f p.2, f (p.1 • p.2)) ∈ s} :=
    ho.preimage ((hf.comp continuous_snd).prodMk (hf.comp (continuous_fst.smul continuous_snd)))
  have hsub : {(1 : G)} ×ˢ mulTSupport f ⊆ {p : G × X | (f p.2, f (p.1 • p.2)) ∈ s} := by
    rintro ⟨h, x⟩ ⟨rfl : h = 1, _⟩
    simp only [mem_ofPred_eq, one_smul]
    exact refl_mem_uniformity hs
  obtain ⟨U, V, hu, _, h1, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hk.isCompact hop hsub
  have H {a : G} {x : X} (ha : a ∈ U) (hx : x ∈ mulTSupport f) :
      (f x, f (a • x)) ∈ s := huv (a := (a, x)) ⟨ha, hv hx⟩
  have hu' : U ∈ 𝓝 (1 : G) := hu.mem_nhds (h1 rfl)
  have hL : Tendsto (fun h ↦ h * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 g)).mul_const g⁻¹
  have hR : Tendsto (fun h ↦ g * h⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 g)).inv.const_mul g
  filter_upwards [hL hu', hR hu'] with h hL' hR' x
  apply hst
  by_cases hx : g • x ∈ mulTSupport f
  · simpa [mul_smul] using H hL' hx
  by_cases hy : h • x ∈ mulTSupport f
  · simpa [mul_smul] using SetRel.symm s (H hR' hy)
  rw [image_eq_one_of_notMem_mulTSupport hx, image_eq_one_of_notMem_mulTSupport hy]
  exact refl_mem_uniformity hs

end HasCompactMulSupport

/-- If scalars converge, their actions converge uniformly on a compact range. -/
theorem IsCompact.tendstoUniformly_smul {M E Y ι : Type*}
    [TopologicalSpace M] [UniformSpace E] [SMul M E] [ContinuousSMul M E]
    {F : Y → E} {l : Filter ι} {w : ι → M} {m : M} (hk : IsCompact (range F))
    (hw : Tendsto w l (𝓝 m)) :
    TendstoUniformly (fun i x ↦ w i • F x) (fun x ↦ m • F x) l := by
  intro t ht
  obtain ⟨s, ⟨hs, ho, _⟩, hst : s ⊆ t⟩ :=
    uniformity_hasBasis_open_symmetric.mem_iff.mp ht
  have hop : IsOpen {p : M × E | (m • p.2, p.1 • p.2) ∈ s} :=
    ho.preimage ((continuous_const.smul continuous_snd).prodMk (continuous_fst.smul continuous_snd))
  have hsub : {m} ×ˢ range F ⊆ {p : M × E | (m • p.2, p.1 • p.2) ∈ s} := by
    rintro ⟨a, y⟩ ⟨rfl : a = m, _⟩
    exact refl_mem_uniformity hs
  obtain ⟨U, V, hu, _, h1, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hk hop hsub
  filter_upwards [hw (hu.mem_nhds (h1 rfl))] with i hi x
  exact hst (huv (a := (w i, F x)) ⟨hi, hv (mem_range_self x)⟩)

/-- A moving translate and a weighted fixed translate are eventually close in each entourage. -/
@[to_additive (dont_translate := G M) HasCompactSupport.eventually_smul_mem_uniformity]
theorem HasCompactMulSupport.eventually_smul_mem_uniformity {G X E M ι : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [UniformSpace E] [One E]
    [Monoid M] [TopologicalSpace M] [MulAction M E] [ContinuousSMul M E]
    {f : X → E} (hk : HasCompactMulSupport f) (hf : Continuous f)
    {l : Filter ι} {g : G} {h : ι → G} {w : ι → M}
    (hh : Tendsto h l (𝓝 g)) (hw : Tendsto w l (𝓝 1)) :
    ∀ t ∈ 𝓤 E, ∀ᶠ i in l, ∀ x, (f (h i • x), w i • f (g • x)) ∈ t := by
  intro t ht
  obtain ⟨s, hs, hsymm, hst⟩ := comp_symm_of_uniformity ht
  have hlim : TendstoUniformly (fun i x ↦ w i • f x) f l := by
    simpa using (hk.isCompact_range hf).tendstoUniformly_smul hw
  filter_upwards [hh.eventually (hk.tendstoUniformly_smul hf g s hs), hlim s hs] with i hi hw' x
  exact hst (SetRel.prodMk_mem_comp (hsymm (hi x)) (hw' (g • x)))
