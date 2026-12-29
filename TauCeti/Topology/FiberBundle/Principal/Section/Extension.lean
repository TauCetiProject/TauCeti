/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Basic

/-!
# Extending sections of principal bundles over an attached piece

Let `P → Y` be a principal `G`-bundle, let `A ⊆ Y` be closed, and let `e : K → Y` be a closed
embedding whose image together with `A` covers `Y`. Suppose that `P` has a continuous section `τ`
along `e`. A continuous section `σ` of `P` over `A` differs from `τ` over `e ⁻¹' A` by a continuous
map `e ⁻¹' A → G`, the division of the two sections. If this map extends continuously to `K`, then
moving `τ` by the extension gives a section over the image of `K` which agrees with `σ` over `A`,
and the two glue to a continuous section over `Y`
(`TauCeti.PrincipalBundle.exists_continuous_section_extension`).

## Main results

* `TauCeti.PrincipalBundle.exists_continuous_section_extension`: extension of a section from a
  closed set over a closed piece on which the bundle has a section, when `G`-valued maps extend.
-/

public section

open Bundle MulOpposite Set Topology

namespace TauCeti.PrincipalBundle

variable {G Y K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace Y] [TopologicalSpace K]
  {P : Y → Type*} [TopologicalSpace (TotalSpace G P)] [∀ y, TopologicalSpace (P y)]
  [FiberBundle G P] [∀ y, MulAction Gᵐᵒᵖ (P y)] [PrincipalBundle G P]

/-- **Extending a section of a principal bundle over an attached piece.** Let `A` be a closed
subset of the base `Y` and `e : K → Y` a closed embedding whose image contains the complement of
`A`. Let `σ` be a section of the principal `G`-bundle `P`, continuous on `A`, and `τ` a continuous
section of `P` along `e`. If every continuous map `e ⁻¹' A → G` extends to a continuous map
`K → G`, then some continuous section of `P` agrees with `σ` on `A`. -/
theorem exists_continuous_section_extension {A : Set Y} (hA : IsClosed A) {e : K → Y}
    (he : IsClosedEmbedding e) (hAe : Aᶜ ⊆ range e) {σ : ∀ y, P y}
    (hσ : ContinuousOn (fun y ↦ (⟨y, σ y⟩ : TotalSpace G P)) A) {τ : ∀ k, P (e k)}
    (hτ : Continuous fun k ↦ (⟨e k, τ k⟩ : TotalSpace G P))
    (hext : ∀ f : C(e ⁻¹' A, G), ∃ g : C(K, G), ∀ k : e ⁻¹' A, g k = f k) :
    ∃ σ' : ∀ y, P y, Continuous (fun y ↦ (⟨y, σ' y⟩ : TotalSpace G P)) ∧ ∀ y ∈ A, σ' y = σ y := by
  -- Correct `τ` by an extension of its division from `σ`, so that it agrees with `σ` over `A`.
  obtain ⟨g, hg⟩ := hext ⟨fun k ↦ division G (τ k) (σ (e k)),
    (hτ.comp continuous_subtypeVal).division
      (hσ.comp_continuous (he.continuous.comp continuous_subtypeVal) fun k ↦ k.property)⟩
  let τ' (k : K) : P (e k) := op (g k) • τ k
  have hτ' : Continuous fun k ↦ (⟨e k, τ' k⟩ : TotalSpace G P) :=
    hτ.totalSpaceMk_smul (map_continuous g)
  have hτσ (k : K) (hk : e k ∈ A) : τ' k = σ (e k) := by
    have h := hg ⟨k, hk⟩
    simp only [ContinuousMap.coe_mk] at h
    simp only [τ', h, smul_division]
  -- Glue `σ` over `A` and `τ'` over the image of `e`.
  have hglue (y : Y) : ∃ p : P y, (y ∈ A → p = σ y) ∧
      ∀ k, e k = y → (⟨e k, τ' k⟩ : TotalSpace G P) = ⟨y, p⟩ := by
    by_cases hy : y ∈ A
    · refine ⟨σ y, fun _ ↦ rfl, ?_⟩
      rintro k rfl
      rw [hτσ k hy]
    · obtain ⟨k, rfl⟩ := hAe hy
      refine ⟨τ' k, fun h ↦ absurd h hy, fun k' hk' ↦ ?_⟩
      rw [he.injective hk']
  choose σ' hσ'A hσ'e using hglue
  refine ⟨σ', ?_, hσ'A⟩
  rw [← continuousOn_univ, ← compl_subset_iff_union.1 hAe]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA he.isClosed_range
  · exact hσ.congr fun y hy ↦ congrArg (TotalSpace.mk y) (hσ'A y hy)
  · rw [← image_univ, he.isInducing.continuousOn_image_iff, continuousOn_univ]
    exact hτ'.congr fun k ↦ hσ'e (e k) k rfl

end TauCeti.PrincipalBundle
