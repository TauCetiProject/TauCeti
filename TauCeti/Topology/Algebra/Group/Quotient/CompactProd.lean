/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Products of cocompact subgroups

Let `N₁ ≤ G₁` and `N₂ ≤ G₂` be subgroups with compact coset spaces, and let `f : G₁ × G₂ →* H` be a
continuous surjective homomorphism. Then `H ⧸ (N₁.prod N₂).map f` is compact: it is the image of
`(G₁ ⧸ N₁) × (G₂ ⧸ N₂)` under the map induced by `f`. That map is continuous because the product of
the two projections is an open, hence quotient, map; this needs only separately continuous
multiplication on `G₁` and `G₂`.

## Main results

* `Subgroup.compactSpace_quotient_map_prod`: if `G₁ ⧸ N₁` and `G₂ ⧸ N₂` are compact, so is
  `H ⧸ (N₁.prod N₂).map f`, with its additive version `AddSubgroup.compactSpace_quotient_map_prod`.
-/

public section

namespace Subgroup

/-- **The image of a product of cocompact subgroups is cocompact.** If `G₁ ⧸ N₁` and `G₂ ⧸ N₂` are
compact and `f : G₁ × G₂ →* H` is a continuous surjective homomorphism, then
`H ⧸ (N₁.prod N₂).map f` is compact, as the image of `(G₁ ⧸ N₁) × (G₂ ⧸ N₂)` under the map induced
by `f`. -/
@[to_additive compactSpace_quotient_map_prod /-- **The image of a product of cocompact additive
subgroups is cocompact.** If `G₁ ⧸ N₁` and `G₂ ⧸ N₂` are compact and `f : G₁ × G₂ →+ H` is a
continuous surjective homomorphism, then `H ⧸ (N₁.prod N₂).map f` is compact. -/]
theorem compactSpace_quotient_map_prod {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace H] [SeparatelyContinuousMul G₁]
    [SeparatelyContinuousMul G₂] (N₁ : Subgroup G₁) (N₂ : Subgroup G₂) [CompactSpace (G₁ ⧸ N₁)]
    [CompactSpace (G₂ ⧸ N₂)] {f : G₁ × G₂ →* H} (hf : Continuous f)
    (hs : Function.Surjective f) : CompactSpace (H ⧸ (N₁.prod N₂).map f) := by
  -- The map `x ↦ f x` modulo `(N₁.prod N₂).map f` descends along the product of the projections.
  let q : C(G₁ × G₂, (G₁ ⧸ N₁) × (G₂ ⧸ N₂)) := ⟨Prod.map (↑) (↑), by fun_prop⟩
  have hq : Topology.IsQuotientMap q :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  let g : C(G₁ × G₂, H ⧸ (N₁.prod N₂).map f) :=
    ⟨fun x ↦ (f x : H ⧸ (N₁.prod N₂).map f), by fun_prop⟩
  have hg : Function.FactorsThrough g q := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    obtain ⟨h₁, h₂⟩ : a₁⁻¹ * b₁ ∈ N₁ ∧ a₂⁻¹ * b₂ ∈ N₂ := by
      simpa [q, QuotientGroup.eq] using h
    refine QuotientGroup.eq.2 ⟨(a₁⁻¹ * b₁, a₂⁻¹ * b₂), mem_prod.2 ⟨h₁, h₂⟩, ?_⟩
    simp [← map_inv, ← map_mul]
  refine Function.Surjective.compactSpace (hq.lift g hg).continuous (.of_comp (g := q) ?_)
  rw [← ContinuousMap.coe_comp, hq.lift_comp]
  exact (QuotientGroup.mk_surjective).comp hs

end Subgroup
