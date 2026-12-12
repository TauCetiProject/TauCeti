/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Products of cocompact subgroups

Let `G₁` and `G₂` be groups with separately continuous multiplication, let `N₁ ≤ G₁` and
`N₂ ≤ G₂` be subgroups with compact coset spaces, and let `f : G₁ × G₂ →* H` be a continuous
surjective homomorphism. Then `H ⧸ (N₁.prod N₂).map f` is compact. Indeed `(G₁ × G₂) ⧸ N₁.prod N₂`
is the image of `(G₁ ⧸ N₁) × (G₂ ⧸ N₂)` under the inverse of `QuotientGroup.prodEquiv`, which is
continuous because the product of the two projections is an open, hence quotient, map; this needs
only separately continuous multiplication. Then `Subgroup.compactSpace_quotient_map` passes to
the image under `f`.

## Main results

* `Subgroup.compactSpace_quotient_map_prod`: for groups `G₁`, `G₂` with separately continuous
  multiplication and a continuous surjective homomorphism `f : G₁ × G₂ →* H`, if `G₁ ⧸ N₁` and
  `G₂ ⧸ N₂` are compact, so is `H ⧸ (N₁.prod N₂).map f`, with its additive version
  `AddSubgroup.compactSpace_quotient_map_prod`.
-/

public section

namespace Subgroup

/-- **The image of a product of cocompact subgroups is cocompact.** Let `G₁` and `G₂` have
separately continuous multiplication. If `G₁ ⧸ N₁` and `G₂ ⧸ N₂` are compact and
`f : G₁ × G₂ →* H` is a continuous surjective homomorphism, then `H ⧸ (N₁.prod N₂).map f` is
compact. -/
@[to_additive compactSpace_quotient_map_prod /-- **The image of a product of cocompact additive
subgroups is cocompact.** Let `G₁` and `G₂` have separately continuous addition. If `G₁ ⧸ N₁` and
`G₂ ⧸ N₂` are compact and `f : G₁ × G₂ →+ H` is a continuous surjective homomorphism, then
`H ⧸ (N₁.prod N₂).map f` is compact. -/]
theorem compactSpace_quotient_map_prod {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace H] [SeparatelyContinuousMul G₁]
    [SeparatelyContinuousMul G₂] (N₁ : Subgroup G₁) (N₂ : Subgroup G₂) [CompactSpace (G₁ ⧸ N₁)]
    [CompactSpace (G₂ ⧸ N₂)] {f : G₁ × G₂ →* H} (hf : Continuous f)
    (hs : Function.Surjective f) : CompactSpace (H ⧸ (N₁.prod N₂).map f) := by
  -- `(G₁ × G₂) ⧸ N₁.prod N₂` is compact: the inverse of `QuotientGroup.prodEquiv` is a continuous
  -- surjection onto it, continuous because the product of the projections is a quotient map.
  have hq : Topology.IsQuotientMap (Prod.map ((↑) : G₁ → G₁ ⧸ N₁) ((↑) : G₂ → G₂ ⧸ N₂)) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  have hcomp : (QuotientGroup.prodEquiv N₁ N₂).symm ∘ Prod.map (↑) (↑) =
      ((↑) : G₁ × G₂ → (G₁ × G₂) ⧸ N₁.prod N₂) :=
    funext fun x ↦ (QuotientGroup.prodEquiv N₁ N₂).symm_apply_eq.2 (by simp [Prod.ext_iff])
  have : CompactSpace ((G₁ × G₂) ⧸ N₁.prod N₂) :=
    (QuotientGroup.prodEquiv N₁ N₂).symm.surjective.compactSpace
      (hq.continuous_iff.2 (hcomp ▸ QuotientGroup.continuous_mk))
  exact (N₁.prod N₂).compactSpace_quotient_map hf hs

end Subgroup
