/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Closed and locally compact subgroups

For subgroups `H` and `K` of a group with a topology, `H.subgroupOf K` is the intersection `H ⊓ K`,
as a subgroup of `K`. If `H` is locally compact and `K` is closed, it is locally compact. For
`H ≤ K` no assumption on `K` is needed (`Subgroup.locallyCompactSpace_subgroupOf`).

The product `Z A` of a closed subgroup `Z` and a normal subgroup `A` is closed if a continuous
homomorphism trivial on `Z` restricts to a proper map on `A`. This needs no local compactness.

## Main results

* `Subgroup.locallyCompactSpace_subgroupOf_of_isClosed`: local compactness of the intersection.
* `Subgroup.isClosed_sup_of_isProperMap`: closedness of the product.

Both have additive versions.
-/

public section

open Topology

namespace Subgroup

/-- If `H` is a locally compact subgroup and `K` is a closed subgroup, the intersection of `H` and
`K` is locally compact, as a subgroup of `K`. -/
@[to_additive /-- If `H` is a locally compact additive subgroup and `K` is a closed additive
subgroup, the intersection of `H` and `K` is locally compact, as an additive subgroup of `K`. -/]
theorem locallyCompactSpace_subgroupOf_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    {H K : Subgroup G} [LocallyCompactSpace H] (hK : IsClosed (K : Set G)) :
    LocallyCompactSpace (H.subgroupOf K) := by
  -- The intersection is a closed subset of `H`.
  let f : H.subgroupOf K → H := fun u ↦ ⟨u, u.property⟩
  have hf : IsClosedEmbedding f := by
    refine ⟨⟨?_, fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : H ↦ (u : G)) h))⟩, ?_⟩
    · exact IsInducing.subtypeVal.of_comp_iff.1
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal : IsInducing fun
          u : H.subgroupOf K ↦ (u : G))
    · have hr : Set.range f = Subtype.val ⁻¹' (K : Set G) :=
        Set.ext fun u ↦ ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.val.property,
          fun hu ↦ ⟨⟨⟨u, hu⟩, u.property⟩, rfl⟩⟩
      exact hr ▸ hK.preimage continuous_subtypeVal
  exact hf.locallyCompactSpace

/-- **Closedness of a product with a normal subgroup.** Let `Z` be a closed subgroup of a
topological group `G` and `A` a normal subgroup. If some continuous homomorphism that is trivial on
`Z` restricts to a proper map on `A`, then `Z A` is closed. -/
@[to_additive /-- **Closedness of a sum with a normal subgroup.** Let `Z` be a closed subgroup of an
additive topological group `G` and `A` a normal subgroup. If some continuous homomorphism that is
trivial on `Z` restricts to a proper map on `A`, then `Z + A` is closed. -/]
theorem isClosed_sup_of_isProperMap {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulOneClass M] [TopologicalSpace M] {Z A : Subgroup G} [A.Normal]
    (hZ : IsClosed (Z : Set G)) {π : G →* M} (hπ : Continuous π) (hZπ : Z ≤ π.ker)
    (hAπ : IsProperMap fun a : A ↦ π a) : IsClosed (↑(Z ⊔ A) : Set G) := by
  -- `(g, a) ↦ (g, π a)` is a closed map on `G × A`, and `Z A` is the preimage under `g ↦ (g, π g)`
  -- of the image of the closed set of all `(g, a)` with `g a⁻¹ ∈ Z`.
  have hC : IsClosed {p : G × A | p.1 * (p.2 : G)⁻¹ ∈ Z} := hZ.preimage (by fun_prop)
  convert ((isProperMap_id.prodMap hAπ).isClosedMap _ hC).preimage
    (continuous_id.prodMk hπ) using 1
  ext g
  rw [SetLike.mem_coe, mem_sup_of_normal_right]
  constructor
  · rintro ⟨z, hz, a, ha, rfl⟩
    exact ⟨(z * a, ⟨a, ha⟩), by simpa using hz, by simp [MonoidHom.mem_ker.1 (hZπ hz)]⟩
  · rintro ⟨⟨_, a⟩, hp, h⟩
    obtain rfl := congrArg Prod.fst h
    exact ⟨_, hp, a, a.property, inv_mul_cancel_right _ _⟩

end Subgroup
