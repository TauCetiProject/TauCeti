/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Closed and locally compact subgroups

For subgroups `H` and `K` of a group with a topology, `H.subgroupOf K` is the intersection `H ⊓ K`,
as a subgroup of `K`. If `H` is locally compact and `K` is closed, it is locally compact. For
`H ≤ K` no assumption on `K` is needed (`Subgroup.locallyCompactSpace_subgroupOf`).

In a locally compact Hausdorff group the product `Z A` of a closed subgroup `Z` and a central
subgroup `A` is closed if a homomorphism trivial on `Z` restricts to a proper map on `A`.

## Main results

* `Subgroup.locallyCompactSpace_subgroupOf_of_isClosed`: local compactness of the intersection.
  There is an additive version.
* `Subgroup.isClosed_sup_of_isProperMap`: closedness of the product.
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

open scoped Pointwise in
/-- **Closedness of a product with a central subgroup.** Let `Z` be a closed subgroup of a locally
compact Hausdorff group `G` and `A` a central subgroup. If some continuous homomorphism that is
trivial on `Z` restricts to a proper map on `A`, then `Z A` is closed. -/
theorem isClosed_sup_of_isProperMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {Z A : Subgroup G}
    (hZ : IsClosed (Z : Set G)) (hA : A ≤ center G) {M : Type*} [Group M] [TopologicalSpace M]
    {π : G →* M} (hπ : Continuous π) (hZπ : Z ≤ π.ker) (hAπ : IsProperMap fun a : A ↦ π a) :
    IsClosed (↑(Z ⊔ A) : Set G) := by
  -- The multiplication `Z × A → G` is proper: on the preimage of a compact set `K` the component in
  -- `A` lies in a compact set `B`, and then that in `Z` lies in `K B⁻¹`.
  have hproper : IsProperMap fun p : Z × A ↦ (p.1 * p.2 : G) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK ↦ ?_⟩
    have hB : IsCompact ((fun a : A ↦ π a) ⁻¹' (π '' K)) :=
      hAπ.isCompact_preimage (hK.image hπ)
    have hZ' := hZ.isClosedEmbedding_subtypeVal.isCompact_preimage
      (hK.mul (hB.image continuous_subtypeVal).inv)
    refine (hZ'.prod hB).of_isClosed_subset (hK.isClosed.preimage (by fun_prop)) fun ⟨z, a⟩ h ↦ ?_
    have ha : π a ∈ π '' K := ⟨_, h, by rw [map_mul, hZπ z.property, one_mul]⟩
    exact ⟨⟨_, h, _, Set.inv_mem_inv.2 ⟨a, ha, rfl⟩, mul_inv_cancel_right _ _⟩, ha⟩
  have : A.Normal := normal_of_le_center hA
  convert hproper.isClosedMap.isClosed_range
  ext x
  simp [Subgroup.mem_sup_of_normal_right]

end Subgroup
