/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Conjugates and preimages of compact open subgroups of invertible pro-order

The images of a compact open subgroup of invertible pro-order under continuous automorphisms of the
ambient group again have invertible pro-order. In particular this holds for its conjugates
`g U g⁻¹`. If the ambient topological group is totally disconnected, the same is true of preimages
under closed embeddings of groups, such as the traces on a closed subgroup.

## Main results

* `TauCeti.HasUnitProOrder.smul_compactOpenSubgroup`: the image under a continuous automorphism.
* `TauCeti.HasUnitProOrder.comap_compactOpenSubgroup`: the preimage under a closed embedding into a
  totally disconnected topological group.
* `TauCeti.HasUnitProOrder.infTrace`: the trace on `H ⊓ N` of a compact open subgroup of `N`.
-/

public section

namespace TauCeti

variable {A G : Type*} [Semiring A] [Group G] [TopologicalSpace G]

/-- The image of a compact open subgroup of invertible pro-order under a continuous automorphism of
the ambient group has invertible pro-order. For `φ = ContinuousAut.conj g` this is the conjugate
`g U g⁻¹`. -/
theorem HasUnitProOrder.smul_compactOpenSubgroup {U : CompactOpenSubgroup G}
    (h : HasUnitProOrder A U.toOpenSubgroup) (φ : ContinuousAut G) :
    HasUnitProOrder A (φ • U).toOpenSubgroup := by
  have key : HasUnitProOrder A (U.toSubgroup.map φ.toMulEquiv.toMonoidHom) :=
    HasUnitProOrder.of_equiv (U := U.toSubgroup) h (φ.subgroupMap U.toSubgroup)
  rw [← ContinuousAut.smul_compactOpenSubgroup_toSubgroup] at key
  -- `toOpenSubgroup` and `toSubgroup` have the same underlying topological group
  exact key

/-- The preimage of a compact open subgroup of invertible pro-order of a totally disconnected
topological group, under an injective proper homomorphism, that is a homomorphism which is a closed
embedding, has invertible pro-order. -/
theorem HasUnitProOrder.comap_compactOpenSubgroup [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {U : CompactOpenSubgroup G} (h : HasUnitProOrder A U.toSubgroup) {f : Γ →* G}
    (hf : IsProperMap f) (hinj : Function.Injective f) :
    HasUnitProOrder A (U.comap f hf).toSubgroup := by
  rw [CompactOpenSubgroup.toSubgroup_comap]
  exact HasUnitProOrder.comap (U₀ := U.toOpenSubgroup) h U.isCompact
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hf.continuous hinj
      hf.isClosedMap).isEmbedding

/-- For `H` closed and `N` totally disconnected, the trace on `H ⊓ N` of a compact open subgroup of
`N` of invertible pro-order has invertible pro-order. -/
theorem HasUnitProOrder.infTrace [IsTopologicalGroup G] {N H : Subgroup G}
    [TotallyDisconnectedSpace N] {U : CompactOpenSubgroup N} (h : HasUnitProOrder A U.toSubgroup)
    (hH : IsClosed (H : Set G)) : HasUnitProOrder A (U.infTrace hH).toSubgroup :=
  h.comap_compactOpenSubgroup _ (Subgroup.inclusion_injective _)

end TauCeti
