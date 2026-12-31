/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Conjugates and traces of compact open subgroups of invertible pro-order

The images of a compact open subgroup of invertible pro-order under continuous automorphisms of the
ambient group again have invertible pro-order. In particular this holds for its conjugates
`g U g⁻¹`. If the ambient topological group is nonarchimedean, the same is true of its trace on a
closed subgroup.

## Main results

* `TauCeti.HasUnitProOrder.smul_compactOpenSubgroup`: the image under a continuous automorphism.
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

/-- For `H` closed and `N` nonarchimedean, the trace on `H ⊓ N` of a compact open subgroup of `N` of
invertible pro-order has invertible pro-order. -/
theorem HasUnitProOrder.infTrace {N H : Subgroup G} [NonarchimedeanGroup N]
    {U : CompactOpenSubgroup N} (h : HasUnitProOrder A U.toSubgroup) (hH : IsClosed (H : Set G)) :
    HasUnitProOrder A (U.infTrace hH).toSubgroup := by
  rw [CompactOpenSubgroup.toSubgroup_infTrace]
  -- the trace embeds into `U`, whose open subgroups form a basis of neighbourhoods of `1`
  let f := (Subgroup.inclusion (inf_le_right : H ⊓ N ≤ N)).subgroupComap U.toSubgroup
  have hf : Topology.IsEmbedding f :=
    ((Topology.IsEmbedding.inclusion inf_le_right).comp .subtypeVal).codRestrict _
      fun x ↦ x.property
  exact (h.subgroup_of_forall_mem_nhds_one NonarchimedeanGroup.is_nonarchimedean f.range).of_equiv
    (ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨f, hf.continuous⟩ hf).symm

end TauCeti
