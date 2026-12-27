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
# Conjugates of compact open subgroups of invertible pro-order

The images of a compact open subgroup of invertible pro-order under continuous automorphisms of the
ambient group again have invertible pro-order. In particular this holds for its conjugates
`g U g⁻¹`.

## Main results

* `TauCeti.HasUnitProOrder.smul_compactOpenSubgroup`: the image under a continuous automorphism.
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

end TauCeti
