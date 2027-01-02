/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Map
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Images and traces of compact open subgroups of invertible pro-order

The image of an open subgroup of invertible pro-order under a continuous open homomorphism again has
invertible pro-order.

The images of a compact open subgroup of invertible pro-order under continuous automorphisms of the
ambient group again have invertible pro-order. In particular this holds for its conjugates
`g U g⁻¹`. The same is true of the trace on `H ⊓ N` of a compact open subgroup of a
nonarchimedean subgroup `N`, if `H ⊓ N` is closed in `N`.

## Main results

* `TauCeti.HasUnitProOrder.map_openSubgroup`: the image under a continuous open homomorphism.
* `TauCeti.HasUnitProOrder.smul_compactOpenSubgroup`: the image under a continuous automorphism.
* `TauCeti.HasUnitProOrder.infTrace`: the trace on `H ⊓ N` of a compact open subgroup of `N`.
-/

public section

namespace TauCeti

variable {A G : Type*} [Semiring A] [Group G] [TopologicalSpace G]

/-- The image of an open subgroup of invertible pro-order under a continuous open homomorphism has
invertible pro-order. -/
theorem HasUnitProOrder.map_openSubgroup {N : Type*} [Group N] [TopologicalSpace N]
    {U : OpenSubgroup G} (h : HasUnitProOrder A U) {φ : G →* N} (hφ : Continuous φ)
    (hφo : IsOpenMap φ) : HasUnitProOrder A (U.map φ hφo) := by
  have key : HasUnitProOrder A (U.map φ hφo : Subgroup N) := by
    rw [OpenSubgroup.toSubgroup_map]
    exact h.of_surjective (φ.subgroupMap U) ((hφ.comp continuous_subtypeVal).subtype_mk _)
      (φ.subgroupMap_surjective U)
  -- an open subgroup and its underlying subgroup are the same topological group
  exact key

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

/-- For `N` nonarchimedean and `H ⊓ N` closed in `N`, the trace on `H ⊓ N` of a compact open
subgroup of `N` of invertible pro-order has invertible pro-order. -/
theorem HasUnitProOrder.infTrace {N H : Subgroup G} [NonarchimedeanGroup N]
    {U : CompactOpenSubgroup N} (h : HasUnitProOrder A U.toSubgroup)
    (hH : IsClosed (H.subgroupOf N : Set N)) :
    HasUnitProOrder A (U.infTrace hH).toSubgroup := by
  have : NonarchimedeanGroup U.toOpenSubgroup :=
    inferInstanceAs (NonarchimedeanGroup U.toSubgroup)
  rw [CompactOpenSubgroup.toSubgroup_infTrace]
  -- `toOpenSubgroup` and `toSubgroup` have the same underlying topological group, and so do the
  -- preimages of the two
  exact h.comap U.isCompact (.inclusion inf_le_right)

end TauCeti
