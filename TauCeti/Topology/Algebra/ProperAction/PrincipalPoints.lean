/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.PrincipalPoints
public import TauCeti.Topology.Algebra.ProperAction.GermKernel

import TauCeti.Topology.Algebra.GroupAction.PrincipalPoints.GermKernel
import TauCeti.Topology.Algebra.GroupAction.Stabilizer.Neighbourhood

/-!
# Principal points of proper discrete actions

For a proper action of a discrete group on a topological space, the principal points are the
points whose stabilizer is their germ kernel. They form a dense set, and their image in the
orbit space is dense and open. Openness follows from
`TauCeti.MulAction.isOpen_image_principalPoints`.

## Main results

* `ProperSMul.mem_principalPoints_iff_stabilizer_eq_germKernel` identifies the principal points.
* `ProperSMul.dense_principalPoints_of_discreteTopology` gives density in the original space.
* `ProperSMul.dense_image_principalPoints` gives density in the orbit space.
-/

public section

open MulAction Set TauCeti.MulAction Topology

namespace ProperSMul

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [ProperSMul G X]

/-- For a proper action of a discrete group, a point is principal precisely when its stabilizer
is its germ kernel. -/
theorem mem_principalPoints_iff_stabilizer_eq_germKernel {x : X} :
    x ∈ principalPoints G X ↔ stabilizer G x = germKernel G x := by
  have := properlyDiscontinuousSMul G X
  have : Finite (stabilizer G x) := (ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype
  obtain ⟨U, hU, hslice⟩ := exists_nhds_image_smul_eq_self G x
  have hle := eventually_stabilizer_le_of_mem_nhds hU fun g y hy hgy ↦
    mem_stabilizer_iff.2 (hslice g ⟨g • y, ⟨y, hy, rfl⟩, hgy⟩)
  exact hle.mem_principalPoints_iff_stabilizer_eq_germKernel

/-- For a proper action of a discrete group, the principal points form a dense set. -/
theorem dense_principalPoints_of_discreteTopology : Dense (principalPoints G X) :=
  dense_setOf_stabilizer_eq_germKernel.mono fun _ hx ↦
    mem_principalPoints_iff_stabilizer_eq_germKernel.2 hx

/-- For a proper action of a discrete group, the image of the principal points is dense in the
orbit space. -/
theorem dense_image_principalPoints :
    Dense (Quotient.mk (orbitRel G X) '' principalPoints G X) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G X)) := MulAction.isOpenQuotientMap_quotientMk
  exact hq.surjective.denseRange.dense_image hq.continuous dense_principalPoints_of_discreteTopology

end ProperSMul
