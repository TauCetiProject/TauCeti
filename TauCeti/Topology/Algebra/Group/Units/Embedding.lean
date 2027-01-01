/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Group.Units

/-!
# The subspace topology on units

The topology on `Mˣ` records both a unit and its inverse. For a monoid with zero,
`Units.isEmbedding_val_iff_continuousOn_inverse` characterizes when the value alone
determines this topology, without any continuity assumption on multiplication.

In a monoid with continuous multiplication and open units the value does determine the topology, and
every group that embeds in the monoid is a topological group
(`Topology.IsInducing.isTopologicalGroup_of_isOpenUnits`).

The units of a closed submonoid are closed in the group of units of the monoid
(`Submonoid.isClosed_units`), as those of an open one are open (`Submonoid.isOpen_units`).
-/

public section

open Topology

namespace Units

/-- The unit-group topology agrees with the subspace topology from a monoid with zero
if and only if inversion is continuous on the set of units. -/
theorem isEmbedding_val_iff_continuousOn_inverse {M₀ : Type*} [MonoidWithZero M₀]
    [TopologicalSpace M₀] :
    IsEmbedding (val : M₀ˣ → M₀) ↔ ContinuousOn Ring.inverse {x : M₀ | IsUnit x} := by
  refine ⟨fun h ↦ ?_, fun h ↦ isEmbedding_val_mk' h Ring.inverse_unit⟩
  -- By definition, `IsUnit x` says that `x` lies in the range of `val`. Use this range as an image.
  change ContinuousOn Ring.inverse (Set.range (val : M₀ˣ → M₀))
  rw [← Set.image_univ, h.isInducing.continuousOn_image_iff]
  simpa only [Function.comp_def, Ring.inverse_unit] using continuous_coe_inv.continuousOn

end Units

/-- The units that lie in a closed submonoid together with their inverse form a closed subgroup of
the group of units. -/
theorem Submonoid.isClosed_units {M : Type*} [Monoid M] [TopologicalSpace M] {S : Submonoid M}
    (hS : IsClosed (S : Set M)) : IsClosed (S.units : Set Mˣ) :=
  (hS.preimage Units.continuous_val).inter (hS.preimage Units.continuous_coe_inv)

/-- A group whose topology is induced by a homomorphism to a monoid with continuous multiplication
and open units is a topological group: inversion is continuous on the units of the monoid. -/
theorem Topology.IsInducing.isTopologicalGroup_of_isOpenUnits {G M : Type*} [Group G]
    [TopologicalSpace G] [Monoid M] [TopologicalSpace M] [ContinuousMul M] [IsOpenUnits M]
    {f : G →* M} (hf : IsInducing f) : IsTopologicalGroup G :=
  have h : IsInducing f.toHomUnits :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := M)).isInducing.of_comp_iff.1 hf
  h.isTopologicalGroup _
