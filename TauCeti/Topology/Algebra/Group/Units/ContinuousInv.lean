/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Group.Defs

/-!
# Continuity of inversion in a group of units

The units `Mˣ` of a monoid `M` with a topology carry the topology induced by `u ↦ (u, u⁻¹)`.
Inversion `u ↦ u⁻¹` is continuous for this topology with no assumption on `M`: its two
coordinates are `u ↦ u⁻¹` and `u ↦ u`, both continuous by definition. Mathlib obtains continuity
of inversion only through `Units.instIsTopologicalGroup`, which needs continuous multiplication on
`M`. With this instance, `MonoidHom.continuous_iff_continuous_val` applies to homomorphisms out of
`Mˣ` for any topological monoid `M`, for instance out of `GL n R` for a commutative semiring `R`
with an arbitrary topology.

## Main results

* `Units.instContinuousInv`: inversion on `Mˣ` is continuous.
-/

public section

namespace Units

variable {M : Type*} [Monoid M] [TopologicalSpace M]

/-- **Inversion on the units is continuous**, for any topology on the monoid: the coordinates of
`u ↦ u⁻¹` in `M × Mᵐᵒᵖ` are `u ↦ u⁻¹` and `u ↦ u`. -/
@[to_additive /-- **Negation on the additive units is continuous**, for any topology on the
additive monoid: the coordinates of `u ↦ -u` are `u ↦ -u` and `u ↦ u`. -/]
instance instContinuousInv : ContinuousInv Mˣ where
  continuous_inv := Units.continuous_iff.2 ⟨continuous_coe_inv, continuous_val⟩

end Units
