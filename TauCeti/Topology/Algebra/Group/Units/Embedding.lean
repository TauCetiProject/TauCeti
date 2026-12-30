/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Topology.Algebra.Constructions

/-!
# The subspace topology on units

The topology on `Mˣ` records both a unit and its inverse. For a monoid with zero,
`Units.isEmbedding_val_iff_continuousOn_inverse` characterizes when the value alone
determines this topology, without any continuity assumption on multiplication.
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
