/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# The subspace topology on units

The topology on `Mˣ` records both a unit and its inverse. For a monoid with zero,
`Units.isEmbedding_val_iff_continuousOn_inverse` characterizes when the value alone
determines this topology, without any continuity assumption on multiplication.

A topological division ring with open units is Hausdorff (`IsOpenUnits.t2Space`).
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

/-- A topological division ring with open units is Hausdorff: `0` is the only element which is not a
unit, so it is a closed point. -/
theorem IsOpenUnits.t2Space (K : Type*) [DivisionRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [IsOpenUnits K] : T2Space K := by
  refine IsTopologicalAddGroup.t2Space_iff_zero_closed.2 (isOpen_compl_iff.1 ?_)
  convert (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).isOpen_range using 1
  exact Set.ext fun x ↦ isUnit_iff_ne_zero.symm
