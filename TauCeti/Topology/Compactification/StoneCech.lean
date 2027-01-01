/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The space of ultrafilters and the Stone–Čech compactification

The neighbourhoods of an ultrafilter `U` in the space of ultrafilters on `I` pull back along
`pure : I → Ultrafilter I` to `U` itself (`Ultrafilter.comap_pure_nhds`). In particular, the indices
whose principal ultrafilter lies in an open set containing `U` form a set of `U`
(`Ultrafilter.setOf_pure_mem_mem`).

A bounded continuous function on a topological space with values in a proper metric space extends
to a continuous function on the Stone–Čech compactification
(`BoundedContinuousFunction.exists_stoneCech_extension`).
-/

public section

open Filter Topology
open scoped BoundedContinuousFunction

/-- The neighbourhoods of an ultrafilter `U` pull back along `pure` to `U` itself. -/
@[simp]
theorem Ultrafilter.comap_pure_nhds {I : Type*} (U : Ultrafilter I) :
    Filter.comap (pure : I → Ultrafilter I) (𝓝 U) = (U : Filter I) :=
  le_antisymm (ultrafilter_comap_pure_nhds U) U.tendsto_pure_self.le_comap

/-- If an open set `s` of ultrafilters contains `U`, then the indices whose principal ultrafilter
lies in `s` form a set of `U`. -/
theorem Ultrafilter.setOf_pure_mem_mem {I : Type*} {U : Ultrafilter I} {s : Set (Ultrafilter I)}
    (hs : IsOpen s) (hU : U ∈ s) : {i : I | (pure i : Ultrafilter I) ∈ s} ∈ U :=
  U.tendsto_pure_self (hs.mem_nhds hU)

/-- A bounded continuous function with values in a proper metric space extends to a continuous
function on the Stone–Čech compactification. -/
theorem BoundedContinuousFunction.exists_stoneCech_extension {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] [ProperSpace Y] (f : X →ᵇ Y) :
    ∃ g : C(StoneCech X, Y), ∀ x, g (stoneCechUnit x) = f x := by
  -- `f` takes values in the compact closure of its range, where `stoneCechExtend` applies.
  have : CompactSpace (closure (Set.range f)) :=
    isCompact_iff_compactSpace.1 f.isBounded_range.isCompact_closure
  have hf : Continuous fun x ↦ (⟨f x, subset_closure ⟨x, rfl⟩⟩ : closure (Set.range f)) :=
    f.continuous.subtype_mk _
  exact ⟨⟨fun y ↦ (stoneCechExtend hf y).val,
    continuous_subtypeVal.comp (continuous_stoneCechExtend hf)⟩,
    fun x ↦ congrArg Subtype.val (stoneCechExtend_stoneCechUnit hf x)⟩
