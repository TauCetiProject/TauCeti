/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The cardinality of a Hausdorff space with a dense subset

Let `f : A → X` be a map with dense range into a Hausdorff space. A point of `X` is determined by
the trace of its neighbourhood filter on `A`, so `X` has at most `2 ^ 2 ^ #A` points,
`DenseRange.lift_mk_le_two_pow_two_pow`.

For a Fréchet–Urysohn space there is also the bound `#A ^ ℵ₀`, which is stronger when `A` is
infinite: `DenseRange.lift_mk_le_pow_aleph0` in `TauCeti.Topology.Sequences.Small`.
-/

public section

universe u v

open Cardinal Filter Topology

/-- A Hausdorff space that receives a map with dense range from `A` has cardinality at most
`2 ^ 2 ^ #A`. -/
theorem DenseRange.lift_mk_le_two_pow_two_pow {X : Type u} {A : Type v} [TopologicalSpace X]
    [T2Space X] {f : A → X} (hf : DenseRange f) :
    Cardinal.lift.{v} #X ≤ (2 : Cardinal) ^ (2 : Cardinal) ^ Cardinal.lift.{u} #A := by
  have hinj : Function.Injective (fun x : X ↦ (comap f (𝓝 x)).sets) := by
    intro x y hxy
    have : (comap f (𝓝 x)).NeBot := comap_neBot fun _ ht ↦ hf.mem_nhds ht
    exact tendsto_nhds_unique tendsto_comap (tendsto_iff_comap.2 (filter_eq hxy).le)
  simpa [mk_set] using lift_mk_le_lift_mk_of_injective hinj
