/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Closures of small sets and cardinality bounds in Hausdorff spaces

In a Hausdorff space, a point of the closure of a set `s` is determined by the trace of its
neighbourhood filter on `s`. So the closure of `s` is `w`-small whenever `s` is,
`Set.small_closure`.

This bounds the size of the closed subspace of a Hilbert space spanned by a small set of vectors,
which is how a representation on a large Hilbert space is reduced to subrepresentations on
Hilbert spaces in a fixed universe.

Let `f : A → X` be a map with dense range into a Hausdorff space. A point of `X` is determined by
the trace of its neighbourhood filter on `A` (`DenseRange.injective_comap_nhds_sets`).
Thus `X` has at most `2 ^ 2 ^ #A` points (`DenseRange.lift_mk_le_two_pow_two_pow`), and if
`A` is `w`-small then so is `X` (`DenseRange.small`).

For a Fréchet–Urysohn space there is also the bound `#A ^ ℵ₀`, which is stronger when `A` is
infinite: `DenseRange.lift_mk_le_pow_aleph0` in `TauCeti.Topology.Sequences.Small`.
-/

public section

universe u v w

open Cardinal Filter Topology

/-- For a map with dense range into a Hausdorff space, the sets in the pullback of a point's
neighbourhood filter determine that point. -/
theorem DenseRange.injective_comap_nhds_sets {X : Type u} {A : Type v} [TopologicalSpace X]
    [T2Space X] {f : A → X} (hf : DenseRange f) :
    Function.Injective (fun x : X ↦ (comap f (𝓝 x)).sets) := by
  intro x y hxy
  have : (comap f (𝓝 x)).NeBot := comap_neBot fun _ ht ↦ hf.mem_nhds ht
  exact tendsto_nhds_unique tendsto_comap (tendsto_iff_comap.2 (filter_eq hxy).le)

/-- A Hausdorff space that receives a map with dense range from `A` has cardinality at most
`2 ^ 2 ^ #A`. -/
theorem DenseRange.lift_mk_le_two_pow_two_pow {X : Type u} {A : Type v} [TopologicalSpace X]
    [T2Space X] {f : A → X} (hf : DenseRange f) :
    Cardinal.lift.{v} #X ≤ (2 : Cardinal) ^ (2 : Cardinal) ^ Cardinal.lift.{u} #A := by
  simpa [mk_set] using lift_mk_le_lift_mk_of_injective hf.injective_comap_nhds_sets

/-- A Hausdorff space that receives a map with dense range from a `w`-small type is `w`-small. -/
theorem DenseRange.small {X : Type u} {A : Type v} [TopologicalSpace X] [T2Space X]
    [Small.{w} A] {f : A → X} (hf : DenseRange f) : Small.{w} X :=
  small_of_injective hf.injective_comap_nhds_sets

namespace Set

/-- In a Hausdorff space, the closure of a `w`-small set is `w`-small: a point of the closure is
determined by the trace of its neighbourhood filter on the set. -/
theorem small_closure {X : Type*} [TopologicalSpace X] [T2Space X] (s : Set X) [Small.{w} s] :
    Small.{w} (closure s) :=
  ((denseRange_inclusion_iff (subset_closure : s ⊆ closure s)).2 subset_rfl).small

end Set
