/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Sequences

/-!
# Sizes of closures and of spaces with a dense subset

In a Hausdorff space, a point of the closure of a set `s` is determined by the trace of its
neighbourhood filter on `s`. So the closure of `s` is `w`-small whenever `s` is,
`Set.small_closure`.

This bounds the size of the closed subspace of a Hilbert space spanned by a small set of vectors,
which is how a representation on a large Hilbert space is reduced to subrepresentations on
Hilbert spaces in a fixed universe.

In a Fréchet–Urysohn space, sequences bound the cardinality of the space itself: if a map from
`A` to it has dense range, then it has at most `#A ^ ℵ₀` points, `DenseRange.lift_mk_le_pow_aleph0`.
-/

public section

universe u v w

open Cardinal Filter Topology

namespace Set

/-- In a Hausdorff space, the closure of a `w`-small set is `w`-small: a point of the closure is
determined by the trace of its neighbourhood filter on the set. -/
theorem small_closure {X : Type*} [TopologicalSpace X] [T2Space X] (s : Set X) [Small.{w} s] :
    Small.{w} (closure s) := by
  refine small_of_injective (β := Set (Set s))
    (f := fun x : closure s ↦ (Filter.comap ((↑) : s → X) (𝓝 x.val)).sets) fun x y hxy ↦ ?_
  have hxy : Filter.comap ((↑) : s → X) (𝓝 x.val) = Filter.comap (↑) (𝓝 y.val) :=
    Filter.filter_eq hxy
  have : (Filter.comap ((↑) : s → X) (𝓝 x.val)).NeBot := mem_closure_iff_comap_neBot.mp x.property
  exact Subtype.ext
    (tendsto_nhds_unique Filter.tendsto_comap (Filter.tendsto_comap.mono_left hxy.le))

end Set

/-- A Hausdorff Fréchet–Urysohn space that receives a map with dense range from `A` has cardinality
at most `#A ^ ℵ₀`. -/
theorem DenseRange.lift_mk_le_pow_aleph0 {X : Type u} {A : Type v} [TopologicalSpace X] [T2Space X]
    [FrechetUrysohnSpace X] {f : A → X} (hf : DenseRange f) :
    Cardinal.lift.{v} #X ≤ Cardinal.lift.{u} #A ^ ℵ₀ := by
  have h (x : X) : ∃ a : ℕ → A, Tendsto (f ∘ a) atTop (𝓝 x) := by
    obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 (hf x)
    choose a ha using hy
    exact ⟨a, by rwa [show f ∘ a = y from funext ha]⟩
  choose a ha using h
  have hinj : Function.Injective a := fun x y hxy ↦ tendsto_nhds_unique (ha x) (hxy ▸ ha y)
  simpa [mk_arrow] using lift_mk_le_lift_mk_of_injective hinj
