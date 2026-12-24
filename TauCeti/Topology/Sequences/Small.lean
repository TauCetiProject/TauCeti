/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.Sequences

/-!
# Sizes of closures and of spaces with a dense subset

In a Hausdorff Fréchet–Urysohn space, for instance a metric space, every point of the closure of
a set `s` is the limit of a sequence in `s`, and that limit is unique. So the closure of `s` is
the image of the type of convergent sequences in `s` under the limit map, and it is `w`-small
whenever `s` is, `Set.small_closure`.

This bounds the size of the closed subspace of a Hilbert space spanned by a small set of vectors,
which is how a representation on a large Hilbert space is reduced to subrepresentations on
Hilbert spaces in a fixed universe.

The same sequences bound the cardinality of the space itself: if a map from `A` to it has dense
range, then it has at most `#A ^ ℵ₀` points, `DenseRange.lift_mk_le_pow_aleph0`.

Without the Fréchet–Urysohn hypothesis, a point of a Hausdorff space is still determined by the
trace of its neighbourhood filter on `A`, so the space has at most `2 ^ 2 ^ #A` points,
`DenseRange.lift_mk_le_two_pow_two_pow`.
-/

public section

universe u v w

open Cardinal Filter Topology

namespace Set

/-- In a Hausdorff Fréchet–Urysohn space, the closure of a `w`-small set is `w`-small. -/
theorem small_closure {X : Type*} [TopologicalSpace X] [FrechetUrysohnSpace X] [T2Space X]
    (s : Set X) [Small.{w} s] : Small.{w} (closure s) := by
  let lim : {u : ℕ → s // ∃ x, Tendsto (fun n => (u n : X)) atTop (𝓝 x)} → X :=
    fun u => have : Nonempty X := ⟨u.val 0⟩; limUnder atTop fun n => (u.val n : X)
  refine small_subset (s := Set.range lim) fun x hx => ?_
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hx
  exact ⟨⟨fun n => ⟨u n, hu n⟩, x, hux⟩, hux.limUnder_eq⟩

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
