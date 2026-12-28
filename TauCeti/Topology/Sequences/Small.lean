/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Sequences

/-!
# Cardinality of a Hausdorff Fréchet–Urysohn space with a dense subset

In a Hausdorff Fréchet–Urysohn space, sequences bound the cardinality of the space. If a map from
`A` to it has dense range, then it has at most `#A ^ ℵ₀` points, `DenseRange.lift_mk_le_pow_aleph0`.
-/

public section

universe u v

open Cardinal Filter Topology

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
