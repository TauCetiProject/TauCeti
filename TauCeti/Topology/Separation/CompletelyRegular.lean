/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Finite subsets of completely regular spaces

A finite subset `s` of a completely regular `T₁` space is mapped injectively into a finite power of
`ℝ` by a continuous map sending a chosen point to `0` (`Set.Finite.exists_continuousMap_injOn`):
take a coordinate for each ordered pair of distinct points of `s`, separating them.
-/

public section

open Set

universe u

/-- A finite subset `s` of a completely regular `T₁` space is mapped injectively into a finite
power of `ℝ` by a continuous map sending a chosen point `x₀` to `0`: a coordinate for each ordered
pair of distinct points of `s`, separating them. -/
theorem Set.Finite.exists_continuousMap_injOn {X : Type u} [TopologicalSpace X] [T35Space X]
    {s : Set X} (hs : s.Finite) (x₀ : X) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : C(X, ι → ℝ)), g x₀ = 0 ∧ InjOn g s := by
  have hT : {p : X × X | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2}.Finite :=
    (hs.prod hs).subset fun p hp => ⟨hp.1, hp.2.1⟩
  choose f hf hne using fun p : {p : X × X | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2} =>
    separatesPoints_continuous_of_t35Space p.property.2.2
  exact ⟨_, hT.fintype, ⟨fun x p => f p x - f p x₀,
    continuous_pi fun p => (hf p).sub continuous_const⟩, funext fun p => sub_self _,
    fun a ha b hb hab => by_contra fun h =>
      hne ⟨(a, b), ha, hb, h⟩ (sub_left_inj.1 (congrFun hab ⟨(a, b), ha, hb, h⟩))⟩
