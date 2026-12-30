/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma

/-!
# Completely regular spaces

A weakly locally compact `R₁` space, in particular a locally compact Hausdorff space, is
completely regular (`TauCeti.completelyRegularSpace_of_locallyCompact`): Urysohn's lemma separates
the compact closure of a point from a closed set not containing the point. Mathlib registers the
corresponding instance of `RegularSpace`. So every Hausdorff space locally homeomorphic to a
finite-dimensional real normed space, such as a surface, is completely regular, and continuous real
functions separate its points.

A finite subset `s` of a completely regular `T₁` space is mapped injectively into a finite power of
`ℝ` by a continuous map sending a chosen point to `0` (`Set.Finite.exists_continuousMap_injOn`):
take a coordinate for each ordered pair of distinct points of `s`, separating them.
-/

public section

open Set

universe u

namespace TauCeti

/-- A weakly locally compact `R₁` space, in particular a locally compact Hausdorff space, is
completely regular: Urysohn's lemma separates the compact closure of a point from every closed set
not containing it. -/
-- see Note [lower instance priority]
instance (priority := 100) completelyRegularSpace_of_locallyCompact {X : Type*}
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [R1Space X] : CompletelyRegularSpace X where
  completely_regular x K hK hx := by
    have hd : Disjoint (closure {x}) K := disjoint_left.2 fun y hy hyK ↦
      hx ((specializes_iff_mem_closure.2 hy).symm.mem_closed hK hyK)
    obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isCompact isCompact_closure_singleton
      hK hd
    exact ⟨fun y ↦ ⟨f y, hf y⟩, by fun_prop, Subtype.ext (hf₀ (subset_closure rfl)),
      fun y hy ↦ Subtype.ext (hf₁ hy)⟩

end TauCeti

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

/-- Continuous scalar functions distinguish points of a Tychonoff space. -/
theorem ContinuousMap.exists_apply_ne_of_ne {X 𝕜 : Type*} [TopologicalSpace X] [T35Space X]
    [RCLike 𝕜] {x y : X} (h : x ≠ y) : ∃ f : C(X, 𝕜), f x ≠ f y := by
  obtain ⟨f, hf, hne⟩ := separatesPoints_continuous_of_t35Space h
  exact ⟨⟨fun t ↦ (f t : 𝕜), RCLike.continuous_ofReal.comp hf⟩, by simpa using hne⟩
