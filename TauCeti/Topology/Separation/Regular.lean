/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Order.Filter.Curry

/-!
# Iterated limits in regular spaces, and neighbourhoods in normal spaces

Let `f` be a function of two variables with values in a regular space, converging to `a` along a
product filter `l₁ ×ˢ l₂`. If, for `x` eventually along `l₁`, the function `f x` converges along
`l₂` to `g x`, then `g` converges to `a` along `l₁`, provided `l₂` is not trivial
(`Filter.Tendsto.tendsto_of_eventually_tendsto`): the closed neighbourhoods of `a` form a basis, and
each of them contains the partial limits of the values it eventually contains. The same holds for
the partial limits in the first variable (`Filter.Tendsto.tendsto_of_eventually_tendsto'`). In
particular, if the partial limits in the first variable exist near a non-isolated point `b`, off `b`
itself, and are the values of a map continuous at `b`, then the joint limit at `b` is the value of
that map (`Filter.Tendsto.eq_of_eventually_tendsto_nhdsNE`).

In a normal space, an open set containing the intersection of finitely many closed sets contains
the intersection of some open neighbourhoods of them
(`TauCeti.Topology.exists_isOpen_subset_iInter_subset`).
-/

public section

open Filter Topology

namespace Filter.Tendsto

variable {α β X : Type*} [TopologicalSpace X] [RegularSpace X] {l₁ : Filter α} {l₂ : Filter β}
  {f : α → β → X} {a : X}

/-- **Partial limits in the second variable converge to the joint limit.** If `f` converges to
`a` along `l₁ ×ˢ l₂` and `f x` converges to `g x` along `l₂` for `x` eventually along `l₁`, then
`g` converges to `a` along `l₁`. -/
theorem tendsto_of_eventually_tendsto [l₂.NeBot]
    (h : Tendsto (fun p : α × β ↦ f p.1 p.2) (l₁ ×ˢ l₂) (𝓝 a)) {g : α → X}
    (hg : ∀ᶠ x in l₁, Tendsto (f x) l₂ (𝓝 (g x))) : Tendsto g l₁ (𝓝 a) := by
  rw [(closed_nhds_basis a).tendsto_right_iff]
  rintro s ⟨hs, hsc⟩
  filter_upwards [(h.eventually hs).curry, hg] with x hx hgx
  exact hsc.mem_of_tendsto hgx hx

/-- **Partial limits in the first variable converge to the joint limit.** If `f` converges to
`a` along `l₁ ×ˢ l₂` and `x ↦ f x y` converges to `g y` along `l₁` for `y` eventually along `l₂`,
then `g` converges to `a` along `l₂`. -/
theorem tendsto_of_eventually_tendsto' [l₁.NeBot]
    (h : Tendsto (fun p : α × β ↦ f p.1 p.2) (l₁ ×ˢ l₂) (𝓝 a)) {g : β → X}
    (hg : ∀ᶠ y in l₂, Tendsto (fun x ↦ f x y) l₁ (𝓝 (g y))) : Tendsto g l₂ (𝓝 a) :=
  tendsto_of_eventually_tendsto (f := fun y x ↦ f x y)
    (h.comp (tendsto_snd.prodMk tendsto_fst)) hg

/-- **A joint limit at a non-isolated point is the value of the pointwise limit off the point.** If
`f` converges to `a` along `l ×ˢ 𝓝 b`, and near `b`, off `b` itself, `x ↦ f x y` converges to `g y`
along `l`, for a map `g` continuous at `b`, then `a = g b`. -/
theorem eq_of_eventually_tendsto_nhdsNE {α Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [T3Space X] {l : Filter α} [l.NeBot] {b : Y} [(𝓝[≠] b).NeBot] {f : α → Y → X} {g : Y → X}
    {a : X} (h : Tendsto (fun p : α × Y ↦ f p.1 p.2) (l ×ˢ 𝓝 b) (𝓝 a))
    (hf : ∀ᶠ y in 𝓝[≠] b, Tendsto (fun x ↦ f x y) l (𝓝 (g y))) (hg : ContinuousAt g b) :
    a = g b :=
  tendsto_nhds_unique
    ((h.mono_left (prod_mono_right l nhdsWithin_le_nhds)).tendsto_of_eventually_tendsto' hf)
    (hg.mono_left nhdsWithin_le_nhds)

end Filter.Tendsto

namespace TauCeti.Topology

variable {X : Type*} [TopologicalSpace X]

/-- In a normal space, an open set containing the intersection of finitely many closed sets contains
the intersection of some open neighbourhoods of them. -/
theorem exists_isOpen_subset_iInter_subset [NormalSpace X] {J : Type*} [Finite J]
    {L : J → Set X} (hL : ∀ j, IsClosed (L j)) {W : Set X} (hW : IsOpen W)
    (h : ⋂ j, L j ⊆ W) :
    ∃ O : J → Set X, (∀ j, IsOpen (O j)) ∧ (∀ j, L j ⊆ O j) ∧ ⋂ j, O j ⊆ W := by
  have hmem : W ∈ ⨅ j, 𝓝ˢ (L j) := nhdsSet_iInter_eq hL ▸ hW.mem_nhdsSet.2 h
  obtain ⟨t, ht, rfl⟩ := (Filter.mem_iInf_of_finite _).1 hmem
  choose O hO hLO hOt using fun j ↦ mem_nhdsSet_iff_exists.1 (ht j)
  exact ⟨O, hO, hLO, Set.iInter_mono hOt⟩

end TauCeti.Topology
