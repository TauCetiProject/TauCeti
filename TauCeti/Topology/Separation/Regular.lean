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
product filter `l₁ ×ˢ l₂`. If, for each `x`, the function `f x` converges along `l₂` to `g x`,
then `g` converges to `a` along `l₁`, provided `l₂` is not trivial
(`Filter.Tendsto.tendsto_of_forall_tendsto`): the closed neighbourhoods of `a` form a basis, and
each of them contains the partial limits of the values it eventually contains. The same holds for
the partial limits in the first variable (`Filter.Tendsto.tendsto_of_forall_tendsto'`).

In a normal space, an open set containing the intersection of finitely many closed sets contains
the intersection of some open neighbourhoods of them
(`TauCeti.Topology.exists_isOpen_subset_iInter_subset`), and finitely many pairwise disjoint closed
sets have pairwise disjoint open neighbourhoods
(`TauCeti.Topology.exists_isOpen_superset_pairwise_disjoint`): separate each set `L j` from the
union of the others by open sets `A j ⊇ L j` and `B j`; then the sets `A j ∩ ⋂_{j' ≠ j} B j'` are
the neighbourhoods, since for `j ≠ j'` the first lies in `A j` and the second in `B j`.
-/

public section

open Filter Function Set Topology

namespace Filter.Tendsto

variable {α β X : Type*} [TopologicalSpace X] [RegularSpace X] {l₁ : Filter α} {l₂ : Filter β}
  {f : α → β → X} {a : X}

/-- **Partial limits in the second variable converge to the joint limit.** If `f` converges to
`a` along `l₁ ×ˢ l₂` and `f x` converges to `g x` along `l₂` for every `x`, then `g` converges to
`a` along `l₁`. -/
theorem tendsto_of_forall_tendsto [l₂.NeBot]
    (h : Tendsto (fun p : α × β ↦ f p.1 p.2) (l₁ ×ˢ l₂) (𝓝 a)) {g : α → X}
    (hg : ∀ x, Tendsto (f x) l₂ (𝓝 (g x))) : Tendsto g l₁ (𝓝 a) := by
  rw [(closed_nhds_basis a).tendsto_right_iff]
  rintro s ⟨hs, hsc⟩
  filter_upwards [(h.eventually hs).curry] with x hx
  exact hsc.mem_of_tendsto (hg x) hx

/-- **Partial limits in the first variable converge to the joint limit.** If `f` converges to
`a` along `l₁ ×ˢ l₂` and `x ↦ f x y` converges to `g y` along `l₁` for every `y`, then `g`
converges to `a` along `l₂`. -/
theorem tendsto_of_forall_tendsto' [l₁.NeBot]
    (h : Tendsto (fun p : α × β ↦ f p.1 p.2) (l₁ ×ˢ l₂) (𝓝 a)) {g : β → X}
    (hg : ∀ y, Tendsto (fun x ↦ f x y) l₁ (𝓝 (g y))) : Tendsto g l₂ (𝓝 a) :=
  tendsto_of_forall_tendsto (f := fun y x ↦ f x y) (h.comp (tendsto_snd.prodMk tendsto_fst)) hg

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

/-- **Disjoint neighbourhoods of finitely many closed sets.** In a normal space, finitely many
pairwise disjoint closed sets have pairwise disjoint open neighbourhoods. -/
theorem exists_isOpen_superset_pairwise_disjoint [NormalSpace X] {J : Type*} [Finite J]
    {L : J → Set X} (hL : ∀ j, IsClosed (L j)) (hd : Pairwise (Disjoint on L)) :
    ∃ O : J → Set X, (∀ j, IsOpen (O j)) ∧ (∀ j, L j ⊆ O j) ∧ Pairwise (Disjoint on O) := by
  -- Separate each `L j` from the union of the others.
  have hsep (j : J) : ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ L j ⊆ A ∧
      (⋃ j' ∈ ({j}ᶜ : Set J), L j') ⊆ B ∧ Disjoint A B :=
    normal_separation (hL j) ((Set.toFinite _).isClosed_biUnion fun j' _ ↦ hL j')
      (disjoint_iUnion₂_right.2 fun _ hj' ↦ hd (Ne.symm hj'))
  choose A B hA hB hLA hLB hAB using hsep
  refine ⟨fun j ↦ A j ∩ ⋂ j' ∈ ({j}ᶜ : Set J), B j',
    fun j ↦ (hA j).inter ((Set.toFinite _).isOpen_biInter fun j' _ ↦ hB j'),
    fun j x hx ↦ ⟨hLA j hx, mem_iInter₂.2 fun j' hj' ↦ hLB j' (mem_biUnion (Ne.symm hj') hx)⟩,
    fun j j' hjj' ↦ ?_⟩
  exact (hAB j).mono (fun x hx ↦ hx.1) fun x hx ↦ mem_iInter₂.1 hx.2 j hjj'

end TauCeti.Topology
