/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Spectral.Prespectral
import Mathlib.Order.Disjointed

/-!
# Finite partitions of quasi-compact constructible sets

A constructible subset of a quasi-compact space is quasi-compact. So a property of the small subsets
of a constructible set, which holds near each of its points, holds for the members of a finite
partition into constructible sets.

## Main results

* `Topology.IsConstructible.isRetrocompact`: a constructible set is retrocompact.
* `Topology.IsConstructible.isCompact`: a constructible subset of a quasi-compact space is
  quasi-compact.
* `Topology.IsConstructible.exists_finite_partition`: on a quasi-separated space with a basis of
  quasi-compact open sets, a quasi-compact, constructible and locally closed set has a finite
  partition into constructible locally closed sets with a given property, if each point has an open
  neighbourhood `V` such that all subsets of the set in `V` have this property.

## References

* [Stacks: Tag 04ZC](https://stacks.math.columbia.edu/tag/04ZC).
-/

public section

open Set TopologicalSpace Function

namespace Topology.IsConstructible

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- A constructible set meets every quasi-compact open set in a quasi-compact set. -/
theorem isRetrocompact (hs : IsConstructible s) : IsRetrocompact s := by
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun s hs t ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    intro W hW hw
    rw [sdiff_inter_right_comm]
    exact (hU.2 hW hw).diff hV.1
  | sup s _ t _ hs ht => exact hs.union ht

/-- A constructible subset of a quasi-compact space is quasi-compact. -/
theorem isCompact [CompactSpace X] (hs : IsConstructible s) : IsCompact s :=
  hs.isRetrocompact.isCompact

/-- Let `s` be a quasi-compact, constructible and locally closed subset of a quasi-separated space
with a basis of quasi-compact open sets. If each point of `s` has an open neighbourhood `V` such
that `Q` holds for all subsets of `s` contained in `V`, then `s` is the disjoint union of finitely
many constructible locally closed sets for which `Q` holds. -/
theorem exists_finite_partition [QuasiSeparatedSpace X] [PrespectralSpace X]
    (hs : IsConstructible s) (hs' : IsLocallyClosed s) (hsc : IsCompact s) {Q : Set X → Prop}
    (h : ∀ x ∈ s, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ A ⊆ s, A ⊆ V → Q A) :
    ∃ (n : ℕ) (Z : Fin n → Set X), (∀ i, IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
      Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = s ∧ ∀ i, Q (Z i) := by
  have near : ∀ x : s, ∃ O : Set X, IsOpen O ∧ IsCompact O ∧ x.val ∈ O ∧
      ∀ A ⊆ s, A ⊆ O → Q A := fun x ↦ by
    obtain ⟨V, hV, hxV, hQ⟩ := h x x.property
    obtain ⟨O, ⟨hO, hO'⟩, hxO, hOV⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxV hV
    exact ⟨O, hO, hO', hxO, fun A hA hAO ↦ hQ A hA (hAO.trans hOV)⟩
  choose O hO hO' hxO hQ using near
  obtain ⟨t, ht⟩ := hsc.elim_finite_subcover O hO fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩
  let U : Fin t.card → Set X := fun i ↦ O (t.equivFin.symm i)
  have hU : ∀ i, IsConstructible (disjointed U i) ∧ IsLocallyClosed (disjointed U i) := fun i ↦
    disjointedRec (p := fun A ↦ IsConstructible A ∧ IsLocallyClosed A)
      (fun A j hA ↦ ⟨hA.1.sdiff ((hO' _).isConstructible (hO _)),
        hA.2.inter (hO _).isClosed_compl.isLocallyClosed⟩)
      ⟨(hO' _).isConstructible (hO _), (hO _).isLocallyClosed⟩
  refine ⟨t.card, fun i ↦ s ∩ disjointed U i, fun i ↦ ⟨hs.inter (hU i).1, hs'.inter (hU i).2⟩,
    fun i j hij ↦ (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right, ?_,
    fun i ↦ hQ _ _ inter_subset_left (inter_subset_right.trans (disjointed_subset U i))⟩
  rw [← inter_iUnion, iUnion_disjointed, inter_eq_left]
  refine ht.trans (iUnion₂_subset fun x hx y hy ↦ mem_iUnion.2 ⟨t.equivFin ⟨x, hx⟩, ?_⟩)
  simpa only [U, Equiv.symm_apply_apply] using hy

end Topology.IsConstructible
