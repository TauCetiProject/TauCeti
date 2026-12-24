/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Closure
import Mathlib.Topology.Constructions

/-!
# Meagre sets and closed covers of open sets

A set `s` in a topological space `X` is meagre (`IsMeagre s`) when its complement belongs to the
`residual` filter. Consequently, meagreness is invariant under eventual equality
`s =ᶠ[residual X] t` (written `s =ᵇ t` when `Mathlib.Topology.Baire.BaireMeasurable` is open).

In a Baire space, a nonempty open set covered by countably many closed sets meets the interior of
one of them. This is the form of the Baire category theorem used in arguments that localize a
property holding at every point of an open set to an open subset where it holds uniformly.

Being a Baire space is a local property: a space in which every point has an open neighbourhood
which is a Baire space is itself one.

## Main results

* `IsMeagre.congr`: if `s` is meagre and `s =ᶠ[residual X] t`, then `t` is meagre.
* `TauCeti.isMeagre_congr`: if `s =ᶠ[residual X] t`, then `IsMeagre s ↔ IsMeagre t`.
* `TauCeti.isMeagre_iUnion_iff`: a countable union is meagre exactly when each member is.
* `Homeomorph.isMeagre_preimage`, `Homeomorph.isMeagre_image`: meagreness is invariant under
  homeomorphisms.
* `IsGδ.isMeagre_sdiff`, `IsOpen.subset_closure_of_isMeagre_sdiff`: a set in the closure of a `G_δ`
  set `s` is contained in `s` up to a meagre set; conversely, in a Baire space, an open set
  contained in `s` up to a meagre set lies in the closure of `s`.
* `BaireMeasurableSet.exists_isOpen_nonempty_isMeagre_sdiff`: a non-meagre set with the Baire
  property is comeagre in some nonempty open set.
* `IsOpen.exists_inter_interior_nonempty_of_subset_iUnion`: a countable closed cover of a nonempty
  open set `W` in a Baire space has a member whose interior meets `W`.
* `BaireSpace.of_forall_exists_isOpen`: a space covered by open Baire subspaces is a Baire space.
-/

public section

open Filter Set

/-- Meagreness transfers across eventual equality with respect to `residual X`. -/
theorem IsMeagre.congr {X : Type*} [TopologicalSpace X] {s t : Set X} (hs : IsMeagre s)
    (h : s =ᶠ[residual X] t) : IsMeagre t := by
  rw [IsMeagre, ← eventually_mem_set] at hs ⊢
  exact hs.mp (h.compl.mem_iff.mono fun _ hiff hx => hiff.1 hx)

/-- A preimage under a homeomorphism is meagre exactly when the set is. -/
@[simp]
theorem Homeomorph.isMeagre_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set Y} : IsMeagre (e ⁻¹' s) ↔ IsMeagre s :=
  ⟨fun h => by simpa only [e.image_preimage] using e.isInducing.isMeagre_image h,
    fun h => by simpa only [e.image_symm] using e.symm.isInducing.isMeagre_image h⟩

/-- An image under a homeomorphism is meagre exactly when the set is. -/
@[simp]
theorem Homeomorph.isMeagre_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set X} : IsMeagre (e '' s) ↔ IsMeagre s := by
  rw [← e.preimage_symm, e.symm.isMeagre_preimage]

/-- A non-meagre set with the Baire property is comeagre in some nonempty open set: it differs
from an open set `u` by a meagre set, so `u` is not meagre, hence nonempty. -/
theorem BaireMeasurableSet.exists_isOpen_nonempty_isMeagre_sdiff {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : BaireMeasurableSet s) (hn : ¬ IsMeagre s) :
    ∃ u, IsOpen u ∧ u.Nonempty ∧ IsMeagre (u \ s) := by
  obtain ⟨u, hu, hsu⟩ := hs.residualEq_isOpen
  exact ⟨u, hu, nonempty_of_not_isMeagre fun h ↦ hn (h.congr hsu.symm),
    hsu.mono fun _ hx hxus ↦ hxus.2 (hx.2 hxus.1)⟩

/-- A set contained in the closure of a `G_δ` set `s` is contained in `s` up to a meagre set. -/
theorem IsGδ.isMeagre_sdiff {X : Type*} [TopologicalSpace X] {s t : Set X} (hs : IsGδ s)
    (h : t ⊆ closure s) : IsMeagre (t \ s) := by
  -- Adding the open complement of `closure s` to `s` gives a dense `G_δ` set.
  have hd : Dense (s ∪ (closure s)ᶜ) := fun x ↦ by
    by_cases hx : x ∈ closure s
    · exact closure_mono subset_union_left hx
    · exact subset_closure (Or.inr hx)
  exact mem_of_superset (residual_of_dense_Gδ (hs.union isClosed_closure.isOpen_compl.isGδ) hd)
    fun x hx hxt ↦ hx.elim hxt.2 fun hxc ↦ hxc (h hxt.1)

/-- In a Baire space, an open set contained in `s` up to a meagre set lies in the closure of
`s`. -/
theorem IsOpen.subset_closure_of_isMeagre_sdiff {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U s : Set X} (hU : IsOpen U) (h : IsMeagre (U \ s)) : U ⊆ closure s :=
  ((dense_of_mem_residual h).open_subset_closure_inter hU).trans <|
    closure_mono fun _ hx ↦ not_not.1 fun hxs ↦ hx.2 ⟨hx.1, hxs⟩

/-- **The Baire category theorem for a cover of an open set.** In a Baire space, if a nonempty
open set `W` is covered by countably many closed sets, then the interior of one of them meets `W`.
For `W = univ` this is `nonempty_interior_of_iUnion_of_closed`. -/
theorem IsOpen.exists_inter_interior_nonempty_of_subset_iUnion {X ι : Type*} [TopologicalSpace X]
    [BaireSpace X] [Countable ι] {W : Set X} (hW : IsOpen W) (hne : W.Nonempty) {f : ι → Set X}
    (hf : ∀ i, IsClosed (f i)) (hcov : W ⊆ ⋃ i, f i) : ∃ i, (W ∩ interior (f i)).Nonempty := by
  -- Adding the closed complement of `W` gives a countable closed cover of the whole space.
  have hU : ⋃ o : Option ι, o.elim Wᶜ f = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ W
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
      exact mem_iUnion.2 ⟨some i, hi⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  have hc : ∀ o : Option ι, IsClosed (o.elim Wᶜ f) := by
    rintro (_ | i)
    exacts [hW.isClosed_compl, hf i]
  obtain ⟨x, hxW, hx⟩ := dense_iff_inter_open.1 (dense_iUnion_interior_of_closed hc hU) W hW hne
  obtain ⟨o, ho⟩ := mem_iUnion.1 hx
  cases o with
  | none => exact absurd hxW (interior_subset ho)
  | some i => exact ⟨i, x, hxW, ho⟩

/-- **Being a Baire space is a local property.** If every point of `X` has an open neighbourhood
which is a Baire space, then `X` is a Baire space. The converse is `IsOpen.baireSpace`. -/
theorem BaireSpace.of_forall_exists_isOpen {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ BaireSpace U) : BaireSpace X := by
  refine ⟨fun f hf hfd ↦ dense_iff_inter_open.2 fun V hV ⟨x, hx⟩ ↦ ?_⟩
  -- An open neighbourhood `U` of `x` is a Baire space, so `⋂ n, f n` is dense in it.
  obtain ⟨U, hU, hxU, _⟩ := h x
  obtain ⟨y, hyV, hy⟩ := (dense_iInter_of_isOpen_nat
    (fun n ↦ (hf n).preimage continuous_subtypeVal)
    (fun n ↦ (hfd n).preimage hU.isOpenMap_subtypeVal)).inter_open_nonempty _
      (hV.preimage continuous_subtypeVal) ⟨⟨x, hxU⟩, hx⟩
  exact ⟨y, hyV, mem_iInter.2 fun n ↦ mem_iInter.1 hy n⟩

namespace TauCeti

/-- Meagreness is invariant under eventual equality with respect to `residual X`. -/
theorem isMeagre_congr {X : Type*} [TopologicalSpace X] {s t : Set X}
    (h : s =ᶠ[residual X] t) : IsMeagre s ↔ IsMeagre t :=
  ⟨fun hs => hs.congr h, fun ht => ht.congr h.symm⟩

/-- A countable union is meagre exactly when each member is. -/
@[simp]
theorem isMeagre_iUnion_iff {X : Type*} [TopologicalSpace X] {ι : Sort*} [Countable ι]
    {s : ι → Set X} : IsMeagre (⋃ i, s i) ↔ ∀ i, IsMeagre (s i) := by
  simp only [IsMeagre, compl_iUnion, countable_iInter_mem]

end TauCeti
