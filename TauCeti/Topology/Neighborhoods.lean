/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Neighborhoods
import Mathlib.Order.Filter.Finite

/-!
# Neighbourhoods of finite sets and finite intersections of neighbourhoods

Let `ν : Set α → ℕ∞` be monotone, zero on `∅` and subadditive, `ν (A ∪ B) ≤ ν A + ν B`, such as
an index in the sense of Lusternik and Schnirelmann. If every point of a set `K` has a
neighbourhood of index at most `1`, then `K` has an open neighbourhood whose index is at most the
number of points of `K` (`Set.exists_isOpen_superset_le_encard`): for finite `K`, take the union
of the interiors of those neighbourhoods; for infinite `K`, take `univ`.

Points close enough to `w` lie in a neighbourhood `U` of `w` and are carried by finitely many maps
continuous at `w` into given neighbourhoods of the images of `w`
(`TauCeti.inter_iInter_preimage_mem_nhds`).

## Main results

* `Set.exists_isOpen_superset_le_encard`: a set whose points have neighbourhoods of index at most
  `1` has an open neighbourhood of index at most its cardinality.
* `TauCeti.inter_iInter_preimage_mem_nhds`: a neighbourhood of `w` intersected with the preimages
  of neighbourhoods under finitely many maps continuous at `w` is a neighbourhood of `w`.
-/

public section

open Set Topology

variable {α : Type*} [TopologicalSpace α]

/-- Let `ν : Set α → ℕ∞` be monotone, zero on `∅` and subadditive. A set `K` whose points each
have a neighbourhood of index at most `1` has an open neighbourhood whose index is at most the
cardinality of `K`. -/
theorem Set.exists_isOpen_superset_le_encard (K : Set α)
    {ν : Set α → ℕ∞} (hmono : Monotone ν) (hempty : ν ∅ = 0)
    (hunion : ∀ A B, ν (A ∪ B) ≤ ν A + ν B) (hloc : ∀ x ∈ K, ∃ V ∈ 𝓝 x, ν V ≤ 1) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ν U ≤ K.encard := by
  obtain hK | hK := K.finite_or_infinite
  · induction K, hK using Set.Finite.induction_on with
    | empty => exact ⟨∅, isOpen_empty, subset_rfl, by simp [hempty]⟩
    | @insert a s ha _ ih =>
      obtain ⟨U, hUo, hsU, hU⟩ := ih fun x hx ↦ hloc x (mem_insert_of_mem a hx)
      obtain ⟨V, hV, hνV⟩ := hloc a (mem_insert a s)
      refine ⟨interior V ∪ U, isOpen_interior.union hUo,
        insert_subset (Or.inl (mem_interior_iff_mem_nhds.2 hV)) (hsU.trans subset_union_right), ?_⟩
      calc ν (interior V ∪ U) ≤ ν (interior V) + ν U := hunion _ _
        _ ≤ 1 + s.encard := add_le_add ((hmono interior_subset).trans hνV) hU
        _ = (insert a s).encard := by rw [encard_insert_of_notMem ha, add_comm]
  · exact ⟨univ, isOpen_univ, subset_univ K, by simp [hK.encard_eq]⟩

namespace TauCeti

/-- Points close enough to `w` lie in the neighbourhood `U` of `w` and are carried by each of
finitely many maps `g j`, continuous at `w`, into the neighbourhood `N j` of `g j w`. -/
theorem inter_iInter_preimage_mem_nhds {α ι : Type*} {β : ι → Type*} [TopologicalSpace α]
    [∀ j, TopologicalSpace (β j)] [Finite ι] {g : ∀ j, α → β j} {w : α}
    (hg : ∀ j, ContinuousAt (g j) w) {U : Set α} {N : ∀ j, Set (β j)} (hU : U ∈ 𝓝 w)
    (hN : ∀ j, N j ∈ 𝓝 (g j w)) : U ∩ ⋂ j, g j ⁻¹' N j ∈ 𝓝 w :=
  Filter.inter_mem hU <| Filter.iInter_mem.2 fun j ↦ (hg j).preimage_mem_nhds (hN j)

end TauCeti
