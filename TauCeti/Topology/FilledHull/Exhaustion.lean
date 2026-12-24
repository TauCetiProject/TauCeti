/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledIn
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Filled hulls in the bornology of relatively compact sets

This file studies `TauCeti.fillIn univ K` in the whole space: filling `K` adds the connected
components of `Kᶜ` whose closures are compact. The basic API of `fillIn univ`, including
membership (`TauCeti.mem_fillIn_univ_iff`), component containment
(`TauCeti.connectedComponentIn_compl_subset_fillIn_univ`), closedness and frontier containment for
closed sets (`IsClosed.isClosed_fillIn_univ`, `IsClosed.frontier_fillIn_univ_subset`), and the
bridge `Set.fillIn_univ_eq_filledHull_relativelyCompact` to `TauCeti.filledHull` for the bornology
of relatively compact sets, lives in `TauCeti/Topology/FilledIn.lean`. This file records the
structural facts about filled hulls needed for hole-filling exhaustions:

* if `K` is closed and `K ⊆ interior K'`, then `fillIn univ K ⊆ interior (fillIn univ K')`
  (strict nesting of filled hulls);
* in a preconnected, locally connected space, the filled hull of a preconnected closed set is
  preconnected (`TauCeti.isPreconnected_fillIn_univ`), and that of a nonempty preconnected closed
  set is connected (`TauCeti.isConnected_fillIn_univ`);
* the filled hull of a compact set is compact in a locally compact Hausdorff space
  (`TauCeti.isCompact_fillIn_univ`);
* every connected component of the complement of a filled hull has noncompact closure
  (`TauCeti.not_isCompact_closure_connectedComponentIn_compl_fillIn_univ`).

## Main results

* `IsClosed.fillIn_univ_subset_interior`: strict nesting under `K ⊆ interior K'` for closed `K`.
* `TauCeti.isPreconnected_fillIn_univ`, `TauCeti.isConnected_fillIn_univ` and
  `TauCeti.isCompact_fillIn_univ`: connectedness and compactness of filled hulls.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- If a preconnected set `A` contains a point `a` in the closure of a preconnected set `B`, then
`A ∪ B` is preconnected: the two pieces attach at `a`. This is the attachment argument behind the
connectedness of filled hulls and of their interiors. -/
theorem _root_.IsPreconnected.union_of_mem_of_mem_closure {A B : Set X} {a : X}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (haA : a ∈ A) (haB : a ∈ closure B) :
    IsPreconnected (A ∪ B) := by
  have hB' : IsPreconnected (insert a B) :=
    hB.subset_closure (subset_insert a B) (insert_subset haB subset_closure)
  have hEq : A ∪ insert a B = A ∪ B := by
    ext x
    simp only [mem_union, mem_insert_iff]
    constructor
    · rintro (hxA | rfl | hxB)
      · exact Or.inl hxA
      · exact Or.inl haA
      · exact Or.inr hxB
    · rintro (hxA | hxB)
      · exact Or.inl hxA
      · exact Or.inr (Or.inr hxB)
  rw [← hEq]
  exact hA.union' ⟨a, haA, mem_insert_iff.mpr (Or.inl rfl)⟩ hB'

/-- **Strict nesting of filled hulls.** If `K` is closed and `K` lies in the interior of `K'`,
then the filled hull of `K` lies in the interior of the filled hull of `K'`. Only `K` is required
to be closed. -/
theorem _root_.IsClosed.fillIn_univ_subset_interior [LocallyConnectedSpace X] {K K' : Set X}
    (hK : IsClosed K) (hsub : K ⊆ interior K') :
    fillIn univ K ⊆ interior (fillIn univ K') := by
  have hle : fillIn univ K ⊆ fillIn univ K' :=
    (fillIn univ).monotone (hsub.trans interior_subset)
  refine subset_closure.trans (closure_subset_interior_of_subset_of_disjoint_frontier hle ?_)
  rw [Set.disjoint_left]
  intro x hxfr hxfr'
  have hxK : x ∈ K := hK.frontier_fillIn_univ_subset hxfr
  have hxint : x ∈ interior (fillIn univ K') :=
    interior_mono ((fillIn univ).le_closure K') (hsub hxK)
  exact Set.disjoint_left.mp disjoint_interior_frontier hxint hxfr'

/-- **The filled hull of a preconnected closed set is preconnected.** In a preconnected, locally
connected space, filling in the relatively compact complementary components of a preconnected
closed set `K` produces a preconnected set. When `K` is nonempty, every complementary component of
`K` with compact closure has closure meeting `K`, so the filled hull is a union of preconnected
sets all meeting `K`. The empty case is handled separately: `fillIn univ ∅` is either empty or the
whole space. -/
theorem isPreconnected_fillIn_univ [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hKpre : IsPreconnected K) :
    IsPreconnected (fillIn univ K) := by
  set S := fillIn univ K
  by_cases hKne : K.Nonempty
  · have hKne' : K.Nonempty := hKne
    obtain ⟨k, hkK⟩ := hKne
    refine isPreconnected_of_forall k fun y hyS => ?_
    by_cases hyK : y ∈ K
    · exact ⟨K, (fillIn univ).le_closure K, hkK, hyK, hKpre⟩
    · have hyKc : y ∈ Kᶜ := hyK
      set U := connectedComponentIn Kᶜ y
      have hyU : y ∈ U := mem_connectedComponentIn hyKc
      have hUsubS : U ⊆ S := by
        simpa [U, S] using connectedComponentIn_compl_subset_fillIn_univ (K := K) hyS
      have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
      -- The closure of `U` meets `K` at a frontier point of `K`.
      have hmeet : (K ∩ closure U).Nonempty := by
        obtain ⟨a, ha⟩ := nonempty_frontier_connectedComponentIn_compl hKne' hyKc
        have haCl : a ∈ closure U := by simpa [U] using frontier_subset_closure ha
        have haK : a ∈ K := by
          have hfront : a ∈ frontier K :=
            (frontier_connectedComponentIn_compl_subset_frontier (A := K) y) ha
          exact hK.frontier_subset hfront
        exact ⟨a, haK, haCl⟩
      obtain ⟨a, haK, haCl⟩ := hmeet
      have hpre : IsPreconnected (K ∪ U) :=
        hKpre.union_of_mem_of_mem_closure hUpre haK haCl
      exact ⟨K ∪ U, union_subset ((fillIn univ).le_closure K) hUsubS, Or.inl hkK,
        Or.inr hyU, hpre⟩
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst K
    change IsPreconnected (fillIn univ (∅ : Set X))
    by_cases hc : IsCompact (univ : Set X)
    · have hS : fillIn univ (∅ : Set X) = univ := by
        refine subset_antisymm (subset_univ _) fun x _ => ?_
        rw [mem_fillIn_univ_iff]
        simpa [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] using hc
      rw [hS]
      exact isPreconnected_univ
    · have hS : fillIn univ (∅ : Set X) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        rw [mem_fillIn_univ_iff] at hx
        exact hc (by
          simpa [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] using hx)
      rw [hS]
      exact isPreconnected_empty

/-- The filled hull of a compact set is compact, in a locally compact, locally connected Hausdorff
space without compact connected components. -/
theorem isCompact_fillIn_univ [T2Space X] [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsCompact K) :
    IsCompact (fillIn univ K) := by
  have hcompact := hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hX
  have hset : {x | IsCompact (closure (connectedComponentIn Kᶜ x))} = fillIn univ K := by
    ext x
    simp [mem_fillIn_univ_iff]
  rwa [hset] at hcompact

/-- The filled hull of a nonempty preconnected closed set is connected. -/
theorem isConnected_fillIn_univ [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hKpre : IsPreconnected K) (hKne : K.Nonempty) :
    IsConnected (fillIn univ K) :=
  ⟨hKne.mono ((fillIn univ).le_closure K), isPreconnected_fillIn_univ hK hKpre⟩

end TauCeti
