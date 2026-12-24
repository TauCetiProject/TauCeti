/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledIn.Basic
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents

/-!
# Preconnectedness of the interior of a filled hull

Let `K ⊆ X` be a set in a preconnected, locally connected space, and let `L = fillIn univ K` be its
filled hull. This file proves that the open set `interior L` is preconnected under an explicit
local regularity interface on `K`:

* `IsPreconnected (interior K)` (no nonemptiness is required: empty `K` is handled separately);
* `closure (interior K) = K` (`K` is regular closed);
* every frontier point of `K` has an open neighbourhood `U` on which the complement `U ∩ Kᶜ` is
  preconnected (local preconnectedness of the complement: no other complementary component
  accumulates at the frontier point).

Under these hypotheses, every complementary component `C` of `K` with compact closure attaches to
`K` along frontier points `a ∈ closure C ∩ frontier K`, which become interior points of `L`; the
union `interior K ∪ (frontier K ∩ interior L) ∪ ⋃ C` is then preconnected. The empty case uses
`TauCeti.fillIn_univ_empty_eq_empty_or_univ`.

A caller of `IsRegularForFillIn` must supply preconnectedness of `interior K`, regular closedness of
`K`, and local preconnectedness of the complement at every frontier point. This file does not
construct witnesses for particular classes of sets.

## Main results

* `TauCeti.IsRegularForFillIn`: the explicit local regularity interface on `K`, with the derived
  lemmas `TauCeti.IsRegularForFillIn.isClosed` and `TauCeti.IsRegularForFillIn.nonempty_iff`.
* `TauCeti.isPreconnected_interior_fillIn_univ`: the interior of the filled hull is preconnected
  under `IsRegularForFillIn K`.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Explicit local regularity interface for a set `K` whose filled hull is used as an exhaustion
stage. It says that `K` has preconnected interior, is regular closed, and has locally preconnected
complement at every frontier point: near a frontier point, the complement of `K` is preconnected,
so only one complementary component of `K` can accumulate there. -/
structure IsRegularForFillIn (K : Set X) : Prop where
  /-- The interior of `K` is preconnected. -/
  isPreconnected_interior : IsPreconnected (interior K)
  /-- `K` is regular closed: `K = closure (interior K)`. -/
  closure_interior_eq : closure (interior K) = K
  /-- Local preconnectedness of the complement: every frontier point has an open neighbourhood
  whose intersection with the complement of `K` is preconnected. -/
  exists_isOpen_isPreconnected_inter_compl :
    ∀ x ∈ frontier K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ Kᶜ)

namespace IsRegularForFillIn

variable {K : Set X}

/-- A set satisfying `IsRegularForFillIn` is closed, being the closure of its interior. -/
theorem isClosed (hK : IsRegularForFillIn K) : IsClosed K := by
  rw [← hK.closure_interior_eq]
  exact isClosed_closure

/-- A set satisfying `IsRegularForFillIn` is nonempty exactly when its interior is nonempty. -/
theorem nonempty_iff (hK : IsRegularForFillIn K) : K.Nonempty ↔ (interior K).Nonempty := by
  constructor
  · intro h
    by_contra h'
    rw [Set.not_nonempty_iff_eq_empty] at h'
    obtain ⟨x, hx⟩ := h
    rw [← hK.closure_interior_eq, h', closure_empty] at hx
    exact hx
  · exact fun h => h.mono interior_subset

end IsRegularForFillIn

variable [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- A set satisfying `IsRegularForFillIn` has the local attachment property: every complementary
component of `K` with compact closure touching `K` does so at a frontier point which is an interior
point of the filled hull. -/
private theorem attachment_mem_interior_fillIn_univ
    {K : Set X} (hK : IsRegularForFillIn K) (hKne : K.Nonempty) {y : X} (hy : y ∈ Kᶜ)
    (hcomp : IsCompact (closure (connectedComponentIn Kᶜ y))) :
    ∃ a : X, a ∈ closure (connectedComponentIn Kᶜ y) ∩ frontier K ∧
      a ∈ interior (fillIn univ K) := by
  set U := connectedComponentIn Kᶜ y
  have hyH : y ∈ fillIn univ K := mem_fillIn_univ_iff.mpr (by simpa [U] using hcomp)
  have hUL : U ⊆ fillIn univ K := by
    intro z hz
    rw [mem_fillIn_univ_iff]
    rw [mem_fillIn_univ_iff] at hyH
    rwa [← connectedComponentIn_eq hz]
  -- The component's closure meets `K` at a frontier point of `K`.
  obtain ⟨a, ha_clU, ha_front⟩ :=
    exists_mem_closure_connectedComponentIn_compl_inter_frontier hKne hy
  -- Local preconnectedness of the complement: a neighbourhood of `a` is contained in `K ∪ U`.
  obtain ⟨V, hVopen, haV, hVpre⟩ := hK.exists_isOpen_isPreconnected_inter_compl a ha_front
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp (by simpa [U] using ha_clU) V hVopen haV
  have hzKc : z ∈ Kᶜ := connectedComponentIn_subset Kᶜ y hzU
  have hzVKc : z ∈ V ∩ Kᶜ := ⟨hzV, hzKc⟩
  have hVcomp : V ∩ Kᶜ ⊆ U := by
    have hsub := hVpre.subset_connectedComponentIn hzVKc inter_subset_right
    -- `hsub : V ∩ Kᶜ ⊆ connectedComponentIn Kᶜ z`, and `connectedComponentIn Kᶜ z = U`.
    have hzeq : connectedComponentIn Kᶜ z = U := (connectedComponentIn_eq hzU).symm
    rwa [hzeq] at hsub
  have hVsubKL : V ⊆ K ∪ U := by
    intro w hwV
    by_cases hwK : w ∈ K
    · exact Or.inl hwK
    · exact Or.inr (hVcomp ⟨hwV, hwK⟩)
  have hVsubS : V ⊆ interior (fillIn univ K) := by
    refine interior_maximal ?_ hVopen
    intro w hwV
    rcases hVsubKL hwV with hwK | hwU
    · exact (fillIn univ).le_closure K hwK
    · exact hUL hwU
  exact ⟨a, ⟨by simpa [U] using ha_clU, ha_front⟩, hVsubS haV⟩

/-- The nonempty case of preconnectedness of the interior of a filled hull. -/
private theorem isPreconnected_interior_fillIn_univ_of_nonempty {K : Set X}
    (hK : IsRegularForFillIn K) (hKne : K.Nonempty) :
    IsPreconnected (interior (fillIn univ K)) := by
  set S := interior (fillIn univ K)
  obtain ⟨x0, hx0⟩ := hK.nonempty_iff.mp hKne
  have hKsubL : K ⊆ fillIn univ K := (fillIn univ).le_closure K
  have hIntKsubS : interior K ⊆ S := interior_mono hKsubL
  refine isPreconnected_of_forall x0 fun y hyS => ?_
  by_cases hyK : y ∈ K
  · -- `y ∈ K = closure (interior K)`, so `interior K ∪ {y}` is preconnected.
    refine ⟨insert y (interior K), ?_, mem_insert_iff.mpr (Or.inr hx0),
      mem_insert_iff.mpr (Or.inl rfl),
      hK.isPreconnected_interior.subset_closure (subset_insert y (interior K))
        (insert_subset (by rwa [hK.closure_interior_eq]) subset_closure)⟩
    · rintro z (rfl | hz)
      · exact hyS
      · exact hIntKsubS hz
  · -- `y` lies in a complementary component `U` of `K` with compact closure, which attaches to
    -- `K` at a frontier point `a ∈ S`.
    have hyKc : y ∈ Kᶜ := hyK
    set U := connectedComponentIn Kᶜ y
    have hyU : y ∈ U := mem_connectedComponentIn hyKc
    have hcomp : IsCompact (closure U) := by
      have := mem_fillIn_univ_iff.mp (interior_subset hyS)
      simpa [U] using this
    obtain ⟨a, ⟨ha_cl, ha_front⟩, haS⟩ :=
      attachment_mem_interior_fillIn_univ hK hKne hyKc hcomp
    have haK : a ∈ K := hK.isClosed.frontier_subset ha_front
    have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
    have hyF : y ∈ fillIn univ K := interior_subset hyS
    rw [mem_fillIn_univ_iff] at hyF
    have hUsubS : U ⊆ S := by
      refine interior_maximal ?_ hK.isClosed.isOpen_compl.connectedComponentIn
      intro z hz
      rw [mem_fillIn_univ_iff]
      rwa [← connectedComponentIn_eq hz]
    have hA : IsPreconnected (insert a (interior K)) :=
      hK.isPreconnected_interior.subset_closure (subset_insert a (interior K))
        (insert_subset (by rwa [hK.closure_interior_eq]) subset_closure)
    have hpre : IsPreconnected (insert a (interior K) ∪ U) :=
      hA.union_of_mem_of_mem_closure hUpre (mem_insert_iff.mpr (Or.inl rfl))
        (by simpa [U] using ha_cl)
    refine ⟨insert a (interior K) ∪ U, ?_, ?_, ?_, hpre⟩
    · rintro z (hz | hz)
      · rcases mem_insert_iff.mp hz with hza | hz
        · rw [hza]
          exact haS
        · exact hIntKsubS hz
      · exact hUsubS hz
    · exact Or.inl (mem_insert_iff.mpr (Or.inr hx0))
    · exact Or.inr hyU

/-- **Preconnectedness of the interior of a filled hull.** Let `X` be a preconnected, locally
connected space and let `K ⊆ X` satisfy the explicit `IsRegularForFillIn` interface. Then the
interior of the filled hull `fillIn univ K` is preconnected. -/
theorem isPreconnected_interior_fillIn_univ
    {K : Set X} (hK : IsRegularForFillIn K) :
    IsPreconnected (interior (fillIn univ K)) := by
  by_cases hKne : K.Nonempty
  · exact isPreconnected_interior_fillIn_univ_of_nonempty hK hKne
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst K
    rcases fillIn_univ_empty_eq_empty_or_univ (X := X) with hS | hS
    · rw [hS]
      simpa using isPreconnected_empty
    · rw [hS]
      simpa using isPreconnected_univ

end TauCeti
