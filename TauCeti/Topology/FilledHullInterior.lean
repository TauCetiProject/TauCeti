/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledHullExhaustion
import TauCeti.Topology.ConnectedComponents

/-!
# Preconnectedness of the interior of a filled hull (L4)

Let `K ⊆ X` be a set in a preconnected, locally connected Hausdorff space, and let
`L = relCompactFilledHull X K` be its filled hull. The open stage of the A3 exhaustion is
`interior L`. This file proves that `interior L` is preconnected under an explicit local
regular-domain interface on `K`:

* `IsPreconnected (interior K)` and `(interior K).Nonempty`;
* `closure (interior K) = K` (K is regular closed);
* every frontier point of `K` has an open neighbourhood `U` on which the complement `U ∩ Kᶜ` is
  preconnected (the local half-space property: no other complementary component accumulates at
  the frontier point).

Under these hypotheses, every compact complementary component `C` of `K` attaches to `K` along
frontier points `a ∈ closure C ∩ frontier K`, which become interior points of `L`; the union
`interior K ∪ (frontier K ∩ interior L) ∪ ⋃ C` is then preconnected.

The regularity interface `FilledHullRegularity` is only packaged here: no declaration in this file
or elsewhere in the library currently produces an instance or witness of it, so it is an unsupplied
interface which is consumed only by `isPreconnected_interior_relCompactFilledHull`. Constructing a
witness for smooth regular sublevels is left for later work.

## Main results

* `TauCeti.FilledHullRegularity`: the explicit local regular-domain interface on `K`.
* `TauCeti.isPreconnected_interior_relCompactFilledHull`: the interior of the filled hull is
  preconnected under `FilledHullRegularity K` (the interface is currently unsupplied).
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

variable [T2Space X] [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- Explicit local regular-domain interface for a set `K` whose filled hull is used as an A3
stage. It says that `K` has nonempty preconnected interior, is regular closed, and is locally a
half-space at every frontier point: near a frontier point, the complement of `K` is preconnected,
so only one complementary component of `K` can accumulate there. -/
structure FilledHullRegularity (K : Set X) : Prop where
  /-- The interior of `K` is preconnected. -/
  interior_preconnected : IsPreconnected (interior K)
  /-- The interior of `K` is nonempty. -/
  interior_nonempty : (interior K).Nonempty
  /-- `K` is regular closed: `K = closure (interior K)`. -/
  closure_interior_eq : closure (interior K) = K
  /-- Local half-space property at frontier points: a frontier point has an open neighbourhood
  whose intersection with the complement of `K` is preconnected. -/
  local_halfspace : ∀ x ∈ frontier K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ Kᶜ)

/-- A closed set satisfying `FilledHullRegularity` has the local attachment property: every
compact complementary component touching `K` does so at a frontier point which is an interior
point of the filled hull. This is the key geometric step of L4. -/
private theorem attachment_mem_interior_relCompactFilledHull
    {K : Set X} (hK : FilledHullRegularity K) {y : X} (hy : y ∈ Kᶜ)
    (hcomp : IsCompact (closure (connectedComponentIn Kᶜ y))) :
    ∃ a : X, a ∈ closure (connectedComponentIn Kᶜ y) ∩ frontier K ∧
      a ∈ interior (relCompactFilledHull X K) := by
  set U := connectedComponentIn Kᶜ y
  have hUL : U ⊆ relCompactFilledHull X K := by
    intro z hzU
    rw [mem_relCompactFilledHull_iff]
    have hzeq : connectedComponentIn Kᶜ z = U := by
      simpa [U] using (connectedComponentIn_eq hzU).symm
    rw [hzeq]
    exact hcomp
  -- The component's closure meets `K` at a frontier point of `K`, because `K` is nonempty and `X`
  -- is preconnected.
  have hKne : K.Nonempty := hK.interior_nonempty.mono interior_subset
  obtain ⟨a, ha⟩ := nonempty_frontier_connectedComponentIn_compl hKne hy
  have ha_clU : a ∈ closure U := by
    simpa [U] using frontier_subset_closure ha
  have ha_front : a ∈ frontier K :=
    (frontier_connectedComponentIn_compl_subset_frontier (A := K) y) ha
  -- Local half-space property: a neighbourhood of `a` is contained in `K ∪ U`.
  obtain ⟨V, hVopen, haV, hVpre⟩ := hK.local_halfspace a ha_front
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp ha_clU V hVopen haV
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
  have hVsubS : V ⊆ interior (relCompactFilledHull X K) := by
    refine interior_maximal ?_ hVopen
    intro w hwV
    rcases hVsubKL hwV with hwK | hwU
    · exact subset_relCompactFilledHull K hwK
    · exact hUL hwU
  exact ⟨a, ⟨ha_clU, ha_front⟩, hVsubS haV⟩

/-- **L4: preconnectedness of the interior of a filled hull.** Let `X` be a preconnected, locally
connected Hausdorff space and let `K ⊆ X` satisfy the explicit `FilledHullRegularity` interface.
Then the interior of the relatively compact filled hull `relCompactFilledHull X K` is
preconnected. -/
theorem isPreconnected_interior_relCompactFilledHull
    {K : Set X} (hK : FilledHullRegularity K) :
    IsPreconnected (interior (relCompactFilledHull X K)) := by
  set S := interior (relCompactFilledHull X K)
  obtain ⟨x0, hx0⟩ := hK.interior_nonempty
  have hKclosed : IsClosed K := by
    rw [← hK.closure_interior_eq]
    exact isClosed_closure
  have hKsubL : K ⊆ relCompactFilledHull X K := subset_relCompactFilledHull K
  have hIntKsubS : interior K ⊆ S := interior_mono hKsubL
  refine isPreconnected_of_forall x0 fun y hyS => ?_
  by_cases hyK : y ∈ K
  · -- `y ∈ K = closure (interior K)`, so `interior K ∪ {y}` is preconnected.
    refine ⟨insert y (interior K), ?_, mem_insert_iff.mpr (Or.inr hx0),
      mem_insert_iff.mpr (Or.inl rfl),
      hK.interior_preconnected.subset_closure (subset_insert y (interior K))
        (insert_subset (by rwa [hK.closure_interior_eq]) subset_closure)⟩
    · rintro z (rfl | hz)
      · exact hyS
      · exact hIntKsubS hz
  · -- `y` lies in a compact complementary component `U` of `K`, which attaches to `K` at a
    -- frontier point `a ∈ S`.
    have hyKc : y ∈ Kᶜ := hyK
    set U := connectedComponentIn Kᶜ y
    have hyU : y ∈ U := mem_connectedComponentIn hyKc
    have hcomp : IsCompact (closure U) := by
      have := mem_relCompactFilledHull_iff.mp (interior_subset hyS)
      simpa [U] using this
    obtain ⟨a, ⟨ha_cl, ha_front⟩, haS⟩ :=
      attachment_mem_interior_relCompactFilledHull hK hyKc hcomp
    have haK : a ∈ K := by
      rw [← hKclosed.closure_eq]
      exact frontier_subset_closure ha_front
    have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
    have hUsubS : U ⊆ S := by
      refine interior_maximal ?_ hKclosed.isOpen_compl.connectedComponentIn
      intro z hzU
      rw [mem_relCompactFilledHull_iff]
      have hzeq : connectedComponentIn Kᶜ z = U := by
        simpa [U] using (connectedComponentIn_eq hzU).symm
      rw [hzeq]
      exact hcomp
    have h1 : IsPreconnected (insert a (interior K)) :=
      hK.interior_preconnected.subset_closure (subset_insert a (interior K))
        (insert_subset (by rwa [hK.closure_interior_eq]) subset_closure)
    have h2 : IsPreconnected (insert a U) :=
      hUpre.subset_closure (subset_insert a U) (insert_subset ha_cl subset_closure)
    have hpre : IsPreconnected (insert a (interior K) ∪ insert a U) :=
      h1.union' ⟨a, mem_insert_iff.mpr (Or.inl rfl), mem_insert_iff.mpr (Or.inl rfl)⟩ h2
    refine ⟨insert a (interior K) ∪ insert a U, ?_, ?_, ?_, hpre⟩
    · rintro z (hz | hz)
      · rcases mem_insert_iff.mp hz with hza | hz
        · rw [hza]
          exact haS
        · exact hIntKsubS hz
      · rcases mem_insert_iff.mp hz with hza | hz
        · rw [hza]
          exact haS
        · exact hUsubS hz
    · exact Or.inl (mem_insert_iff.mpr (Or.inr hx0))
    · exact Or.inr (mem_insert_iff.mpr (Or.inr hyU))

end TauCeti
