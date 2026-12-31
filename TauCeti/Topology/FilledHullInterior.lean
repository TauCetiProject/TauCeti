/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactness.Compact
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.FilledHullExhaustion

/-!
# Preconnectedness of the interior of a filled hull (L4)

Let `K ⊆ X` be a compact closed set in a preconnected, locally connected, noncompact Hausdorff
space without compact connected components, and let `L = relCompactFilledHull X K` be its filled
hull. The open stage of the A3 exhaustion is `interior L`. This file proves that `interior L` is
preconnected under an explicit local regular-domain interface on `K`:

* `IsPreconnected (interior K)` and `(interior K).Nonempty`;
* `closure (interior K) = K` (K is regular closed);
* every frontier point of `K` has an open neighbourhood `U` on which the complement `U ∩ Kᶜ` is
  preconnected (the local half-space property: no other complementary component accumulates at
  the frontier point).

Under these hypotheses, every compact complementary component `C` of `K` attaches to `K` along
frontier points `a ∈ closure C ∩ frontier K`, which become interior points of `L`; the union
`interior K ∪ (frontier K ∩ interior L) ∪ ⋃ C` is then preconnected. The regularity interface is
discharged for smooth regular sublevels in
`TauCeti/Geometry/Manifold/RegularValue/Scalar/Sublevel/FilledHullInterior.lean`.

## Main results

* `TauCeti.isPreconnected_insert_of_mem_closure`: inserting a point of the closure of a
  preconnected set preserves preconnectedness.
* `TauCeti.FilledHullRegularity`: the explicit local regular-domain interface on `K`.
* `TauCeti.isPreconnected_interior_relCompactFilledHull`: the interior of the filled hull is
  preconnected under `FilledHullRegularity K`.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Inserting a point of the closure of a preconnected set preserves preconnectedness. -/
theorem isPreconnected_insert_of_mem_closure {s : Set X} {x : X}
    (hs : IsPreconnected s) (hx : x ∈ closure s) : IsPreconnected (insert x s) :=
  hs.subset_closure (subset_insert x s) (insert_subset hx subset_closure)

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
    (_hX : ∀ x : X, ¬IsCompact (connectedComponent x))
    {K : Set X} (hK : FilledHullRegularity K) {y : X} (hy : y ∈ Kᶜ)
    (hcomp : IsCompact (closure (connectedComponentIn Kᶜ y))) :
    ∃ a : X, a ∈ closure (connectedComponentIn Kᶜ y) ∩ frontier K ∧
      a ∈ interior (relCompactFilledHull X K) := by
  set U := connectedComponentIn Kᶜ y
  have hKclosed : IsClosed K := by
    rw [← hK.closure_interior_eq]
    exact isClosed_closure
  have _hUopen : IsOpen U := hKclosed.isOpen_compl.connectedComponentIn
  have hUL : U ⊆ relCompactFilledHull X K := by
    let : Bornology X := Bornology.relativelyCompact X
    have hyH : y ∈ relCompactFilledHull X K := mem_relCompactFilledHull_iff.mpr hcomp
    intro z hzU
    exact (mem_filledHull_iff_of_mem_connectedComponentIn hzU).mpr hyH
  -- A frontier point of the compact complementary component meets `K` in the frontier.
  have hKne : K.Nonempty := hK.interior_nonempty.mono interior_subset
  obtain ⟨a, ha_frontU⟩ := nonempty_frontier_connectedComponentIn_compl (A := K) hKne hy
  have ha_clU : a ∈ closure U := frontier_subset_closure ha_frontU
  have ha_front : a ∈ frontier K := frontier_connectedComponentIn_compl_subset_frontier y ha_frontU
  -- Local half-space property: a neighbourhood of `a` is contained in `K ∪ U`.
  obtain ⟨V, hVopen, haV, hVpre⟩ := hK.local_halfspace a ha_front
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp ha_clU V hVopen haV
  have hzKc : z ∈ Kᶜ := connectedComponentIn_subset Kᶜ y hzU
  have hzVKc : z ∈ V ∩ Kᶜ := ⟨hzV, hzKc⟩
  have hVsubS : V ⊆ interior (relCompactFilledHull X K) := by
    let : Bornology X := Bornology.relativelyCompact X
    -- `V ∩ Kᶜ` is preconnected, disjoint from `K`, and meets the filled hull at `z`; hence it
    -- lies in the filled hull, and together with `K ⊆ filledHull K` this puts `V` in its interior.
    have hVKc : V ∩ Kᶜ ⊆ relCompactFilledHull X K :=
      hVpre.subset_filledHull (Set.disjoint_left.mpr fun w hw hwK => hw.2 hwK)
        ⟨z, hzVKc, hUL hzU⟩
    refine interior_maximal ?_ hVopen
    intro w hwV
    by_cases hwK : w ∈ K
    · exact subset_relCompactFilledHull K hwK
    · exact hVKc ⟨hwV, hwK⟩
  exact ⟨a, ⟨ha_clU, ha_front⟩, hVsubS haV⟩

/-- **L4: preconnectedness of the interior of a filled hull.** Let `X` be a preconnected, locally
connected, noncompact Hausdorff space without compact connected components, and let `K ⊆ X`
satisfy the explicit `FilledHullRegularity` interface. Then the interior of the relatively compact
filled hull `relCompactFilledHull X K` is preconnected. -/
theorem isPreconnected_interior_relCompactFilledHull
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x))
    {K : Set X} (hK : FilledHullRegularity K) :
    IsPreconnected (interior (relCompactFilledHull X K)) := by
  set S := interior (relCompactFilledHull X K)
  let : Bornology X := Bornology.relativelyCompact X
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
      isPreconnected_insert_of_mem_closure hK.interior_preconnected ?_⟩
    · exact insert_subset hyS hIntKsubS
    · rwa [hK.closure_interior_eq]
  · -- `y` lies in a compact complementary component `U` of `K`, which attaches to `K` at a
    -- frontier point `a ∈ S`.
    have hyKc : y ∈ Kᶜ := hyK
    set U := connectedComponentIn Kᶜ y
    have hyU : y ∈ U := mem_connectedComponentIn hyKc
    have hcomp : IsCompact (closure U) := by
      have := mem_relCompactFilledHull_iff.mp (interior_subset hyS)
      simpa [U] using this
    obtain ⟨a, ⟨ha_cl, ha_front⟩, haS⟩ :=
      attachment_mem_interior_relCompactFilledHull hX hK hyKc hcomp
    have haK : a ∈ K := by
      rw [← hKclosed.closure_eq]
      exact frontier_subset_closure ha_front
    have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
    have hUsubS : U ⊆ S := by
      refine interior_maximal ?_ hKclosed.isOpen_compl.connectedComponentIn
      intro z hzU
      exact (mem_filledHull_iff_of_mem_connectedComponentIn hzU).mpr (interior_subset hyS)
    have h1 : IsPreconnected (insert a (interior K)) :=
      isPreconnected_insert_of_mem_closure hK.interior_preconnected
        (by rwa [hK.closure_interior_eq])
    have h2 : IsPreconnected (insert a U) :=
      isPreconnected_insert_of_mem_closure hUpre ha_cl
    have hpre : IsPreconnected (insert a (interior K) ∪ insert a U) :=
      h1.union' ⟨a, mem_insert_iff.mpr (Or.inl rfl), mem_insert_iff.mpr (Or.inl rfl)⟩ h2
    refine ⟨insert a (interior K) ∪ insert a U, ?_, ?_, ?_, hpre⟩
    · exact union_subset (insert_subset haS hIntKsubS) (insert_subset haS hUsubS)
    · exact Or.inl (mem_insert_iff.mpr (Or.inr hx0))
    · exact Or.inr (mem_insert_iff.mpr (Or.inr hyU))

end TauCeti
