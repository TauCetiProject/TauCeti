/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
    (hs : IsPreconnected s) (hx : x ∈ closure s) : IsPreconnected (insert x s) := by
  intro u v hu hv hsuv hsu hsv
  have hssub : s ⊆ u ∪ v := (subset_insert x s).trans hsuv
  obtain ⟨z, hz, hzu⟩ := hsu
  obtain ⟨w, hw, hwv⟩ := hsv
  have hxins : x ∈ insert x s := mem_insert_iff.mpr (Or.inl rfl)
  rcases mem_insert_iff.mp hz with hzx | hzs
  · -- `z = x`, so `x ∈ u`.
    have hxu : x ∈ u := hzx ▸ hzu
    rcases mem_insert_iff.mp hw with hwx | hws
    · exact ⟨x, hxins, hxu, hwx ▸ hwv⟩
    · obtain ⟨a, hau, has⟩ := mem_closure_iff.mp hx u hu hxu
      obtain ⟨b, hb, hbu, hbv⟩ :=
        hs u v hu hv hssub ⟨a, has, hau⟩ ⟨w, hws, hwv⟩
      exact ⟨b, (subset_insert x s) hb, hbu, hbv⟩
  · -- `z ∈ s`, so `z ∈ u`.
    rcases mem_insert_iff.mp hw with hwx | hws
    · -- `w = x`, so `x ∈ v`.
      obtain ⟨a, hav, has⟩ := mem_closure_iff.mp hx v hv (hwx ▸ hwv)
      obtain ⟨b, hb, hbu, hbv⟩ :=
        hs u v hu hv hssub ⟨z, hzs, hzu⟩ ⟨a, has, hav⟩
      exact ⟨b, (subset_insert x s) hb, hbu, hbv⟩
    · obtain ⟨b, hb, hbu, hbv⟩ :=
        hs u v hu hv hssub ⟨z, hzs, hzu⟩ ⟨w, hws, hwv⟩
      exact ⟨b, (subset_insert x s) hb, hbu, hbv⟩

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
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x))
    {K : Set X} (hK : FilledHullRegularity K) {y : X} (hy : y ∈ Kᶜ)
    (hcomp : IsCompact (closure (connectedComponentIn Kᶜ y))) :
    ∃ a : X, a ∈ closure (connectedComponentIn Kᶜ y) ∩ frontier K ∧
      a ∈ interior (relCompactFilledHull X K) := by
  set U := connectedComponentIn Kᶜ y
  have hKclosed : IsClosed K := by
    rw [← hK.closure_interior_eq]
    exact isClosed_closure
  have hUopen : IsOpen U := hKclosed.isOpen_compl.connectedComponentIn
  have hUL : U ⊆ relCompactFilledHull X K := by
    intro z hzU
    rw [mem_relCompactFilledHull_iff]
    have hzeq : connectedComponentIn Kᶜ z = U := by
      simpa [U] using (connectedComponentIn_eq hzU).symm
    rw [hzeq]
    exact hcomp
  -- The closure of a compact complementary component meets `K`.
  have hmeet : (closure U ∩ K).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hclKc : closure U ⊆ Kᶜ := by
      intro z hz
      by_contra hzKc
      have hzK : z ∈ K := by simpa using hzKc
      have hmem : z ∈ closure U ∩ K := ⟨hz, hzK⟩
      rw [hne] at hmem
      exact hmem
    have hUclosed : IsClosed U := by
      rw [← closure_subset_iff_isClosed]
      intro z hzcl
      have hzKc : z ∈ Kᶜ := hclKc hzcl
      by_contra hzU
      have hVopen : IsOpen (connectedComponentIn Kᶜ z) :=
        hKclosed.isOpen_compl.connectedComponentIn
      have hzV : z ∈ connectedComponentIn Kᶜ z := mem_connectedComponentIn hzKc
      obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hzcl _ hVopen hzV
      have hVeqU : connectedComponentIn Kᶜ z = U :=
        (connectedComponentIn_eq hwV).trans (connectedComponentIn_eq hwU).symm
      exact hzU (hVeqU ▸ hzV)
    have hUuniv : U = univ := by
      have hleft :=
        (isPreconnected_univ : IsPreconnected (univ : Set X)).subset_left_of_subset_union
          hUopen
        hUclosed.isOpen_compl (by simp [Set.disjoint_left]) (by simp)
        ⟨y, mem_univ y, mem_connectedComponentIn hy⟩
      exact Set.eq_univ_of_univ_subset hleft
    have hcompX : IsCompact (connectedComponent y) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ y, ← hUuniv]
      simpa [U] using hcomp
    exact hX y hcompX
  obtain ⟨a, ha_clU, haK⟩ := hmeet
  -- `a` is not in the interior of `K`, since `U` is disjoint from it and `a ∈ closure U`.
  have ha_not_int : a ∉ interior K := by
    intro ha_int
    have hUdisj : U ⊆ (interior K)ᶜ := fun z hzU hzint =>
      connectedComponentIn_subset Kᶜ y hzU (interior_subset hzint)
    have hclsub : closure U ⊆ closure (interior K)ᶜ := closure_mono hUdisj
    rw [isOpen_interior.isClosed_compl.closure_eq] at hclsub
    exact hclsub ha_clU ha_int
  have ha_front : a ∈ frontier K := by
    rw [hKclosed.frontier_eq]
    exact ⟨haK, ha_not_int⟩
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
connected, noncompact Hausdorff space without compact connected components, and let `K ⊆ X`
satisfy the explicit `FilledHullRegularity` interface. Then the interior of the relatively compact
filled hull `relCompactFilledHull X K` is preconnected. -/
theorem isPreconnected_interior_relCompactFilledHull
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x))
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
      isPreconnected_insert_of_mem_closure hK.interior_preconnected ?_⟩
    · rintro z (rfl | hz)
      · exact hyS
      · exact hIntKsubS hz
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
      rw [mem_relCompactFilledHull_iff]
      have hzeq : connectedComponentIn Kᶜ z = U := by
        simpa [U] using (connectedComponentIn_eq hzU).symm
      rw [hzeq]
      exact hcomp
    have h1 : IsPreconnected (insert a (interior K)) :=
      isPreconnected_insert_of_mem_closure hK.interior_preconnected
        (by rwa [hK.closure_interior_eq])
    have h2 : IsPreconnected (insert a U) :=
      isPreconnected_insert_of_mem_closure hUpre ha_cl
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
