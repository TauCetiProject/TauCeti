/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.FilledIn
public import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ConnectedComponents

/-!
# Filled hulls in the bornology of relatively compact sets

This file studies `TauCeti.fillIn univ K` in a Hausdorff space: filling `K` in the whole space adds
the connected components of `Kᶜ` whose closure is compact. The bridge
`TauCeti.fillIn_univ_eq_filledHull_relativelyCompact` identifies this set with `TauCeti.filledHull`
for the bornology of relatively compact sets, so that closedness and frontier facts come from
`IsClosed.isClosed_filledHull` and `IsClosed.frontier_filledHull_subset`. The file records the
structural facts used in the A3 hole-filling step (L4):

* a set lies in its filled hull and filling is monotone (`ClosureOperator.le_closure`,
  `ClosureOperator.monotone`), and the filled hull of a closed set is closed;
* the frontier of the filled hull lies in the original set;
* if `K` is closed and `K ⊆ interior K'`, then `fillIn univ K ⊆ interior (fillIn univ K')`
  (strict nesting of filled hulls);
* every connected component of the complement of a filled hull has noncompact closure
  (the hole-filling property).

## Main results

* `TauCeti.fillIn_univ_eq_filledHull_relativelyCompact`: the bridge from `fillIn univ` to
  `filledHull` for the bornology of relatively compact sets.
* `TauCeti.connectedComponentIn_compl_subset_fillIn_univ`: a complementary component containing a
  point of the filled hull lies in the filled hull.
* `TauCeti.fillIn_univ_subset_interior`: strict nesting under `K ⊆ interior K'`.
* `TauCeti.isPreconnected_fillIn_univ`, `TauCeti.isConnected_fillIn_univ` and
  `TauCeti.isCompact_fillIn_univ`: connectedness and compactness of filled hulls.
* `TauCeti.not_isCompact_closure_connectedComponentIn_compl_fillIn_univ`: every complementary
  component of a filled hull has noncompact closure.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a Hausdorff space, filling `K` in the whole space is the filled hull for the bornology of
relatively compact sets. This bridges `TauCeti.fillIn` with the `TauCeti.filledHull` API, from
which closedness and frontier facts are taken. -/
theorem fillIn_univ_eq_filledHull_relativelyCompact (K : Set X) :
    fillIn univ K = @filledHull X _ (.relativelyCompact X) K := by
  let : Bornology X := .relativelyCompact X
  ext z
  by_cases hzK : z ∈ K
  · exact ⟨fun _ => subset_filledHull hzK, fun _ => (fillIn univ).le_closure K hzK⟩
  · rw [mem_fillIn_iff, mem_filledHull_iff, Bornology.relativelyCompact.isBounded_iff]
    simp [hzK, ← compl_eq_univ_sdiff]

/-- Membership in the filled hull of `K` in the whole space: `x` lies in the filled hull exactly
when the closure of its component in `Kᶜ` is compact. -/
theorem mem_fillIn_univ_iff {K : Set X} {x : X} :
    x ∈ fillIn univ K ↔ IsCompact (closure (connectedComponentIn Kᶜ x)) := by
  let : Bornology X := .relativelyCompact X
  rw [fillIn_univ_eq_filledHull_relativelyCompact]
  exact mem_filledHull_iff.trans Bornology.relativelyCompact.isBounded_iff

/-- A component of `Kᶜ` containing a point of `fillIn univ K` lies in `fillIn univ K`. -/
theorem connectedComponentIn_compl_subset_fillIn_univ {K : Set X} {x : X}
    (hx : x ∈ fillIn univ K) : connectedComponentIn Kᶜ x ⊆ fillIn univ K := by
  let : Bornology X := .relativelyCompact X
  intro y hy
  rw [fillIn_univ_eq_filledHull_relativelyCompact] at hx ⊢
  exact (mem_filledHull_iff_of_mem_connectedComponentIn hy).mpr hx

/-- **Strict nesting of filled hulls.** If `K` and `K'` are closed and `K` lies in the interior of
`K'`, then the filled hull of `K` lies in the interior of the filled hull of `K'`. This is the
nesting `fillIn univ (K n) ⊆ interior (fillIn univ (K (n + 1)))` of the A3 construction. -/
theorem fillIn_univ_subset_interior [LocallyConnectedSpace X] {K K' : Set X}
    (hK : IsClosed K) (hsub : K ⊆ interior K') :
    fillIn univ K ⊆ interior (fillIn univ K') := by
  let : Bornology X := .relativelyCompact X
  intro x hx
  have hKcl : IsClosed (fillIn univ K) := by
    rw [fillIn_univ_eq_filledHull_relativelyCompact]
    exact hK.isClosed_filledHull
  have hmono : fillIn univ K ⊆ fillIn univ K' :=
    (fillIn univ).monotone (hsub.trans interior_subset)
  by_contra hxint
  have hnotint : x ∉ interior (fillIn univ K) := fun h => hxint (interior_mono hmono h)
  have hxfr : x ∈ frontier (fillIn univ K) := by
    rw [hKcl.frontier_eq]
    exact ⟨hx, hnotint⟩
  have hxK : x ∈ K := by
    rw [fillIn_univ_eq_filledHull_relativelyCompact] at hxfr
    exact hK.frontier_filledHull_subset hxfr
  have hxint' : x ∈ interior (fillIn univ K') :=
    interior_mono ((fillIn univ).le_closure K') (hsub hxK)
  exact hxint hxint'

omit [T2Space X] in
/-- **Complementary components of a filled hull are noncompact.** If `x` lies outside the filled
hull of `K`, the closure of its component in the complement of the filled hull is not compact. -/
theorem not_isCompact_closure_connectedComponentIn_compl_fillIn_univ {K : Set X} {x : X}
    (hx : x ∉ fillIn univ K) :
    ¬IsCompact (closure (connectedComponentIn (fillIn univ K)ᶜ x)) := by
  have h := (isFilledIn_iff.mp (isFilledIn_fillIn univ K)) x ⟨mem_univ x, hx⟩
  rw [← compl_eq_univ_sdiff] at h
  exact fun hcpt => h ⟨hcpt, subset_univ _⟩

/-- **The filled hull of a connected set is connected.** In a preconnected, locally connected
Hausdorff space without compact connected components, filling in the relatively compact
complementary components of a connected closed set `K` produces a preconnected set. Every compact
complementary component of `K` has closure meeting `K`, so the filled hull is a union of connected
sets all meeting the connected set `K`. -/
theorem isPreconnected_fillIn_univ [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsClosed K)
    (hKpre : IsPreconnected K) :
    IsPreconnected (fillIn univ K) := by
  set S := fillIn univ K
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    have hKne : K.Nonempty := by
      by_contra hKne
      have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      have hcomp := mem_fillIn_univ_iff.mp hx₀
      have hcomp' : IsCompact (closure (connectedComponent x₀)) := by
        simpa [hKempty, connectedComponentIn_univ] using hcomp
      have hcomp'' : IsCompact (connectedComponent x₀) := by
        rwa [isClosed_connectedComponent.closure_eq] at hcomp'
      exact hX x₀ hcomp''
    -- Every point of `S` sees the whole of `K` in its component of `S`.
    have hKsub : ∀ x ∈ S, K ⊆ connectedComponentIn S x := by
      intro x hxS
      by_cases hxK : x ∈ K
      · exact hKpre.subset_connectedComponentIn hxK ((fillIn univ).le_closure K)
      · have hxKc : x ∈ Kᶜ := fun h => hxK h
        set U := connectedComponentIn Kᶜ x
        have hxU : x ∈ U := mem_connectedComponentIn hxKc
        have hUsubS : U ⊆ S := by
          simpa [U, S] using connectedComponentIn_compl_subset_fillIn_univ (K := K) hxS
        have hmeet : (closure U ∩ K).Nonempty := by
          obtain ⟨y, hyfr⟩ := nonempty_frontier_connectedComponentIn_compl hKne hxKc
          have hycl : y ∈ closure U := by
            simpa [U] using frontier_subset_closure hyfr
          have hyK : y ∈ K := by
            have hyfront : y ∈ frontier K :=
              (frontier_connectedComponentIn_compl_subset_frontier (A := K) x) hyfr
            exact hK.frontier_subset hyfront
          exact ⟨y, hycl, hyK⟩
        have hclsubS : closure U ⊆ S := by
          intro y hycl
          by_cases hyK : y ∈ K
          · exact (fillIn univ).le_closure K hyK
          · have hyU : y ∈ U := by
              simpa [U] using
                (Set.closure_connectedComponentIn_inter_self Kᶜ x).subset ⟨hycl, hyK⟩
            exact hUsubS hyU
        obtain ⟨y, hycl, hyK⟩ := hmeet
        have hclpre : IsPreconnected (closure U) :=
          (isPreconnected_connectedComponentIn (F := Kᶜ) (x := x)).closure
        have hpre : IsPreconnected (K ∪ closure U) :=
          hKpre.union' ⟨y, hyK, hycl⟩ hclpre
        have hsub : K ∪ closure U ⊆ connectedComponentIn S x :=
          hpre.subset_connectedComponentIn (x := x) (Or.inr (subset_closure hxU))
            (union_subset ((fillIn univ).le_closure K) hclsubS)
        exact fun k hk => hsub (Or.inl hk)
    have hSsub : S ⊆ connectedComponentIn S x₀ := by
      intro x hxS
      by_cases hxK : x ∈ K
      · exact hKsub x₀ hx₀ hxK
      · obtain ⟨k, hkK⟩ := hKne
        have hk_x : k ∈ connectedComponentIn S x := hKsub x hxS hkK
        have hk_0 : k ∈ connectedComponentIn S x₀ := hKsub x₀ hx₀ hkK
        have heq : connectedComponentIn S x = connectedComponentIn S x₀ :=
          (connectedComponentIn_eq hk_x).trans (connectedComponentIn_eq hk_0).symm
        rw [← heq]
        exact mem_connectedComponentIn hxS
    have hSeq : S = connectedComponentIn S x₀ :=
      subset_antisymm hSsub (connectedComponentIn_subset S x₀)
    rw [hSeq]
    exact isPreconnected_connectedComponentIn
  · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    rw [hSempty]
    exact isPreconnected_empty

/-- The filled hull of a compact set is compact, in a locally compact locally connected Hausdorff
space without compact connected components. -/
theorem isCompact_fillIn_univ [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsCompact K) :
    IsCompact (fillIn univ K) := by
  have hcompact := hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hX
  have hset : {x | IsCompact (closure (connectedComponentIn Kᶜ x))} = fillIn univ K := by
    ext x
    simp [mem_fillIn_univ_iff]
  rwa [hset] at hcompact

/-- The filled hull of a nonempty preconnected closed set is connected. -/
theorem isConnected_fillIn_univ [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsClosed K)
    (hKpre : IsPreconnected K) (hKne : K.Nonempty) :
    IsConnected (fillIn univ K) :=
  ⟨hKne.mono ((fillIn univ).le_closure K), isPreconnected_fillIn_univ hX hK hKpre⟩

end TauCeti
