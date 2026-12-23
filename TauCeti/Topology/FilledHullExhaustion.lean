/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledHull
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Filled hulls in the bornology of relatively compact sets

This file specializes `TauCeti.filledHull` to the bornology of relatively compact sets in a
Hausdorff space (`TauCeti.relCompactFilledHull`). It records the structural facts used in the A3
hole-filling step (L4):

* a set lies in its filled hull, filling is monotone, and the filled hull of a closed set is closed;
* the frontier of the filled hull lies in the original set;
* if `K` is closed and `K ⊆ interior K'`, then `filledHull K ⊆ interior (filledHull K')`
  (strict nesting of filled hulls);
* every connected component of the complement of a filled hull has noncompact closure
  (the hole-filling property).

## Main results

* `TauCeti.relCompactFilledHull`: the filled hull for the bornology of relatively compact sets.
* `TauCeti.relCompactFilledHull_subset_interior`: strict nesting under `K ⊆ interior K'`.
* `TauCeti.not_isCompact_closure_connectedComponentIn_compl_relCompactFilledHull`: every
  complementary component of a filled hull has noncompact closure.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The filled hull of `K` for the bornology of relatively compact sets: `K` together with the
connected components of `Kᶜ` whose closure is compact. -/
def relCompactFilledHull (X : Type*) [TopologicalSpace X] [T2Space X] (K : Set X) : Set X :=
  @filledHull X _ (Bornology.relativelyCompact X) K

/-- Membership in the relatively compact filled hull: `x` lies in the filled hull exactly when the
closure of its component in `Kᶜ` is compact. -/
theorem mem_relCompactFilledHull_iff {K : Set X} {x : X} :
    x ∈ relCompactFilledHull X K ↔ IsCompact (closure (connectedComponentIn Kᶜ x)) := by
  let : Bornology X := Bornology.relativelyCompact X
  unfold relCompactFilledHull
  rw [mem_filledHull_iff, Bornology.relativelyCompact.isBounded_iff]

/-- A set lies in its relatively compact filled hull. -/
theorem subset_relCompactFilledHull (K : Set X) : K ⊆ relCompactFilledHull X K := by
  let : Bornology X := Bornology.relativelyCompact X
  change K ⊆ filledHull K
  exact subset_filledHull

/-- Filling in the bornology of relatively compact sets is monotone. -/
theorem relCompactFilledHull_mono {K L : Set X} (h : K ⊆ L) :
    relCompactFilledHull X K ⊆ relCompactFilledHull X L := by
  let : Bornology X := Bornology.relativelyCompact X
  change filledHull K ⊆ filledHull L
  exact filledHull_mono h

/-- In a locally connected space, the relatively compact filled hull of a closed set is closed. -/
theorem isClosed_relCompactFilledHull [LocallyConnectedSpace X] {K : Set X} (hK : IsClosed K) :
    IsClosed (relCompactFilledHull X K) := by
  let : Bornology X := Bornology.relativelyCompact X
  change IsClosed (filledHull K)
  exact hK.isClosed_filledHull

/-- The frontier of the relatively compact filled hull lies in the filled set itself. -/
theorem frontier_relCompactFilledHull_subset [LocallyConnectedSpace X] {K : Set X}
    (hK : IsClosed K) : frontier (relCompactFilledHull X K) ⊆ K := by
  let : Bornology X := Bornology.relativelyCompact X
  change frontier (filledHull K) ⊆ K
  exact hK.frontier_filledHull_subset

/-- **Strict nesting of filled hulls.** If `K` and `K'` are closed and `K` lies in the interior of
`K'`, then the filled hull of `K` lies in the interior of the filled hull of `K'`. This is the
nesting `filledHull (K n) ⊆ interior (filledHull (K (n + 1)))` of the A3 construction. -/
theorem relCompactFilledHull_subset_interior [LocallyConnectedSpace X] {K K' : Set X}
    (hK : IsClosed K) (hsub : K ⊆ interior K') :
    relCompactFilledHull X K ⊆ interior (relCompactFilledHull X K') := by
  let : Bornology X := Bornology.relativelyCompact X
  change filledHull K ⊆ interior (filledHull K')
  intro x hx
  have hKcl : IsClosed (filledHull K) := hK.isClosed_filledHull
  have hmono : filledHull K ⊆ filledHull K' := filledHull_mono (hsub.trans interior_subset)
  by_contra hxint
  have hnotint : x ∉ interior (filledHull K) := fun h => hxint (interior_mono hmono h)
  have hxfr : x ∈ frontier (filledHull K) := by
    rw [hKcl.frontier_eq]
    exact ⟨hx, hnotint⟩
  have hxK : x ∈ K := hK.frontier_filledHull_subset hxfr
  have hxint' : x ∈ interior (filledHull K') := by
    have hxK' : x ∈ interior K' := hsub hxK
    exact interior_mono subset_filledHull hxK'
  exact hxint hxint'

/-- **Complementary components of a filled hull are noncompact.** If `x` lies outside the
relatively compact filled hull of `K`, the closure of its component in the complement of the
filled hull is not compact. -/
theorem not_isCompact_closure_connectedComponentIn_compl_relCompactFilledHull {K : Set X} {x : X}
    (hx : x ∉ relCompactFilledHull X K) :
    ¬IsCompact (closure (connectedComponentIn (relCompactFilledHull X K)ᶜ x)) := by
  let : Bornology X := Bornology.relativelyCompact X
  have hxK : x ∈ Kᶜ := fun hk => hx (subset_relCompactFilledHull K hk)
  have hxU : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  have hnotK : ¬IsCompact (closure (connectedComponentIn Kᶜ x)) := by
    intro hcomp
    exact hx (mem_relCompactFilledHull_iff.mpr hcomp)
  have hsub : (relCompactFilledHull X K)ᶜ ⊆ Kᶜ :=
    compl_subset_compl.mpr (subset_relCompactFilledHull K)
  have hEq : connectedComponentIn (relCompactFilledHull X K)ᶜ x =
      connectedComponentIn Kᶜ x := by
    refine subset_antisymm (connectedComponentIn_mono x hsub) ?_
    have hUsub : connectedComponentIn Kᶜ x ⊆ (relCompactFilledHull X K)ᶜ := by
      intro y hyU hyL
      have hcomp : IsCompact (closure (connectedComponentIn Kᶜ y)) := by
        rw [← mem_relCompactFilledHull_iff]
        exact hyL
      rw [← connectedComponentIn_eq hyU] at hcomp
      exact hnotK hcomp
    exact (isPreconnected_connectedComponentIn (F := Kᶜ) (x := x)).subset_connectedComponentIn
      hxU hUsub
  rw [hEq]
  exact hnotK

/-- **The filled hull of a connected set is connected.** In a preconnected, locally connected
Hausdorff space without compact connected components, filling in the relatively compact
complementary components of a connected closed set `K` produces a preconnected set. Every compact
complementary component of `K` has closure meeting `K`, so the filled hull is a union of connected
sets all meeting the connected set `K`. -/
theorem isPreconnected_relCompactFilledHull [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsClosed K)
    (hKpre : IsPreconnected K) :
    IsPreconnected (relCompactFilledHull X K) := by
  let : Bornology X := Bornology.relativelyCompact X
  set S := relCompactFilledHull X K
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    have hKne : K.Nonempty := by
      by_contra hKne
      have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      have hcomp := mem_relCompactFilledHull_iff.mp hx₀
      have hcomp' : IsCompact (closure (connectedComponent x₀)) := by
        simpa [hKempty, connectedComponentIn_univ] using hcomp
      have hcomp'' : IsCompact (connectedComponent x₀) := by
        rwa [isClosed_connectedComponent.closure_eq] at hcomp'
      exact hX x₀ hcomp''
    -- Every point of `S` sees the whole of `K` in its component of `S`.
    have hKsub : ∀ x ∈ S, K ⊆ connectedComponentIn S x := by
      intro x hxS
      by_cases hxK : x ∈ K
      · exact hKpre.subset_connectedComponentIn hxK (subset_relCompactFilledHull K)
      · have hxKc : x ∈ Kᶜ := fun h => hxK h
        set U := connectedComponentIn Kᶜ x
        have hxU : x ∈ U := mem_connectedComponentIn hxKc
        have hUcomp : IsCompact (closure U) := by
          have := mem_relCompactFilledHull_iff.mp hxS
          simpa [U] using this
        have hUopen : IsOpen U := hK.isOpen_compl.connectedComponentIn
        have hUsubS : U ⊆ S := by
          intro z hzU
          rw [mem_relCompactFilledHull_iff]
          have hzeq : connectedComponentIn Kᶜ z = U := by
            simpa [U] using (connectedComponentIn_eq hzU).symm
          rw [hzeq]
          exact hUcomp
        have hmeet : (closure U ∩ K).Nonempty := by
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty] at hne
          have hclKc : closure U ⊆ Kᶜ := by
            intro y hy
            by_contra hyKc
            have hyK : y ∈ K := by simpa using hyKc
            have hmem : y ∈ closure U ∩ K := ⟨hy, hyK⟩
            rw [hne] at hmem
            exact hmem
          have hUclosed : IsClosed U := by
            rw [← closure_subset_iff_isClosed]
            intro y hycl
            have hyKc : y ∈ Kᶜ := hclKc hycl
            by_contra hyU
            have hVopen : IsOpen (connectedComponentIn Kᶜ y) :=
              hK.isOpen_compl.connectedComponentIn
            have hyV : y ∈ connectedComponentIn Kᶜ y := mem_connectedComponentIn hyKc
            obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp hycl _ hVopen hyV
            have hVeqU : connectedComponentIn Kᶜ y = U := by
              exact (connectedComponentIn_eq hzV).trans (connectedComponentIn_eq hzU).symm
            exact hyU (hVeqU ▸ hyV)
          have hUuniv : U = univ := by
            have hleft :=
              (isPreconnected_univ : IsPreconnected (univ : Set X)).subset_left_of_subset_union
                hUopen
              hUclosed.isOpen_compl (by simp [Set.disjoint_left]) (by simp) ⟨x, mem_univ x, hxU⟩
            exact Set.eq_univ_of_univ_subset hleft
          have hcompX : IsCompact (connectedComponent x) := by
            rw [PreconnectedSpace.connectedComponent_eq_univ x, ← hUuniv]
            simpa [U] using hUcomp
          exact hX x hcompX
        have hclsubS : closure U ⊆ S := by
          intro y hycl
          by_cases hyK : y ∈ K
          · exact subset_relCompactFilledHull K hyK
          · have hyKc : y ∈ Kᶜ := fun h => hyK h
            have hyU : y ∈ U := by
              by_contra hyU
              have hVopen : IsOpen (connectedComponentIn Kᶜ y) :=
                hK.isOpen_compl.connectedComponentIn
              have hyV : y ∈ connectedComponentIn Kᶜ y := mem_connectedComponentIn hyKc
              obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp hycl _ hVopen hyV
              have hVeqU : connectedComponentIn Kᶜ y = U := by
                exact (connectedComponentIn_eq hzV).trans (connectedComponentIn_eq hzU).symm
              exact hyU (hVeqU ▸ hyV)
            exact hUsubS hyU
        obtain ⟨y, hycl, hyK⟩ := hmeet
        have hclpre : IsPreconnected (closure U) :=
          (isPreconnected_connectedComponentIn (F := Kᶜ) (x := x)).closure
        have hpre : IsPreconnected (K ∪ closure U) :=
          hKpre.union' ⟨y, hyK, hycl⟩ hclpre
        have hsub : K ∪ closure U ⊆ connectedComponentIn S x :=
          hpre.subset_connectedComponentIn (x := x) (Or.inr (subset_closure hxU))
            (union_subset (subset_relCompactFilledHull K) hclsubS)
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

/-- The relatively compact filled hull of a compact set is compact, in a locally compact locally
connected Hausdorff space without compact connected components. -/
theorem isCompact_relCompactFilledHull [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsCompact K) :
    IsCompact (relCompactFilledHull X K) := by
  have hcompact := hK.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hX
  have hset : {x | IsCompact (closure (connectedComponentIn Kᶜ x))} =
      relCompactFilledHull X K := by
    ext x
    change IsCompact (closure (connectedComponentIn Kᶜ x)) ↔ x ∈ relCompactFilledHull X K
    rw [mem_relCompactFilledHull_iff]
  rwa [hset] at hcompact

/-- The relatively compact filled hull of a nonempty preconnected closed set is connected. -/
theorem isConnected_relCompactFilledHull [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hX : ∀ x : X, ¬IsCompact (connectedComponent x)) {K : Set X} (hK : IsClosed K)
    (hKpre : IsPreconnected K) (hKne : K.Nonempty) :
    IsConnected (relCompactFilledHull X K) :=
  ⟨hKne.mono (subset_relCompactFilledHull K),
    isPreconnected_relCompactFilledHull hX hK hKpre⟩

/-- **L4 hole-filling exhaustion.** In a noncompact, preconnected, locally connected, weakly
locally compact Hausdorff space without compact connected components, take a compact exhaustion
`K` with preconnected nonempty stages and a base point `p` in the interior of every stage. Filling
in the relatively compact complementary components of each stage produces compact connected sets
which contain `p` in their interior, are strictly nested in the interior of the next stage, and
have frontier contained in the original stage. This is the L4 hole-filling step of A3 applied to
the connected regular exhaustion of `#56941`. -/
theorem filledHull_exhaustion_of_compactExhaustion [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    (K : CompactExhaustion X) (hKpre : ∀ n, IsPreconnected (K n))
    (hKne : ∀ n, (K n).Nonempty) (p : X) (hp : ∀ n, p ∈ interior (K n)) :
    ∀ n, IsCompact (relCompactFilledHull X (K n)) ∧
      IsConnected (relCompactFilledHull X (K n)) ∧
      p ∈ interior (relCompactFilledHull X (K n)) ∧
      relCompactFilledHull X (K n) ⊆ interior (relCompactFilledHull X (K (n + 1))) ∧
      frontier (relCompactFilledHull X (K n)) ⊆ K n := by
  have hX : ∀ x : X, ¬IsCompact (connectedComponent x) := by
    intro x hx
    rw [PreconnectedSpace.connectedComponent_eq_univ x] at hx
    exact (noncompact_univ X) hx
  intro n
  have hKclosed : IsClosed (K n) := (K.isCompact n).isClosed
  have hLcompact : IsCompact (relCompactFilledHull X (K n)) :=
    isCompact_relCompactFilledHull hX (K.isCompact n)
  have hLconn : IsConnected (relCompactFilledHull X (K n)) :=
    isConnected_relCompactFilledHull hX hKclosed (hKpre n) (hKne n)
  have hKsub : K n ⊆ relCompactFilledHull X (K n) := subset_relCompactFilledHull (K n)
  have hLsub : relCompactFilledHull X (K n) ⊆
      interior (relCompactFilledHull X (K (n + 1))) :=
    relCompactFilledHull_subset_interior hKclosed (K.subset_interior_succ n)
  have hpint : p ∈ interior (relCompactFilledHull X (K n)) :=
    interior_mono hKsub (hp n)
  have hfront : frontier (relCompactFilledHull X (K n)) ⊆ K n :=
    frontier_relCompactFilledHull_subset hKclosed
  exact ⟨hLcompact, hLconn, hpint, hLsub, hfront⟩

end TauCeti
