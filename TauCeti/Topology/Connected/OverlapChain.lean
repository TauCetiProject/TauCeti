/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.LocallyFinite
import Mathlib.Order.Preorder.Finite
import TauCeti.Topology.Connected.Basic

/-!
# Connected components of a union of open preconnected sets

Let `s i`, for `i` in an index set `t`, be open preconnected sets. Call two indices *linked* when
the corresponding sets meet. Then a point `y` lies in the connected component of a point `x` in
`⋃ i ∈ t, s i` exactly when a finite chain of linked indices leads from a set containing `x` to
a set containing `y` (`TauCeti.mem_connectedComponentIn_biUnion_iff`, and
`TauCeti.mem_connectedComponentIn_iUnion_iff` for a whole indexed family). So the component of `x`
is the union of the members reached by chains from a member containing `x`
(`TauCeti.connectedComponentIn_biUnion_eq`). The typical example is a union of open balls in a
real normed space; this is how the clusters of a Boolean model of continuum percolation are
described.

One direction needs no openness: the members reached by a chain from a member containing `x` lie
in the component of `x` (`TauCeti.subset_connectedComponentIn_biUnion_of_reflTransGen`).

When the union is connected and the cover finite, one can build up the union by adjoining
one overlapping member at a time (`IsConnected.induction_on_finite_iUnion`).

For a locally finite cover `𝒞` whose union is preconnected (without assuming openness), any two
nonempty members are linked by a finite chain of members where consecutive members meet in closure
(`LocallyFinite.reflTransGen_closure_inter_of_isPreconnected_sUnion`, specialized to finite covers
as `Set.Finite.reflTransGen_closure_inter_of_isPreconnected_sUnion`).

The component characterizations, except `TauCeti.connectedComponentIn_biUnion_eq`, are adapted from
the unmerged Tau Ceti pull request 62474 by the GitHub user blakeyoung1983.
-/

public section

open Set Relation

namespace TauCeti

variable {α ι : Type*} [TopologicalSpace α] {t : Set ι} {s : ι → Set α}

/-- **Chains of meeting preconnected sets stay in one component.** If the sets `s i`, `i ∈ t`, are
preconnected, `x ∈ s i` with `i ∈ t`, and `j` is reached from `i` by a chain of indices of `t`
whose consecutive sets meet, then `s j` lies in the connected component of `x` in
`⋃ i ∈ t, s i`. -/
theorem subset_connectedComponentIn_biUnion_of_reflTransGen
    (hsc : ∀ i ∈ t, IsPreconnected (s i)) {i j : ι} {x : α} (hi : i ∈ t) (hx : x ∈ s i)
    (h : ReflTransGen (fun i j ↦ i ∈ t ∧ j ∈ t ∧ (s i ∩ s j).Nonempty) i j) :
    s j ⊆ connectedComponentIn (⋃ i ∈ t, s i) x := by
  induction h with
  | refl => exact (hsc i hi).subset_connectedComponentIn hx (subset_biUnion_of_mem hi)
  | tail _ hkl ih =>
    obtain ⟨-, hl, z, hzk, hzl⟩ := hkl
    rw [connectedComponentIn_eq (ih hzk)]
    exact (hsc _ hl).subset_connectedComponentIn hzl (subset_biUnion_of_mem hl)

/-- **Components of a union of open preconnected sets.** For open preconnected sets `s i`,
`i ∈ t`, a point `y` lies in the connected component of `x` in `⋃ i ∈ t, s i` exactly when there
are `i, j ∈ t` with `x ∈ s i`, `y ∈ s j`, and a chain of indices of `t` from `i` to `j` whose
consecutive sets meet. -/
theorem mem_connectedComponentIn_biUnion_iff (hso : ∀ i ∈ t, IsOpen (s i))
    (hsc : ∀ i ∈ t, IsPreconnected (s i)) {x y : α} :
    y ∈ connectedComponentIn (⋃ i ∈ t, s i) x ↔
      ∃ i ∈ t, ∃ j ∈ t, x ∈ s i ∧ y ∈ s j ∧
        ReflTransGen (fun i j ↦ i ∈ t ∧ j ∈ t ∧ (s i ∩ s j).Nonempty) i j := by
  refine ⟨fun hy ↦ ?_, fun ⟨i, hi, j, _, hx, hy, h⟩ ↦
    subset_connectedComponentIn_biUnion_of_reflTransGen hsc hi hx h hy⟩
  have hxU : x ∈ ⋃ i ∈ t, s i := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxU
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hy)
  refine ⟨i, hi, j, hj, hxi, hyj, ?_⟩
  refine ReflTransGen.mono (fun k l ⟨hk, hl, z, hz, _⟩ ↦ ⟨hk, hl, z, hz⟩) _ _
    (isPreconnected_connectedComponentIn.reflTransGen_of_subset_biUnion hso
      (connectedComponentIn_subset _ _) hi ⟨x, hxi, mem_connectedComponentIn hxU⟩ hj
      ⟨y, hyj, hy⟩)

/-- **Components of a union of open preconnected sets**, for a whole indexed family: `y` lies in
the connected component of `x` in `⋃ i, s i` exactly when there are `i` and `j` with `x ∈ s i`,
`y ∈ s j`, and a chain of indices from `i` to `j` whose consecutive sets meet. -/
theorem mem_connectedComponentIn_iUnion_iff (hso : ∀ i, IsOpen (s i))
    (hsc : ∀ i, IsPreconnected (s i)) {x y : α} :
    y ∈ connectedComponentIn (⋃ i, s i) x ↔
      ∃ i j, x ∈ s i ∧ y ∈ s j ∧ ReflTransGen (fun i j ↦ (s i ∩ s j).Nonempty) i j := by
  simpa using mem_connectedComponentIn_biUnion_iff (t := univ) (fun i _ ↦ hso i) (fun i _ ↦ hsc i)
    (x := x) (y := y)

/-- The connected component of `x` in a union `⋃ i ∈ t, s i` of open preconnected sets is the
union of the members reached, by a chain of indices of `t` whose consecutive sets meet, from a
member containing `x`. -/
theorem connectedComponentIn_biUnion_eq (hso : ∀ i ∈ t, IsOpen (s i))
    (hsc : ∀ i ∈ t, IsPreconnected (s i)) (x : α) :
    connectedComponentIn (⋃ i ∈ t, s i) x =
      ⋃ j ∈ {j | ∃ i ∈ t, x ∈ s i ∧
        ReflTransGen (fun i j ↦ i ∈ t ∧ j ∈ t ∧ (s i ∩ s j).Nonempty) i j}, s j := by
  ext y
  rw [mem_connectedComponentIn_biUnion_iff hso hsc]
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨i, hi, j, _, hx, hy, h⟩ ↦ ⟨j, ⟨i, hi, hx, h⟩, hy⟩,
    fun ⟨j, ⟨i, hi, hx, h⟩, hy⟩ ↦ ⟨i, hi, j, ?_, hx, hy, h⟩⟩
  obtain rfl | ⟨_, _, _, hj, _⟩ := h.cases_tail
  exacts [hi, hj]

/-- **Closure-adjacency chains in a locally finite cover of a preconnected set.** If a locally
finite family `𝒞` has preconnected union, then any two nonempty members of `𝒞` are linked by a
finite chain in `𝒞` whose consecutive members satisfy
`(A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty`. -/
theorem _root_.LocallyFinite.reflTransGen_closure_inter_of_isPreconnected_sUnion
    {𝒞 : Set (Set α)} (h𝒞 : LocallyFinite (fun A : 𝒞 => A.val))
    (hconn : IsPreconnected (⋃₀ 𝒞)) {C D : Set α} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞)
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    ReflTransGen (fun A B => A ∈ 𝒞 ∧ B ∈ 𝒞 ∧
      ((A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty)) C D := by
  let s : 𝒞 → Set (⋃₀ 𝒞) := fun A => Subtype.val ⁻¹' closure A.val
  have hcov : (⋃ A : 𝒞, s A) = univ := eq_univ_of_forall fun ⟨x, hx⟩ => by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.1 hx
    exact mem_iUnion.2 ⟨⟨A, hA⟩, subset_closure hxA⟩
  have hpre : IsPreconnected (⋃ A : 𝒞, s A) :=
    hcov.symm ▸ (isPreconnected_iff_preconnectedSpace.1 hconn).isPreconnected_univ
  have hne {A : Set α} (hA : A ∈ 𝒞) (hAne : A.Nonempty) : (s ⟨A, hA⟩).Nonempty :=
    let ⟨x, hx⟩ := hAne; ⟨⟨x, mem_sUnion.2 ⟨A, hA, hx⟩⟩, subset_closure hx⟩
  have hchain := (hpre.transGen_of_iUnion_of_isClosed
    (h𝒞.closure.preimage_continuous continuous_subtypeVal)
    (fun A => isClosed_closure.preimage continuous_subtypeVal)
    ⟨C, hC⟩ ⟨D, hD⟩ (hne hC hCne) (hne hD hDne)).to_reflTransGen
  refine hchain.lift' Subtype.val fun A B ⟨⟨x, hx⟩, hxA, hxB⟩ => ?_
  obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 hx
  exact (ReflTransGen.single ⟨A.property, hE, .inr ⟨x, hxE, hxA⟩⟩).tail
    ⟨hE, B.property, .inl ⟨x, hxE, hxB⟩⟩

/-- **Closure-adjacency chains in a finite cover of a preconnected set.** If a finite family `𝒞`
has preconnected union, then any two nonempty members of `𝒞` are linked by a finite chain in `𝒞`
whose consecutive members satisfy `(A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty`. -/
theorem _root_.Set.Finite.reflTransGen_closure_inter_of_isPreconnected_sUnion {𝒞 : Set (Set α)}
    (h𝒞 : 𝒞.Finite) (hconn : IsPreconnected (⋃₀ 𝒞)) {C D : Set α} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞)
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    ReflTransGen (fun A B => A ∈ 𝒞 ∧ B ∈ 𝒞 ∧
      ((A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty)) C D :=
  letI : Finite 𝒞 := h𝒞.to_subtype
  (locallyFinite_of_finite _).reflTransGen_closure_inter_of_isPreconnected_sUnion
    hconn hC hD hCne hDne

end TauCeti

/-- Induction on a connected union of finitely many open sets. Starting with one member,
one may adjoin a member at a time provided it overlaps the current union.
Individual members need not be connected. -/
theorem IsConnected.induction_on_finite_iUnion {α ι : Type*} [TopologicalSpace α]
    [Finite ι] {U : ι → Set α} (hc : IsConnected (⋃ i, U i)) (ho : ∀ i, IsOpen (U i))
    (P : Set α → Prop) (single : ∀ i, P (U i))
    (step : ∀ V, IsOpen V → V ⊆ ⋃ i, U i → P V → ∀ i, (V ∩ U i).Nonempty → P (V ∪ U i)) :
    P (⋃ i, U i) := by
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  let S := {s : Set ι | i ∈ s ∧ P (⋃ j ∈ s, U j)}
  obtain ⟨s, ⟨his, hs⟩, hmax⟩ := (Set.toFinite S).exists_maximal ⟨{i}, by simp [S, single]⟩
  have hsub : (⋃ j ∈ s, U j) ⊆ ⋃ i, U i :=
    iUnion₂_subset fun j _ ↦ subset_iUnion U j
  have next_mem {j k} (hj : j ∈ s) (hjk : (U j ∩ U k).Nonempty) : k ∈ s := by
    obtain ⟨y, hyj, hyk⟩ := hjk
    have h : insert k s ∈ S := by
      refine ⟨mem_insert_of_mem _ his, ?_⟩
      rw [biUnion_insert, union_comm]
      exact step _ (isOpen_iUnion fun l ↦ isOpen_iUnion fun _ ↦ ho l) hsub hs k
        ⟨y, mem_iUnion₂.mpr ⟨j, hj, hyj⟩, hyk⟩
    exact hmax h (subset_insert _ _) (mem_insert _ _)
  suffices (⋃ j ∈ s, U j) = ⋃ i, U i by rwa [← this]
  refine Subset.antisymm hsub fun y hy ↦ ?_
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  refine mem_iUnion₂.mpr ⟨j, ?_, hj⟩
  have hchain := hc.isPreconnected.transGen_of_iUnion ho j i ⟨y, hj⟩ ⟨x, hi⟩
  exact hchain.closed' (P := fun k ↦ k ∈ s)
    (fun h hk ↦ next_mem hk (by rwa [inter_comm])) his
