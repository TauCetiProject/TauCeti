/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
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

In a locally finite family `𝒞`, the union of the members reached from a given set `C` by finite
chains of members where consecutive members meet in closure is clopen in `⋃₀ 𝒞`
(`LocallyFinite.isClopen_preimage_sUnion_reflTransGen_closure_inter`).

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

/-- **Closure-adjacency components of a locally finite cover are clopen.** In a locally finite
family `𝒞`, the union of the members reached from a given set `C` by finite chains in `𝒞` whose
consecutive members meet in closure (`(A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty`) is
clopen in `⋃₀ 𝒞`. -/
theorem _root_.LocallyFinite.isClopen_preimage_sUnion_reflTransGen_closure_inter
    {𝒞 : Set (Set α)} (h𝒞 : LocallyFinite (fun A : 𝒞 => A.val)) (C : Set α) :
    IsClopen (Subtype.val ⁻¹' ⋃₀ {B ∈ 𝒞 | ReflTransGen
      (fun A B => A ∈ 𝒞 ∧ B ∈ 𝒞 ∧ ((A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty)) C B} :
      Set (⋃₀ 𝒞)) := by
  let adj : Set α → Set α → Prop :=
    fun A B => A ∈ 𝒞 ∧ B ∈ 𝒞 ∧ ((A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty)
  let 𝒞' : Set (Set α) := {B ∈ 𝒞 | ReflTransGen adj C B}
  have hcl (𝒮 : Set (Set α)) (h𝒮 : 𝒮 ⊆ 𝒞)
      (hclosed : ∀ A ∈ 𝒮, ∀ B ∈ 𝒞, (B ∩ closure A).Nonempty → B ∈ 𝒮) :
      IsClosed (Subtype.val ⁻¹' ⋃₀ 𝒮 : Set (⋃₀ 𝒞)) := by
    have heq : (Subtype.val ⁻¹' ⋃₀ 𝒮 : Set (⋃₀ 𝒞)) = Subtype.val ⁻¹' ⋃ A : 𝒮, closure A.val := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_sUnion, mem_iUnion, Subtype.exists]
      refine ⟨fun ⟨A, hA, hxA⟩ => ⟨A, hA, subset_closure hxA⟩, fun ⟨A, hA, hxA⟩ => ?_⟩
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.1 hx
      exact ⟨B, hclosed A hA B hB ⟨x, hxB, hxA⟩, hxB⟩
    rw [heq]
    have hlf : LocallyFinite (fun A : 𝒮 => closure A.val) :=
      LocallyFinite.comp_injective (f := fun A : 𝒞 => closure A.val)
        (g := fun A : 𝒮 => ⟨A.val, h𝒮 A.property⟩) h𝒞.closure
        fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)
    exact (hlf.isClosed_iUnion fun _ => isClosed_closure).preimage continuous_subtypeVal
  have hUclosed : IsClosed (Subtype.val ⁻¹' ⋃₀ 𝒞' : Set (⋃₀ 𝒞)) :=
    hcl 𝒞' (sep_subset _ _) fun A hA B hB hBA => ⟨hB, hA.2.tail ⟨hA.1, hB, .inr hBA⟩⟩
  have hVclosed : IsClosed (Subtype.val ⁻¹' ⋃₀ (𝒞 \ 𝒞') : Set (⋃₀ 𝒞)) :=
    hcl (𝒞 \ 𝒞') sdiff_subset fun A hA B hB hBA =>
      ⟨hB, fun hB' => hA.2 ⟨hA.1, hB'.2.tail ⟨hB, hA.1, .inl hBA⟩⟩⟩
  have hcompl : (Subtype.val ⁻¹' ⋃₀ 𝒞' : Set (⋃₀ 𝒞))ᶜ = Subtype.val ⁻¹' ⋃₀ (𝒞 \ 𝒞') := by
    ext ⟨x, hx⟩
    simp only [mem_compl_iff, mem_preimage, mem_sUnion, mem_sdiff, not_exists, not_and]
    refine ⟨fun hxU => ?_, fun ⟨B, ⟨hB, hBn⟩, hxB⟩ A hA hxA =>
      hBn ⟨hB, hA.2.tail ⟨hA.1, hB, .inl ⟨x, hxA, subset_closure hxB⟩⟩⟩⟩
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.1 hx
    exact ⟨B, ⟨hB, fun hB' => hxU B hB' hxB⟩, hxB⟩
  exact ⟨hUclosed, isClosed_compl_iff.1 (hcompl ▸ hVclosed)⟩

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
