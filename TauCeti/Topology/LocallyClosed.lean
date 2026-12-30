/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.LocallyClosed

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Locally closed sets

A set is locally closed exactly when it is a difference of two open sets
(`TauCeti.isLocallyClosed_iff_exists_sdiff`).

Finite intersections of locally closed sets are locally closed
(`TauCeti.isLocallyClosed_iInter_of_finite`).

The frontier of a closed or open set is nowhere dense (`IsClosed.isNowhereDense_frontier`,
`IsOpen.isNowhereDense_frontier`), and the sets with nowhere dense frontier are closed under unions
of two sets (`IsNowhereDense.frontier_union`). Such a set is nowhere dense exactly when its interior
is empty (`IsNowhereDense.isNowhereDense_iff_of_frontier`). In particular a locally closed set is
nowhere dense exactly when its interior is empty (`IsLocallyClosed.isNowhereDense_iff`). Since
finite unions of nowhere dense sets are nowhere dense, the interiors of finitely many locally closed
sets covering a space have dense union (`TauCeti.dense_iUnion_interior_of_isLocallyClosed`), and if
the space is nonempty one of them is nonempty
(`TauCeti.nonempty_interior_of_iUnion_of_isLocallyClosed`). More generally, the interiors of
finitely many locally closed sets covering an open set are dense in it
(`TauCeti.subset_closure_iUnion_interior_of_isLocallyClosed`). These are the finite analogues of the
Baire category arguments `dense_iUnion_interior_of_closed` and
`nonempty_interior_of_iUnion_of_closed`, valid in every topological space.

If finitely many locally closed sets cover a space, and the closure of each is a union of some of
them, they can be numbered so that every initial union is open
(`TauCeti.exists_equiv_fin_isOpen_biUnion_of_isLocallyClosed`).

A nonempty open set has a point off a given nowhere dense set (`IsNowhereDense.exists_mem_notMem`).

A set with empty interior need not be nowhere dense: the rationals have empty interior and are
dense in the real line. They are not locally closed.

A locally compact subspace of a Hausdorff space is locally closed
(`TauCeti.isLocallyClosed_of_locallyCompactSpace`), the converse of
`IsLocallyClosed.locallyCompactSpace`. So is the range of an embedding of a locally compact space
into a Hausdorff space (`Topology.IsEmbedding.isLocallyClosed_range`).
-/

public section

open Set Topology

variable {X ι : Type*} [TopologicalSpace X] {s t : Set X}

/-- The frontier of a closed set is nowhere dense. -/
theorem IsClosed.isNowhereDense_frontier (hs : IsClosed s) : IsNowhereDense (frontier s) :=
  isClosed_frontier.isNowhereDense_iff.2 (interior_frontier hs)

/-- The frontier of an open set is nowhere dense. -/
theorem IsOpen.isNowhereDense_frontier (hs : IsOpen s) : IsNowhereDense (frontier s) :=
  frontier_compl s ▸ hs.isClosed_compl.isNowhereDense_frontier

/-- If two sets have nowhere dense frontiers, then so does their union. -/
theorem IsNowhereDense.frontier_union (hs : IsNowhereDense (frontier s))
    (ht : IsNowhereDense (frontier t)) : IsNowhereDense (frontier (s ∪ t)) :=
  (hs.union ht).mono <| (frontier_union_subset s t).trans <|
    union_subset_union inter_subset_left inter_subset_right

/-- A set with nowhere dense frontier is nowhere dense exactly when its interior is empty. -/
theorem IsNowhereDense.isNowhereDense_iff_of_frontier (h : IsNowhereDense (frontier s)) :
    IsNowhereDense s ↔ interior s = ∅ := by
  refine ⟨fun hs ↦ subset_empty_iff.1 (hs ▸ interior_mono subset_closure), fun hs ↦ h.mono ?_⟩
  rw [frontier, hs, sdiff_empty]
  exact subset_closure

/-- A locally closed set is nowhere dense exactly when its interior is empty. -/
theorem IsLocallyClosed.isNowhereDense_iff (hs : IsLocallyClosed s) :
    IsNowhereDense s ↔ interior s = ∅ := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hs
  exact ((hU.isNowhereDense_frontier.union hZ.isNowhereDense_frontier).mono <|
    (frontier_inter_subset U Z).trans <| union_subset_union inter_subset_left
      inter_subset_right).isNowhereDense_iff_of_frontier

/-- A nonempty open set has a point off a given nowhere dense set. -/
theorem IsNowhereDense.exists_mem_notMem {U : Set X} (hs : IsNowhereDense s) (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, x ∉ s :=
  let ⟨x, hxs, hxU⟩ := (interior_eq_empty_iff_dense_compl.1 hs).exists_mem_open hU hne
  ⟨x, hxU, fun h ↦ hxs (subset_closure h)⟩

namespace TauCeti

/-- A set is locally closed exactly when it is a difference of two open sets. -/
theorem isLocallyClosed_iff_exists_sdiff :
    IsLocallyClosed s ↔ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ s = U \ V := by
  constructor
  · rintro ⟨U, Z, hU, hZ, rfl⟩
    exact ⟨U, Zᶜ, hU, hZ.isOpen_compl, by rw [Set.sdiff_eq, compl_compl]⟩
  · rintro ⟨U, V, hU, hV, rfl⟩
    exact ⟨U, Vᶜ, hU, hV.isClosed_compl, Set.sdiff_eq _ _⟩

/-- A finite intersection of locally closed sets is locally closed. -/
theorem isLocallyClosed_iInter_of_finite [Finite ι] {s : ι → Set X}
    (hs : ∀ i, IsLocallyClosed (s i)) : IsLocallyClosed (⋂ i, s i) := by
  choose U Z hU hZ h using hs
  simp only [h, Set.iInter_inter_distrib]
  exact (isOpen_iInter_of_finite hU).isLocallyClosed.inter (isClosed_iInter hZ).isLocallyClosed

/-- **A locally compact subspace of a Hausdorff space is locally closed.** This is the converse of
`IsLocallyClosed.locallyCompactSpace`. -/
theorem isLocallyClosed_of_locallyCompactSpace [T2Space X] [LocallyCompactSpace s] :
    IsLocallyClosed s := by
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  intro x hx
  rw [isLocallyClosedAt_iff_exists_inter_closure_subset]
  obtain ⟨K, hK, -, hKc⟩ := local_compact_nhds (x := (⟨x, hx⟩ : s)) (n := univ) Filter.univ_mem
  obtain ⟨V, hV, hVK⟩ := mem_nhds_subtype _ _ _ |>.1 hK
  refine ⟨interior V, interior_mem_nhds.2 hV, fun y hy ↦ ?_⟩
  have hKcl := (hKc.image continuous_subtypeVal).isClosed
  have h1 : interior V ∩ s ⊆ Subtype.val '' K := fun z ⟨hz, hzu⟩ ↦
    ⟨⟨z, hzu⟩, hVK (mem_preimage.2 (interior_subset hz)), rfl⟩
  obtain ⟨z, -, rfl⟩ := closure_minimal h1 hKcl (isOpen_interior.inter_closure hy)
  exact z.property

/-- **Finite covers by locally closed sets.** If finitely many locally closed sets cover an open set
`W`, then the union of their interiors is dense in `W`. -/
theorem subset_closure_iUnion_interior_of_isLocallyClosed [Finite ι] {f : ι → Set X}
    (hf : ∀ i, IsLocallyClosed (f i)) {W : Set X} (hW : IsOpen W) (hWf : W ⊆ ⋃ i, f i) :
    W ⊆ closure (⋃ i, interior (f i)) := by
  -- The part of `W` outside the closure is open, and covered by the nowhere dense sets
  -- `f i \ interior (f i)`.
  have hnd : IsNowhereDense (⋃ i, f i \ interior (f i)) := .iUnion fun i ↦ by
    refine ((hf i).inter isOpen_interior.isClosed_compl.isLocallyClosed).isNowhereDense_iff.2 ?_
    rw [interior_inter, interior_compl]
    exact (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)).inter_eq
  rw [← sdiff_eq_empty, ← (hW.sdiff isClosed_closure).interior_eq]
  refine subset_empty_iff.1 ((interior_mono fun x hx ↦ subset_closure ?_).trans
    (Eq.subset (hnd : interior (closure _) = ∅)))
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hWf hx.1)
  exact mem_iUnion.2 ⟨i, hi, fun h ↦ hx.2 (subset_closure (mem_iUnion.2 ⟨i, h⟩))⟩

/-- If a space is the union of finitely many locally closed sets, the union of their interiors is
dense. This is the finite analogue of `dense_iUnion_interior_of_closed`, valid in every topological
space. -/
theorem dense_iUnion_interior_of_isLocallyClosed [Finite ι] {f : ι → Set X}
    (hf : ∀ i, IsLocallyClosed (f i)) (hU : ⋃ i, f i = univ) :
    Dense (⋃ i, interior (f i)) :=
  fun x ↦ subset_closure_iUnion_interior_of_isLocallyClosed hf isOpen_univ hU.ge (mem_univ x)

/-- If a nonempty space is the union of finitely many locally closed sets, one of them has nonempty
interior. -/
theorem nonempty_interior_of_iUnion_of_isLocallyClosed [Nonempty X] [Finite ι] {f : ι → Set X}
    (hf : ∀ i, IsLocallyClosed (f i)) (hU : ⋃ i, f i = univ) :
    ∃ i, (interior (f i)).Nonempty :=
  nonempty_iUnion.1 (dense_iUnion_interior_of_isLocallyClosed hf hU).nonempty

/-- **Ordering a finite cover by locally closed sets.** Let finitely many locally closed sets `Z i`
cover a space, and let `Z i ⊆ closure (Z j)` whenever `Z i` meets `closure (Z j)`; for disjoint
`Z i` this says that the closure of each of them is a union of some of them. Then the sets can be
numbered so that every initial union `Z₁ ∪ … ∪ Zₙ` is open. For instance the `Z i` may be the orbits
of a group acting with finitely many orbits, all of them locally closed. -/
theorem exists_equiv_fin_isOpen_biUnion_of_isLocallyClosed [Finite ι] {Z : ι → Set X}
    (hcov : ⋃ i, Z i = univ) (hZ : ∀ i, IsLocallyClosed (Z i))
    (hfr : ∀ i j, (Z i ∩ closure (Z j)).Nonempty → Z i ⊆ closure (Z j)) :
    ∃ e : Fin (Nat.card ι) ≃ ι,
      ∀ n : ℕ, IsOpen (⋃ (j : Fin (Nat.card ι)) (_ : (j : ℕ) < n), Z (e j)) := by
  -- Number the sets by the number `f i` of sets whose closure contains `Z i`.
  let f (i : ι) : ℕ := {j | Z i ⊆ closure (Z j)}.ncard
  have hf {i j : ι} (hij : Z j ⊆ closure (Z i)) (h : f j ≤ f i) : Z i ⊆ closure (Z j) := by
    have hsub : {l | Z i ⊆ closure (Z l)} ⊆ {l | Z j ⊆ closure (Z l)} := fun l hl ↦
      hij.trans (closure_minimal hl isClosed_closure)
    exact (Set.eq_of_subset_of_ncard_le hsub h (Set.toFinite _)).symm.subset
      (show j ∈ {l | Z j ⊆ closure (Z l)} from subset_closure)
  let e₀ : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let e := (Tuple.sort (f ∘ e₀)).trans e₀
  have he {j l : Fin (Nat.card ι)} (h : j ≤ l) : f (e j) ≤ f (e l) :=
    Tuple.monotone_sort (f ∘ e₀) h
  refine ⟨e, fun n ↦ isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
  -- Near `x ∈ Z (e j)` there are only points of `Z (e j)` and of sets whose closure contains `x`.
  have hN : ∀ᶠ y in 𝓝 x, ∀ l, x ∉ closure (Z (e l)) → y ∉ closure (Z (e l)) :=
    Filter.eventually_all.2 fun l ↦ by
      by_cases hl : x ∈ closure (Z (e l))
      · exact .of_forall fun _ h ↦ (h hl).elim
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hl] with y hy _ using hy
  filter_upwards [hN, (hZ (e j)).isOpen_coborder.mem_nhds (subset_coborder hxj)] with y hy hyj
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ y))
  obtain ⟨l, rfl⟩ := e.surjective i
  obtain hl | hl := lt_or_ge (l : ℕ) n
  · exact mem_iUnion₂.2 ⟨l, hl, hi⟩
  · have hxl : x ∈ closure (Z (e l)) := by
      by_contra h
      exact hy l h (subset_closure hi)
    have hlj := hf (hfr _ _ ⟨x, hxj, hxl⟩) (he (Fin.le_def.2 (hj.le.trans hl)))
    exact mem_iUnion₂.2 ⟨j, hj, coborder_inter_closure.subset ⟨hyj, hlj hi⟩⟩

end TauCeti

/-- **An embedding of a locally compact space into a Hausdorff space has locally closed range.**
The range is homeomorphic to the source, hence locally compact
(`TauCeti.isLocallyClosed_of_locallyCompactSpace`). -/
theorem Topology.IsEmbedding.isLocallyClosed_range {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space X] {f : Y → X} (hf : IsEmbedding f) :
    IsLocallyClosed (range f) :=
  have : LocallyCompactSpace (range f) := hf.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  TauCeti.isLocallyClosed_of_locallyCompactSpace
