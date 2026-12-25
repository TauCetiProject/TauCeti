/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Zorn
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Order.Interval.Gap

/-!
# Maximal loop cancellations

Let `f` be a map from a complete, densely ordered linear order `α`, such as the unit interval. A
*loop* of `f` is a pair `s < t` with `f s = f t`. This file cuts out loops of `f` until none is
left: it produces a closed set `A` containing `⊥` and `⊤` such that `f` takes equal values at two
distinct points of `A` exactly when `A` has no point strictly between them. The complement of `A`
is the union of the open intervals that are cut out, and collapsing the closures of those intervals
turns `f` into an injective map. For a path this gives an arc inside the path, see
`TauCeti.Topology.Path.LoopCancellation`.

The hypothesis on `f` is that it *permits loop deletion*: whenever `s < t` and loops of `f` have
ends arbitrarily close to `s` from the right and to `t` from the left, `s < t` is itself a loop.
In terms of filters, this is the condition
`∀ s t, s < t → (∃ᶠ p in 𝓝[≥] s ×ˢ 𝓝[≤] t, f p.1 = f p.2) → f s = f t`.
It holds for every continuous map to a Hausdorff space. It is the only property of `f` that is
used; in particular `f` need not be continuous.

## Main declarations

* `Continuous.eq_of_frequently_nhdsGE_prod_nhdsLE`: continuous maps to Hausdorff spaces permit loop
  deletion.
* `TauCeti.exists_isClosed_forall_eq_iff`: the maximal loop cancellation theorem.
* `TauCeti.pairwiseDisjoint_Icc_of_forall_eq_iff`: the closed intervals that are cut out are
  pairwise disjoint.

## References

* J. Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242, Remark 1,
  Remark 2, Proposition 2 and Lemma 3. The statements there are about families of open intervals;
  here they are phrased with the closed complement of their union.
-/

public section

open Filter Set Topology

/-- A continuous map to a Hausdorff space permits loop deletion: if it takes equal values at points
arbitrarily close to `s` from the right and to `t` from the left, it takes equal values at `s` and
`t`. -/
theorem Continuous.eq_of_frequently_nhdsGE_prod_nhdsLE {α X : Type*} [TopologicalSpace α]
    [Preorder α] [TopologicalSpace X] [T2Space X] {f : α → X} (hf : Continuous f) {s t : α}
    (h : ∃ᶠ p in 𝓝[≥] s ×ˢ 𝓝[≤] t, f p.1 = f p.2) : f s = f t :=
  tendsto_nhds_unique_of_frequently_eq
    ((hf.tendsto s).comp (tendsto_nhdsWithin_iff.1 tendsto_fst).1)
    ((hf.tendsto t).comp (tendsto_nhdsWithin_iff.1 tendsto_snd).1) h

namespace TauCeti

section Chain

variable {α : Type*} [CompleteLinearOrder α] [DenselyOrdered α] [TopologicalSpace α]
  [OrderTopology α]

/-- The gaps of the intersection of a chain of closed sets are approximated from inside by gaps of
members of the chain. -/
private theorem exists_gap_of_isChain {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (hcl : ∀ A ∈ c, IsClosed A) {s t : α} (hs : s ∈ ⋂₀ c) (ht : t ∈ ⋂₀ c)
    (hst : s < t) (hgap : Ioo s t ∩ ⋂₀ c = ∅) {U V : Set α} (hU : U ∈ 𝓝[≥] s) (hV : V ∈ 𝓝[≤] t) :
    ∃ A ∈ c, ∃ s' ∈ A ∩ U, ∃ t' ∈ A ∩ V, s' < t' ∧ Ioo s' t' ∩ A = ∅ := by
  obtain ⟨u, ⟨hsu, hut⟩, hU⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hst).1 hU
  obtain ⟨v, ⟨-, hvt⟩, hV⟩ := (mem_nhdsLE_iff_exists_mem_Ico_Ioc_subset hst).1 hV
  obtain ⟨x, hsx, hxu⟩ := exists_between hsu
  obtain ⟨y, hy, hyt⟩ := exists_between (max_lt (hxu.trans_le hut) hvt)
  obtain ⟨hxy, hvy⟩ := max_lt_iff.1 hy
  -- By compactness some member of the chain misses the whole of `[x, y] ⊆ (s, t)`.
  obtain ⟨_, ⟨A, hA, rfl⟩, hAxy⟩ := (isCompact_Icc (a := x) (b := y)).elim_directedOn_cover
    (compl '' c) (forall_mem_image.2 fun A hA ↦ (hcl A hA).isOpen_compl)
    (by
      rw [← compl_sInter, subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]
      exact subset_empty_iff.1 <| (inter_subset_inter_left _ <|
        Icc_subset_Ioo hsx hyt).trans hgap.subset)
    (by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      rcases hc.total hA hB with h | h
      · exact ⟨_, mem_image_of_mem _ hA, Subset.rfl, compl_subset_compl.2 h⟩
      · exact ⟨_, mem_image_of_mem _ hB, compl_subset_compl.2 h, Subset.rfl⟩)
    (hne.image _)
  -- The gap of this member around `x` starts in `[s, x)` and ends in `(y, t]`.
  obtain ⟨s', hs', t', ht', hss', htt', ⟨hs'x, hxt'⟩, hz⟩ :=
    (hcl A hA).exists_gap_of_mem_Icc (hs A hA) (ht A hA) ⟨hsx.le, (hxy.trans hyt).le⟩
  have hs'x : s' < x := hs'x.lt_of_ne fun h ↦ hAxy ⟨h.ge, h.trans_le hxy.le⟩ hs'
  have hyt' : y < t' := lt_of_not_ge fun h ↦ hAxy ⟨hxt', h⟩ ht'
  refine ⟨A, hA, s', ⟨hs', hU ⟨hss', hs'x.trans hxu⟩⟩, t', ⟨ht', hV ⟨hvy.trans hyt', htt'⟩⟩,
    hs'x.trans_le hxt', ?_⟩
  exact eq_empty_iff_forall_notMem.2 fun z hz' ↦
    (hz z hz'.2).elim hz'.1.1.not_ge hz'.1.2.not_ge

/-- **Maximal loop cancellation.** Let `f` be a map, continuous or not, from a complete, densely
ordered linear order, and suppose that `f` permits loop deletion: if `s < t` and `f` takes equal
values at points arbitrarily close to `s` from the right and to `t` from the left, then
`f s = f t`. Then there is a closed set `A` containing both ends of the order such that `f` takes
equal values at two distinct points of `A` exactly when no point of `A` lies strictly between
them. -/
theorem exists_isClosed_forall_eq_iff {X : Type*} {f : α → X}
    (hf : ∀ s t, s < t → (∃ᶠ p in 𝓝[≥] s ×ˢ 𝓝[≤] t, f p.1 = f p.2) → f s = f t) :
    ∃ A : Set α, IsClosed A ∧ ⊥ ∈ A ∧ ⊤ ∈ A ∧
      ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅) := by
  -- Take a minimal closed set containing both ends all of whose gaps are loops.
  let S : Set (Set α) := {A | IsClosed A ∧ ⊥ ∈ A ∧ ⊤ ∈ A ∧
    ∀ s ∈ A, ∀ t ∈ A, s < t → Ioo s t ∩ A = ∅ → f s = f t}
  have huniv : univ ∈ S := by
    refine ⟨isClosed_univ, mem_univ _, mem_univ _, fun s _ t _ hst h ↦ ?_⟩
    exact ((nonempty_Ioo.2 hst).ne_empty (by simpa using h)).elim
  obtain ⟨A, -, hA⟩ := zorn_superset_nonempty S (fun c hcS hc hne ↦ by
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun A hA ↦ (hcS hA).1, fun A hA ↦ (hcS hA).2.1,
      fun A hA ↦ (hcS hA).2.2.1, fun s hs t ht hst hgap ↦ hf s t hst ?_⟩,
      fun A hA ↦ sInter_subset_of_mem hA⟩
    refine frequently_iff.2 fun hW ↦ ?_
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hW
    obtain ⟨A, hA, s', hs', t', ht', hst', hgap'⟩ :=
      exists_gap_of_isChain hc hne (fun A hA ↦ (hcS hA).1) hs ht hst hgap hU hV
    exact ⟨(s', t'), hUV ⟨hs'.2, ht'.2⟩, (hcS hA).2.2.2 s' hs'.1 t' ht'.1 hst' hgap'⟩) univ huniv
  obtain ⟨hcl, hbot, htop, hloop⟩ := hA.prop
  refine ⟨A, hcl, hbot, htop, fun s hs t ht hst ↦ ⟨fun hfst ↦ ?_, hloop s hs t ht hst⟩⟩
  -- Cutting out one more loop of `f` gives another such set, so it changes nothing.
  have hmem : A \ Ioo s t ∈ S := by
    refine ⟨hcl.sdiff isOpen_Ioo, ⟨hbot, fun h ↦ h.1.not_ge bot_le⟩,
      ⟨htop, fun h ↦ h.2.not_ge le_top⟩, fun u hu v hv huv hgap ↦ ?_⟩
    have hs' : s ∉ Ioo u v := fun h ↦ hgap.subset ⟨h, hs, left_notMem_Ioo⟩
    have ht' : t ∉ Ioo u v := fun h ↦ hgap.subset ⟨h, ht, right_notMem_Ioo⟩
    by_cases h : Ioo u v ∩ A = ∅
    · exact hloop u hu.1 v hv.1 huv h
    -- Otherwise the gap `u < v` contains a point of `A` between `s` and `t`, so it is `s < t`.
    obtain ⟨z, hz, hzA⟩ := ne_empty_iff_nonempty.1 h
    have hzst : z ∈ Ioo s t := by_contra fun h ↦ hgap.subset ⟨hz, hzA, h⟩
    have hsu : s = u := le_antisymm
      (le_of_not_gt fun h ↦ hs' ⟨h, hzst.1.trans hz.2⟩)
      (le_of_not_gt fun h ↦ hu.2 ⟨h, hz.1.trans hzst.2⟩)
    have htv : t = v := le_antisymm
      (le_of_not_gt fun h ↦ hv.2 ⟨hzst.1.trans hz.2, h⟩)
      (le_of_not_gt fun h ↦ ht' ⟨hz.1.trans hzst.2, h⟩)
    rwa [← hsu, ← htv]
  have := hA.le_of_le hmem sdiff_subset
  exact eq_empty_iff_forall_notMem.2 fun z hz ↦ (this hz.2).2 hz.1

end Chain

/-- If a map `f` takes equal values at two distinct points of `A` exactly when no point of `A` lies
strictly between them, then the closed intervals bounded by consecutive points of `A` are pairwise
disjoint: two of them sharing an endpoint would combine to a larger loop of `f`. -/
theorem pairwiseDisjoint_Icc_of_forall_eq_iff {α X : Type*} [LinearOrder α] {f : α → X} {A : Set α}
    (hA : ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅)) :
    {p : α × α | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ Ioo p.1 p.2 ∩ A = ∅}.PairwiseDisjoint
      fun p ↦ Icc p.1 p.2 := by
  -- Two such intervals with a common point, the first starting no later, are equal.
  have key {s t u v x : α} (hs : s ∈ A) (ht : t ∈ A) (hst : s < t) (hgst : Ioo s t ∩ A = ∅)
      (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) (hguv : Ioo u v ∩ A = ∅) (hsu : s ≤ u)
      (hxt : x ≤ t) (hux : u ≤ x) : s = u ∧ t = v := by
    rcases hsu.eq_or_lt with rfl | hsu
    · refine ⟨rfl, le_antisymm (le_of_not_gt fun h ↦ ?_) (le_of_not_gt fun h ↦ ?_)⟩
      · exact hgst.subset ⟨⟨huv, h⟩, hv⟩
      · exact hguv.subset ⟨⟨hst, h⟩, ht⟩
    · obtain rfl : u = t := (hux.trans hxt).antisymm
        (le_of_not_gt fun h ↦ hgst.subset ⟨⟨hsu, h⟩, hu⟩)
      have := ((hA s hs u hu hst).2 hgst).trans ((hA u hu v hv huv).2 hguv)
      exact (((hA s hs v hv (hst.trans huv)).1 this).subset ⟨⟨hst, huv⟩, hu⟩).elim
  rintro ⟨s, t⟩ ⟨hs, ht, hst, hgst⟩ ⟨u, v⟩ ⟨hu, hv, huv, hguv⟩ hne
  refine disjoint_left.2 fun x hx hx' ↦ hne ?_
  rcases le_total s u with h | h
  · obtain ⟨rfl, rfl⟩ := key hs ht hst hgst hu hv huv hguv h hx.2 hx'.1
    rfl
  · obtain ⟨rfl, rfl⟩ := key hu hv huv hguv hs ht hst hgst h hx'.2 hx.1
    rfl

end TauCeti
