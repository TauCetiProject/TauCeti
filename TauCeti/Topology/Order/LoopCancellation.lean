/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Zorn
import TauCeti.Topology.Order.Interval.Gap

/-!
# Maximal loop cancellations

Let `f` be a map from a complete, densely ordered linear order `α`, such as the unit interval. A
*loop* of `f` is a pair `s < t` with `f s = f t`. This file cuts out loops of `f` until none is
left: it produces a closed set `A` containing `⊥` and `⊤` such that `f` takes equal values at two
distinct points of `A` exactly when `A` has no point strictly between them. The complement of `A`
is the union of the open intervals that are cut out. Collapsing the closures of those intervals
identifies two points of `A` exactly when `f` does, so `f` restricted to `A` descends to an
injective map. For a path between distinct points this gives an arc inside the path, see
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
* `TauCeti.eq_univ_of_injective_of_forall_eq_iff`: an injective map has no loops to cut out.
* `TauCeti.eq_iff_Ioo_inter_Iic_union_singleton_top_eq_empty` and
  `TauCeti.eq_iff_Ioo_inter_singleton_bot_union_Ici_eq_empty`: if `f` is injective on `Iic a` and
  `f a = f ⊤`, the set `Iic a ∪ {⊤}` is as in the theorem, and dually. In general `A` is not
  unique.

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

/-- **Maximal loop cancellation.** Let `f` be a map, continuous or not, from a complete, densely
ordered linear order with the order topology, and suppose that `f` permits loop deletion: if `s < t`
and `f` takes equal values at points arbitrarily close to `s` from the right and to `t` from the
left, then `f s = f t`. Then there is a closed set `A` containing both ends of the order such that
`f` takes equal values at two distinct points of `A` exactly when no point of `A` lies strictly
between them. -/
theorem exists_isClosed_forall_eq_iff {X : Type*} {f : α → X}
    (hf : ∀ s t, s < t → (∃ᶠ p in 𝓝[≥] s ×ˢ 𝓝[≤] t, f p.1 = f p.2) → f s = f t) :
    ∃ A : Set α, IsClosed A ∧ ⊥ ∈ A ∧ ⊤ ∈ A ∧
      ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅) := by
  -- Take a minimal closed set containing both ends all of whose gaps are loops.
  let S : Set (Set α) := {A | IsClosed A ∧ ⊥ ∈ A ∧ ⊤ ∈ A ∧
    ∀ s ∈ A, ∀ t ∈ A, s < t → Ioo s t ∩ A = ∅ → f s = f t}
  obtain ⟨A, hA⟩ := zorn_superset S fun c hcS hc ↦ by
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun A hA ↦ (hcS hA).1, fun A hA ↦ (hcS hA).2.1,
      fun A hA ↦ (hcS hA).2.2.1, fun s hs t ht hst hgap ↦ hf s t hst ?_⟩,
      fun A hA ↦ sInter_subset_of_mem hA⟩
    refine frequently_iff.2 fun hW ↦ ?_
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hW
    have hdir : DirectedOn (· ⊇ ·) c := IsChain.directedOn hc.symm
    obtain ⟨A, hA, s', hs', t', ht', hst', hgap'⟩ :=
      hdir.exists_gap_of_sInter (fun A hA ↦ (hcS hA).1) hs ht hst hgap hU hV
    exact ⟨(s', t'), hUV ⟨hs'.2, ht'.2⟩, (hcS hA).2.2.2 s' hs'.1 t' ht'.1 hst' hgap'⟩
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

/-- An injective map has no loops to cut out: if `A` is a closed set containing both ends, and an
injective `f` takes equal values at two distinct points of `A` exactly when no point of `A` lies
strictly between them, then `A` is everything. -/
theorem eq_univ_of_injective_of_forall_eq_iff {α X : Type*} [CompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {f : α → X} (hf : Function.Injective f) {A : Set α}
    (hA : IsClosed A) (hbot : ⊥ ∈ A) (htop : ⊤ ∈ A)
    (hloop : ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅)) : A = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨l, hl, r, hr, -, -, hx, hz⟩ := hA.exists_gap_of_mem_Icc hbot htop ⟨bot_le, le_top⟩
  rcases (hx.1.trans hx.2).eq_or_lt with hlr | hlr
  · rwa [hx.1.antisymm (hlr ▸ hx.2)] at hl
  · refine (hlr.ne (hf ((hloop l hl r hr hlr).2 ?_))).elim
    exact eq_empty_iff_forall_notMem.2 fun z hz' ↦
      (hz z hz'.2).elim hz'.1.1.not_ge hz'.1.2.not_ge

/-- If `f` is injective up to `a` and takes the same value at `a` and at the greatest element, the
whole part of `f` after `a` can be cut out. -/
theorem eq_iff_Ioo_inter_Iic_union_singleton_top_eq_empty {α X : Type*} [LinearOrder α]
    [DenselyOrdered α] [OrderTop α] {f : α → X} {a s t : α} (hf : InjOn f (Iic a))
    (ha : f a = f ⊤) (hs : s ∈ Iic a ∪ {⊤}) (ht : t ∈ Iic a ∪ {⊤}) (hst : s < t) :
    f s = f t ↔ Ioo s t ∩ (Iic a ∪ {⊤}) = ∅ := by
  have hsa : s ≤ a := hs.resolve_right fun h ↦ (h ▸ hst).not_ge le_top
  rcases le_or_gt t a with hta | hta
  · obtain ⟨z, hz⟩ := exists_between hst
    exact iff_of_false (fun h ↦ hst.ne (hf hsa hta h))
      (Nonempty.ne_empty ⟨z, hz, .inl (hz.2.le.trans hta)⟩)
  obtain rfl : t = ⊤ := ht.resolve_left hta.not_ge
  rw [← ha, hf.eq_iff hsa self_mem_Iic]
  refine ⟨?_, fun h ↦ hsa.antisymm (le_of_not_gt fun h' ↦ h.subset ⟨⟨h', hta⟩, .inl le_rfl⟩)⟩
  rintro rfl
  exact eq_empty_iff_forall_notMem.2 fun z hz ↦ hz.2.elim hz.1.1.not_ge hz.1.2.ne

/-- If `f` is injective from `a` on and takes the same value at `a` and at the least element, the
whole part of `f` before `a` can be cut out. -/
theorem eq_iff_Ioo_inter_singleton_bot_union_Ici_eq_empty {α X : Type*} [LinearOrder α]
    [DenselyOrdered α] [OrderBot α] {f : α → X} {a s t : α} (hf : InjOn f (Ici a))
    (ha : f ⊥ = f a) (hs : s ∈ {⊥} ∪ Ici a) (ht : t ∈ {⊥} ∪ Ici a) (hst : s < t) :
    f s = f t ↔ Ioo s t ∩ ({⊥} ∪ Ici a) = ∅ := by
  have hat : a ≤ t := ht.resolve_left fun h ↦ (h ▸ hst).not_ge bot_le
  rcases le_or_gt a s with has | has
  · obtain ⟨z, hz⟩ := exists_between hst
    exact iff_of_false (fun h ↦ hst.ne (hf has hat h))
      (Nonempty.ne_empty ⟨z, hz, .inr (has.trans hz.1.le)⟩)
  obtain rfl : s = ⊥ := hs.resolve_right has.not_ge
  rw [ha, hf.eq_iff self_mem_Ici hat]
  refine ⟨?_, fun h ↦ hat.antisymm (le_of_not_gt fun h' ↦ h.subset ⟨⟨has, h'⟩, .inr le_rfl⟩)⟩
  rintro rfl
  exact eq_empty_iff_forall_notMem.2 fun z hz ↦ hz.2.elim hz.1.1.ne' hz.1.2.not_ge

end TauCeti
