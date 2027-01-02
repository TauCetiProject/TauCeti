/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Order.Interval.Basic

/-!
# Gaps of closed sets in a linear order

Between two points of a closed set, each point belongs to a closed interval with
endpoints in the set and no data strictly between them. This permits interpolation by chords.
A point outside the set lies in the open interval between two such endpoints.
The gaps of the intersection of a directed family of closed sets, for instance of a chain, are
approximated from inside by gaps of members of the family.
-/

public section

open Set Topology

/-- A point between two data sites is bracketed by consecutive sites, possibly equal. -/
theorem IsClosed.exists_gap_of_mem_Icc {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {s : Set α} {a b x : α}
    (hs : IsClosed s) (ha : a ∈ s) (hb : b ∈ s)
    (hx : x ∈ Icc a b) :
    ∃ l ∈ s, ∃ r ∈ s, a ≤ l ∧ r ≤ b ∧ x ∈ Icc l r ∧ ∀ z ∈ s, z ≤ l ∨ r ≤ z := by
  have hl := (hs.inter isClosed_Iic).isGreatest_csSup ⟨a, ha, hx.1⟩
    (bddAbove_Iic.mono inter_subset_right)
  have hr := (hs.inter isClosed_Ici).isLeast_csInf ⟨b, hb, hx.2⟩
    (bddBelow_Ici.mono inter_subset_right)
  exact ⟨_, hl.1.1, _, hr.1.1, hl.2 ⟨ha, hx.1⟩, hr.2 ⟨hb, hx.2⟩, ⟨hl.1.2, hr.1.2⟩,
    fun z hz ↦ (le_total z x).imp (fun h ↦ hl.2 ⟨hz, h⟩) (fun h ↦ hr.2 ⟨hz, h⟩)⟩

/-- A point outside a closed set `s` that lies between two points of `s` belongs to an open interval
with ends in `s` that contains no point of `s`. -/
theorem IsClosed.exists_gap_of_mem_Icc_of_notMem {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {s : Set α} {a b x : α}
    (hs : IsClosed s) (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ Icc a b) (hxs : x ∉ s) :
    ∃ l ∈ s, ∃ r ∈ s, x ∈ Ioo l r ∧ Ioo l r ∩ s = ∅ := by
  obtain ⟨l, hl, r, hr, -, -, hxlr, hz⟩ := hs.exists_gap_of_mem_Icc ha hb hx
  exact ⟨l, hl, r, hr, TauCeti.mem_Ioo_of_mem_Icc_of_not (· ∈ s) hl hr hxlr hxs,
    eq_empty_iff_forall_notMem.2 fun z hz' ↦
      (hz z hz'.2).elim hz'.1.1.not_ge hz'.1.2.not_ge⟩

/-- In a conditionally complete, densely ordered linear order with the order topology, let `c` be a
family of closed sets directed by reverse inclusion, for instance a chain, and let `s < t` be points
of its intersection with no point of the intersection strictly between them. Then for all
neighbourhoods `U` of `s` from the right and `V` of `t` from the left, some member of `c` has two
points `s' < t'`, with `s'` in `U` and `t'` in `V`, and no point of that member strictly between
them. -/
theorem DirectedOn.exists_gap_of_sInter {α : Type*} [ConditionallyCompleteLinearOrder α]
    [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α] {c : Set (Set α)}
    (hc : DirectedOn (· ⊇ ·) c) (hcl : ∀ A ∈ c, IsClosed A) {s t : α} (hs : s ∈ ⋂₀ c)
    (ht : t ∈ ⋂₀ c) (hst : s < t) (hgap : Ioo s t ∩ ⋂₀ c = ∅) {U V : Set α} (hU : U ∈ 𝓝[≥] s)
    (hV : V ∈ 𝓝[≤] t) :
    ∃ A ∈ c, ∃ s' ∈ A ∩ U, ∃ t' ∈ A ∩ V, s' < t' ∧ Ioo s' t' ∩ A = ∅ := by
  have hne : c.Nonempty := ne_empty_iff_nonempty.1 fun h ↦
    (nonempty_Ioo.2 hst).ne_empty (by simpa [h] using hgap)
  obtain ⟨u, ⟨hsu, hut⟩, hU⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hst).1 hU
  obtain ⟨v, ⟨-, hvt⟩, hV⟩ := (mem_nhdsLE_iff_exists_mem_Ico_Ioc_subset hst).1 hV
  obtain ⟨x, hsx, hxu⟩ := exists_between hsu
  obtain ⟨y, hy, hyt⟩ := exists_between (max_lt (hxu.trans_le hut) hvt)
  obtain ⟨hxy, hvy⟩ := max_lt_iff.1 hy
  -- By compactness some member of the family misses the whole of `[x, y] ⊆ (s, t)`.
  obtain ⟨_, ⟨A, hA, rfl⟩, hAxy⟩ := (isCompact_Icc (a := x) (b := y)).elim_directedOn_cover
    (compl '' c) (forall_mem_image.2 fun A hA ↦ (hcl A hA).isOpen_compl)
    (by
      rw [← compl_sInter, subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]
      exact subset_empty_iff.1 <| (inter_subset_inter_left _ <|
        Icc_subset_Ioo hsx hyt).trans hgap.subset)
    (directedOn_image.2 <| hc.mono fun _ _ h ↦ compl_subset_compl.2 h)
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
