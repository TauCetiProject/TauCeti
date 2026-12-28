/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Order.Interval.Set.Collapse
public import TauCeti.Topology.Instances.Real.Characterization
import TauCeti.Order.Monotone.Factorization
import TauCeti.Topology.Order.Interval.Gap

/-!
# Collapsing disjoint subintervals of the unit interval

* `TauCeti.exists_collapsing` collapses any pairwise disjoint family of proper closed
  subintervals. The quotient map can be used to descend a path constant on each interval.
  Its fibres are described by `TauCeti.preimage_singleton_eq_singleton_or_Icc`.
  For intervals of positive length, `Pairwise.countable_of_disjoint_Icc` gives countability.
  The whole interval has to be excluded: `TauCeti.exists_collapsing_iff`. For finitely many
  intervals `TauCeti.MeasureTheory.Constructions.UnitInterval.Collapse` has an explicit such map.
* `IsClosed.exists_collapsing_gaps` collapses the gaps of a closed set whose closed gaps are
  pairwise disjoint, and maps that set onto the whole interval.
* `Monotone.existsUnique_homeomorph_comp_eq_of_collapsing` compares two such maps by
  a unique increasing homeomorphism.

The right endpoints representing the collapsed intervals need not form a connected subspace
together with the remaining points. We use only their order and apply Cantor's characterisation
of the interval, `TauCeti.nonempty_orderIso_Icc_of_isLUB`.
-/

public section

open Set Function Topology unitInterval

namespace TauCeti

/-- Collapse pairwise disjoint closed subintervals of the unit interval, none equal to the
whole interval. The resulting monotone quotient map is continuous and surjective, fixes both
ends, and identifies precisely the distinct pairs lying in a common interval. -/
theorem exists_collapsing {ι : Type*} {a b : ι → unitInterval}
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i)))
    (hne : ∀ i, ¬ (a i = 0 ∧ b i = 1)) :
    ∃ q : unitInterval → unitInterval, IsQuotientMap q ∧ Monotone q ∧ q 0 = 0 ∧ q 1 = 1 ∧
      ∀ s t, s < t → (q s = q t ↔ ∃ i, a i ≤ s ∧ t ≤ b i) := by
  obtain ⟨p, hp, he⟩ := exists_monotone_eq_iff_mem_Icc hd
  let π := rangeFactorization p
  have hm : Monotone π := hp.rangeFactorization
  have hs : Surjective π := rangeFactorization_surjective
  have hπ (s t) (hst : s < t) : π s = π t ↔ ∃ i, a i ≤ s ∧ t ≤ b i :=
    Subtype.ext_iff.trans (he s t hst)
  have : Nontrivial (range p) := by
    refine ⟨π 0, π 1, fun h ↦ ?_⟩
    obtain ⟨i, hi, hi'⟩ := (hπ 0 1 zero_lt_one).mp h
    exact hne i ⟨hi.antisymm nonneg', le_one'.antisymm hi'⟩
  have hc (y) : IsClosed (π ⁻¹' {y}) := by
    obtain ⟨x, rfl⟩ := hs y
    rcases preimage_singleton_eq_singleton_or_Icc hd hπ x with h | ⟨i, h⟩
    · rw [h]
      exact isClosed_singleton
    · rw [h]
      exact isClosed_Icc
  obtain ⟨e⟩ := hm.nonempty_orderIso_unitInterval_of_isClosed_fibers hs hc
  have hq := e.monotone.comp hm
  have hsurj := e.surjective.comp hs
  obtain ⟨x, hx⟩ := hsurj 0
  obtain ⟨y, hy⟩ := hsurj 1
  exact ⟨e ∘ π, .of_surjective_continuous hsurj (hq.continuous_of_surjective hsurj), hq,
    le_antisymm ((hq nonneg').trans_eq hx) nonneg',
    le_antisymm le_one' (hy.symm.trans_le (hq le_one')),
    fun s t hst ↦ e.injective.eq_iff.trans (hπ s t hst)⟩

/-- Pairwise disjoint closed subintervals of the unit interval can be collapsed by a monotone map of
the unit interval onto itself that identifies no other points if and only if none of them is the
whole interval. -/
theorem exists_collapsing_iff {ι : Type*} {a b : ι → unitInterval}
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) :
    (∃ q : unitInterval → unitInterval, Surjective q ∧ Monotone q ∧
      ∀ s t, s < t → (q s = q t ↔ ∃ i, a i ≤ s ∧ t ≤ b i)) ↔ ∀ i, ¬ (a i = 0 ∧ b i = 1) := by
  refine ⟨fun ⟨q, hs, hm, hq⟩ i ⟨ha, hb⟩ ↦ ?_, fun hne ↦ ?_⟩
  · have h01 : q 0 = q 1 := (hq 0 1 zero_lt_one).2 ⟨i, ha.le, hb.ge⟩
    have hc (t) : q t = q 0 := le_antisymm ((hm le_one').trans_eq h01.symm) (hm nonneg')
    obtain ⟨x, hx⟩ := hs 0
    obtain ⟨y, hy⟩ := hs 1
    exact zero_ne_one (hx.symm.trans ((hc x).trans ((hc y).symm.trans hy)))
  · obtain ⟨q, hq, hm, -, -, h⟩ := exists_collapsing hd hne
    exact ⟨q, hq.surjective, hm, h⟩

/-- Collapse the gaps of a closed subset `A` of the unit interval that contains `0`, `1` and a third
point, where a *gap* is an interval between two points of `A` with no point of `A` strictly
between them. If the closed gaps are pairwise disjoint, there is a monotone quotient map of the unit
interval onto itself that fixes both ends, maps `A` onto the whole interval, and identifies two
distinct points of `A` exactly when they bound a gap. -/
theorem _root_.IsClosed.exists_collapsing_gaps {A : Set unitInterval} (hA : IsClosed A)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hd : {p : unitInterval × unitInterval | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧
      Ioo p.1 p.2 ∩ A = ∅}.PairwiseDisjoint fun p ↦ Icc p.1 p.2)
    (hne : (Ioo 0 1 ∩ A).Nonempty) :
    ∃ q : unitInterval → unitInterval, IsQuotientMap q ∧ Monotone q ∧ q 0 = 0 ∧ q 1 = 1 ∧
      SurjOn q A univ ∧ ∀ s ∈ A, ∀ t ∈ A, s < t → (q s = q t ↔ Ioo s t ∩ A = ∅) := by
  obtain ⟨q, hq, hqm, hq0, hq1, hqi⟩ := exists_collapsing
    ((pairwise_subtype_iff_pairwise_set _ _).2 hd)
    fun ⟨⟨s, t⟩, hs, ht, hst, hgap⟩ ⟨hs0, ht1⟩ ↦ hne.ne_empty (by
      simpa [show s = 0 from hs0, show t = 1 from ht1] using hgap)
  refine ⟨q, hq, hqm, hq0, hq1, fun z _ ↦ ?_, fun s hs t ht hst ↦
    (hqi s t hst).trans ⟨?_, fun h ↦ ⟨⟨(s, t), hs, ht, hst, h⟩, le_rfl, le_rfl⟩⟩⟩
  · -- A point outside `A` has the same image as the left end of the gap containing it.
    obtain ⟨w, rfl⟩ := hq.surjective z
    by_cases hwA : w ∈ A
    · exact ⟨w, hwA, rfl⟩
    obtain ⟨s, hs, t, ht, -, -, hw, hst⟩ := hA.exists_gap_of_mem_Icc h0 h1 w.property
    have hsw : s < w := hw.1.lt_of_ne fun h ↦ hwA (h ▸ hs)
    refine ⟨s, hs, (hqi s w hsw).2 ⟨⟨(s, t), hs, ht, hsw.trans_le hw.2, ?_⟩, le_rfl, hw.2⟩⟩
    exact eq_empty_iff_forall_notMem.2 fun z hz ↦ (hst z hz.2).elim hz.1.1.not_ge hz.1.2.not_ge
  · rintro ⟨⟨⟨u, v⟩, hu, hv, huv, h⟩, hus, htv⟩
    exact subset_empty_iff.1 <| (inter_subset_inter_left _ (Ioo_subset_Ioo hus htv)).trans h.subset

end TauCeti

/-- Two monotone surjections collapsing the same intervals and identifying no other
distinct points differ by a unique increasing homeomorphism. -/
theorem Monotone.existsUnique_homeomorph_comp_eq_of_collapsing {ι : Type*}
    {a b : ι → unitInterval} {q q' : unitInterval → unitInterval}
    (hq : Monotone q) (hq' : Monotone q') (hs : Surjective q) (hs' : Surjective q')
    (h : ∀ s t, s < t → (q s = q t ↔ ∃ i, a i ≤ s ∧ t ≤ b i))
    (h' : ∀ s t, s < t → (q' s = q' t ↔ ∃ i, a i ≤ s ∧ t ≤ b i)) :
    ∃! e : unitInterval ≃ₜ unitInterval, Monotone e ∧ e ∘ q = q' := by
  obtain ⟨e, he, _⟩ := hq.existsUnique_orderIso_comp_eq hq' hs hs'
    fun s t hst ↦ (h s t hst).trans (h' s t hst).symm
  refine ⟨e.toHomeomorph, ⟨e.monotone, he⟩, ?_⟩
  exact fun _ hf ↦ DFunLike.coe_injective (hs.injective_comp_right (hf.2.trans he.symm))
