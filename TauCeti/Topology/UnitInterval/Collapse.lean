/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Order.Interval.Set.Collapse
public import TauCeti.Order.Monotone.Factorization
public import TauCeti.Topology.Instances.Real.Characterization
public import TauCeti.Topology.Order.Interval.Disjoint
import TauCeti.Topology.Order.Compact

/-!
# Collapsing disjoint subintervals of the unit interval

* `Monotone.nonempty_orderIso_unitInterval_of_isClosed_fibers` identifies a nontrivial
  ordered quotient of the unit interval with closed fibres with the unit interval itself.
* `TauCeti.exists_collapsing` collapses any pairwise disjoint family of proper closed
  subintervals. The quotient map can be used to descend a path constant on each interval.
  Its fibres are described by `TauCeti.preimage_singleton_eq_singleton_or_Icc`.
  For intervals of positive length, `Pairwise.countable_of_disjoint_Icc` gives countability.
* By `Monotone.existsUnique_orderIso_comp_eq`, two such maps differ by a unique increasing
  homeomorphism (use `OrderIso.toHomeomorph`).

The right endpoints representing the collapsed intervals need not form a connected subspace
together with the remaining points. We use only their order and apply Cantor's characterisation
of the interval, `TauCeti.nonempty_orderIso_Icc_of_isLUB`.
-/

public section

open Set Function Topology unitInterval

/-- A nontrivial linear order that is a monotone image of the unit interval with closed fibres
has the order type of the unit interval. No topology on the image is required. -/
theorem Monotone.nonempty_orderIso_unitInterval_of_isClosed_fibers {α : Type*} [LinearOrder α]
    [Nontrivial α] {p : unitInterval → α} (hp : Monotone p) (hs : Surjective p)
    (hc : ∀ y, IsClosed (p ⁻¹' {y})) : Nonempty (α ≃o unitInterval) := by
  have hn (y : α) : (p ⁻¹' {y}).Nonempty := preimage_singleton_nonempty.mpr (hs y)
  choose r hr using fun y ↦ (hc y).isCompact.exists_isGreatest (hn y)
  have he (y : α) : p (r y) = y := (hr y).1
  -- Taking the last point of a fibre is right adjoint to the projection.
  have gc : GaloisConnection p r := by
    intro x y
    constructor
    · intro h
      rcases h.lt_or_eq with hlt | heq
      · exact (hp.reflect_lt (hlt.trans_eq (he y).symm)).le
      · exact (hr y).2 heq
    · exact fun h ↦ (hp h).trans_eq (he y)
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  refine TauCeti.nonempty_orderIso_Icc_of_isLUB ?_ (hD.image p) ?_
  · intro s
    obtain ⟨x, hx⟩ := TauCeti.exists_isLUB_of_compactSpace (s := p ⁻¹' s)
    exact ⟨p x, image_preimage_eq s hs ▸ gc.isLUB_l_image hx⟩
  · intro u v huv
    obtain ⟨l, hl⟩ := (hc v).isCompact.exists_isLeast (hn v)
    have hel : p l = v := hl.1
    have hlt : r u < l := hp.reflect_lt (by rwa [he, hel])
    obtain ⟨x, hx, hrx, hxl⟩ := hd.exists_between hlt
    refine ⟨p x, mem_image_of_mem _ hx, lt_of_not_ge (mt (gc x u).mp hrx.not_ge), ?_⟩
    exact ((hp hxl.le).trans_eq hel).lt_of_ne fun e ↦ hxl.not_ge (hl.2 e)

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
  have hm : Monotone π := fun _ _ h ↦ Subtype.coe_le_coe.mp (hp h)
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

end TauCeti
