/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Order.Interval.Set.Collapse
public import TauCeti.Topology.Instances.Real.Characterization
import TauCeti.Order.Monotone.Factorization

/-!
# Collapsing disjoint subintervals of the unit interval

* `TauCeti.exists_collapsing` collapses any pairwise disjoint family of proper closed
  subintervals. The quotient map can be used to descend a path constant on each interval.
  Its fibres are described by `TauCeti.preimage_singleton_eq_singleton_or_Icc`.
  For intervals of positive length, `Pairwise.countable_of_disjoint_Icc` gives countability.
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
