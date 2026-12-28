/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Reindexing summable families of Hahn series

Mathlib's `HahnSeries.SummableFamily.embDomain` extends a summable family by zero along an
embedding of index types. This file restricts a family along an embedding instead,
`HahnSeries.SummableFamily.comapDomain`. When the family vanishes outside the range of the
embedding, the restriction has the same sum (`HahnSeries.SummableFamily.hsum_comapDomain`).

Along an arbitrary map `f : α → β` of index types, the members with the same value of `f` can be
added up, `HahnSeries.SummableFamily.mapDomain`. This is the analogue of `Finsupp.mapDomain`, and it
does not change the sum of the family (`HahnSeries.SummableFamily.hsum_mapDomain`).
-/

public section

namespace HahnSeries.SummableFamily

variable {Γ R α β : Type*} [PartialOrder Γ] [AddCommMonoid R]

/-- The restriction of a summable family along an embedding of index types. -/
def comapDomain (s : SummableFamily Γ R β) (e : α ↪ β) : SummableFamily Γ R α where
  toFun a := s (e a)
  isPWO_iUnion_support' :=
    s.isPWO_iUnion_support.mono <| Set.iUnion_subset fun a =>
      Set.subset_iUnion (fun b => (s b).support) (e a)
  finite_co_support' g := (s.finite_co_support g).preimage e.injective.injOn

@[simp] theorem comapDomain_apply (s : SummableFamily Γ R β) (e : α ↪ β) (a : α) :
    s.comapDomain e a = s (e a) :=
  (rfl)

/-- Extending a family by zero and restricting it again gives the family back. -/
@[simp] theorem comapDomain_embDomain (s : SummableFamily Γ R α) (e : α ↪ β) :
    (s.embDomain e).comapDomain e = s := by
  ext1 a
  simp

/-- A family that vanishes outside the range of an embedding is recovered from its restriction. -/
theorem embDomain_comapDomain (s : SummableFamily Γ R β) (e : α ↪ β)
    (h : ∀ b ∉ Set.range e, s b = 0) : (s.comapDomain e).embDomain e = s := by
  ext1 b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    simp
  · rw [embDomain_of_notMem_range _ _ hb, h b hb]

/-- Restricting a summable family along an embedding does not change its sum when the family
vanishes outside the range of the embedding. -/
theorem hsum_comapDomain (s : SummableFamily Γ R β) (e : α ↪ β)
    (h : ∀ b ∉ Set.range e, s b = 0) : (s.comapDomain e).hsum = s.hsum := by
  rw [← hsum_embDomain _ e, embDomain_comapDomain s e h]

/-- An exponent of a sum over a fibre of `f` is an exponent of one of the summands. -/
private theorem mem_iUnion_support_of_mapDomain_ne_zero {s : SummableFamily Γ R α} {f : α → β}
    {g : Γ} {b : β} (h : (s.coeff g).mapDomain f b ≠ 0) : g ∈ ⋃ a, (s a).support := by
  contrapose h
  have h0 : s.coeff g = 0 := by
    ext a
    simpa using fun ha => h (Set.mem_iUnion.mpr ⟨a, ha⟩)
  simp [h0]

/-- The summable family obtained from `s` by grouping the indices along `f : α → β`: its member at
`b` is the formal sum of the `s a` with `f a = b`. The fibres of `f` need not be finite. -/
noncomputable def mapDomain (f : α → β) (s : SummableFamily Γ R α) : SummableFamily Γ R β where
  toFun b :=
    { coeff g := (s.coeff g).mapDomain f b
      isPWO_support' :=
        s.isPWO_iUnion_support.mono fun _ => mem_iUnion_support_of_mapDomain_ne_zero }
  isPWO_iUnion_support' := s.isPWO_iUnion_support.mono <|
    Set.iUnion_subset fun _ _ => mem_iUnion_support_of_mapDomain_ne_zero
  finite_co_support' g := ((s.coeff g).mapDomain f).hasFiniteSupport

/-- The coefficients at `g` of the grouped family, as a finitely supported function of the index,
are grouped by `Finsupp.mapDomain`. -/
@[simp] theorem coeff_mapDomain (f : α → β) (s : SummableFamily Γ R α) (g : Γ) :
    (s.mapDomain f).coeff g = (s.coeff g).mapDomain f :=
  Finsupp.ext fun _ => (rfl)

@[simp] theorem coeff_mapDomain_apply (f : α → β) (s : SummableFamily Γ R α) (b : β) (g : Γ) :
    (s.mapDomain f b).coeff g = (s.coeff g).mapDomain f b :=
  (rfl)

/-- When the fibre of `f` over `b` is finite, the member of `s.mapDomain f` at `b` is the sum of the
members of `s` over the fibre. -/
theorem mapDomain_apply_eq_sum (f : α → β) (s : SummableFamily Γ R α) {b : β} {t : Finset α}
    (ht : ∀ a, a ∈ t ↔ f a = b) : s.mapDomain f b = ∑ a ∈ t, s a := by
  classical
  ext g
  rw [coeff_mapDomain_apply, Finsupp.mapDomain_apply, HahnSeries.coeff_sum, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, coeff_def]
  refine Finset.sum_subset (fun a ha => (ht a).mpr (Finset.mem_filter.mp ha).2.symm) ?_
  exact fun a ha hn => by_contra fun h =>
    hn (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, ((ht a).mp ha).symm⟩)

/-- Grouping the indices of a summable family does not change its sum. -/
@[simp] theorem hsum_mapDomain (f : α → β) (s : SummableFamily Γ R α) :
    (s.mapDomain f).hsum = s.hsum := by
  ext g
  simp only [coeff_hsum_eq_sum, coeff_mapDomain, coeff_mapDomain_apply]
  simpa only [Finsupp.sum, AddMonoidHom.id_apply, coeff_def] using
    Finsupp.sum_mapDomain_index_addMonoidHom (f := f) (s := s.coeff g) fun _ => .id R

end HahnSeries.SummableFamily
