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

end HahnSeries.SummableFamily
