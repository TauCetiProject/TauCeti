/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Commuting

/-!
# Koszul differentials in low degrees

For the comparison with group cochains we use ordered pairs and triples
to test degree-two and degree-three identities. In these coordinates the
Koszul differential is the alternating sum with the displayed signs.
-/

public section

open Finset TauCeti.ExteriorAlgebra

namespace TauCeti

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder ι]

private lemma ordered_pair {S : Finset ι} (h : S.card = 2) :
    ∃ i j, i < j ∧ S = {i, j} := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, rfl⟩
  · exact ⟨j, i, h, by ext; simp [or_comm]⟩

private lemma ordered_triple {S : Finset ι} (h : S.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ S = {i, j, k} := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let i := S.min' hS
  have hi : i ∈ S := min'_mem _ _
  have he : (S.erase i).card = 2 := by rw [card_erase_of_mem hi, h]
  obtain ⟨j, k, hjk, hj⟩ := ordered_pair he
  have hj' : j ∈ S.erase i := by rw [hj]; simp
  obtain ⟨hji, hjS⟩ := mem_erase.mp hj'
  exact ⟨i, j, k, lt_of_le_of_ne (min'_le S j hjS) hji.symm, hjk,
    by rw [← hj, insert_erase hi]⟩

variable {a b : Finset ι → M}

omit [LinearOrder ι] in
lemma koszulCochains_ext_one (ha : a ∈ koszulCochains R ι M 1)
    (hb : b ∈ koszulCochains R ι M 1) (h : ∀ i, a {i} = b {i}) : a = b := by
  funext S
  by_cases hs : S.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hs
    exact h i
  · rw [mem_koszulCochains.mp ha S hs, mem_koszulCochains.mp hb S hs]

lemma koszulCochains_ext_two (ha : a ∈ koszulCochains R ι M 2)
    (hb : b ∈ koszulCochains R ι M 2) (h : ∀ i j, i < j → a {i, j} = b {i, j}) : a = b := by
  funext S
  by_cases hs : S.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := ordered_pair hs
    exact h i j hij
  · rw [mem_koszulCochains.mp ha S hs, mem_koszulCochains.mp hb S hs]

lemma koszulCochains_ext_three (ha : a ∈ koszulCochains R ι M 3)
    (hb : b ∈ koszulCochains R ι M 3)
    (h : ∀ i j k, i < j → j < k → a {i, j, k} = b {i, j, k}) : a = b := by
  funext S
  by_cases hs : S.card = 3
  · obtain ⟨i, j, k, hij, hjk, rfl⟩ := ordered_triple hs
    exact h i j k hij hjk
  · rw [mem_koszulCochains.mp ha S hs, mem_koszulCochains.mp hb S hs]

variable (D : ι → Module.End R M) (a : Finset ι → M) {i j k : ι}

lemma koszulCochainDifferential_singleton (i : ι) :
    koszulCochainDifferential D a {i} = D i (a ∅) := by
  simp [koszulCochainDifferential_apply, basisEraseSign_eq_neg_one_pow_card_filter_lt,
    filter_singleton]

lemma koszulCochainDifferential_pair (h : i < j) :
    koszulCochainDifferential D a {i, j} = D i (a {j}) - D j (a {i}) := by
  simp [koszulCochainDifferential_apply, h.ne, h, h.not_gt, erase_insert_of_ne,
    basisEraseSign_eq_neg_one_pow_card_filter_lt, filter_insert, filter_singleton,
    Units.neg_smul, sub_eq_add_neg]

lemma koszulCochainDifferential_triple (h : i < j) (l : j < k) :
    koszulCochainDifferential D a {i, j, k} =
      D i (a {j, k}) - D j (a {i, k}) + D k (a {i, j}) := by
  have m := h.trans l
  simp [koszulCochainDifferential_apply, h.ne, l.ne, m.ne, h, l, m,
    h.not_gt, l.not_gt, m.not_gt, erase_insert_of_ne,
    basisEraseSign_eq_neg_one_pow_card_filter_lt, filter_insert, filter_singleton,
    Units.neg_smul, sub_eq_add_neg, add_assoc]

end TauCeti
