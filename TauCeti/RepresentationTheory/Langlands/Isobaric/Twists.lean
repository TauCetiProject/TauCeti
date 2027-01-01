/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Multiset.Filter
public import TauCeti.RepresentationTheory.Langlands.TwistString.Parity

/-!
# Isobaric twists with cuspidal labels

In the combinatorial part of C. P. Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, §2.3, (2.3.1) and (2.3.6), keep each unitary cuspidal
label attached to its doubled exponents. This lets us recover a full multiset of blocks
and detect stability under duality from the twists. The analytic identification of the
label and exponent of a twist is separate. The theorem `even_count_isobaricTwists_iff`
tests the Arthur parity condition on the twists at self-dual labels.
-/

public section

namespace TauCeti.Langlands

open Multiset

variable {α : Type*}

/-- The multiset of labelled twists. Each occurrence of a block `(a, n)` with cuspidal label
`a` and dimension `n + 1` contributes the pairs `(a, n - 2 * j)` for `0 ≤ j ≤ n`.
The second coordinate is twice the twist exponent. -/
def isobaricTwists (s : Multiset (α × ℕ)) : Multiset (α × ℤ) :=
  s.bind fun p => (twistString p.2).map (Prod.mk p.1)

/-- Expand each block and combine the resulting multisets with multiplicity. -/
theorem isobaricTwists_def (s : Multiset (α × ℕ)) :
    isobaricTwists s = s.bind fun p => (twistString p.2).map (Prod.mk p.1) := by
  rw [isobaricTwists]

/-- A labelled twist comes from a block with the same label. -/
@[simp]
theorem mem_isobaricTwists {s : Multiset (α × ℕ)} {a : α} {k : ℤ} :
    (a, k) ∈ isobaricTwists s ↔ ∃ n, (a, n) ∈ s ∧ k ∈ twistString n := by
  simp only [isobaricTwists_def, mem_bind, Prod.exists, mem_map, Prod.mk.injEq]
  grind

/-- The empty parameter has no twists. -/
@[simp]
theorem isobaricTwists_zero : isobaricTwists (0 : Multiset (α × ℕ)) = 0 := by
  simp [isobaricTwists_def]

/-- One block contributes its labelled twist string. -/
@[simp]
theorem isobaricTwists_singleton (p : α × ℕ) :
    isobaricTwists {p} = (twistString p.2).map (Prod.mk p.1) := by
  simp [isobaricTwists_def]

/-- Inserting one block adds its labelled twist string. -/
@[simp]
theorem isobaricTwists_cons (p : α × ℕ) (s : Multiset (α × ℕ)) :
    isobaricTwists (p ::ₘ s) = (twistString p.2).map (Prod.mk p.1) + isobaricTwists s := by
  rw [isobaricTwists_def, cons_bind, isobaricTwists_def]

/-- Adding parameters adds their multisets of twists. -/
@[simp]
theorem isobaricTwists_add (s t : Multiset (α × ℕ)) :
    isobaricTwists (s + t) = isobaricTwists s + isobaricTwists t := by
  rw [isobaricTwists_def, add_bind, isobaricTwists_def, isobaricTwists_def]

/-- The number of twists is the total dimension of the blocks. -/
@[simp]
theorem card_isobaricTwists (s : Multiset (α × ℕ)) :
    (isobaricTwists s).card = (s.map fun p => p.2 + 1).sum := by
  simp [isobaricTwists_def, card_bind]

/-- A parameter of dimension two is one block of dimension two or a sum of two blocks of
dimension one. -/
theorem card_isobaricTwists_eq_two_iff {s : Multiset (α × ℕ)} :
    (isobaricTwists s).card = 2 ↔ (∃ a, s = {(a, 1)}) ∨ ∃ a b, s = {(a, 0), (b, 0)} := by
  refine ⟨fun h ↦ ?_, by rintro (⟨a, rfl⟩ | ⟨a, b, rfl⟩) <;> simp⟩
  rw [card_isobaricTwists] at h
  rcases s.empty_or_exists_mem with rfl | ⟨⟨a, n⟩, ha⟩
  · simp at h
  obtain ⟨t, rfl⟩ := exists_cons_of_mem ha
  rcases t.empty_or_exists_mem with rfl | ⟨⟨b, m⟩, hb⟩
  · exact .inl ⟨a, by simpa using h⟩
  obtain ⟨u, rfl⟩ := exists_cons_of_mem hb
  rcases u.empty_or_exists_mem with rfl | ⟨p, hp⟩
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by
      simp only [map_cons, sum_cons, map_zero, sum_zero] at h
      omega
    exact .inr ⟨a, b, rfl⟩
  · obtain ⟨w, rfl⟩ := exists_cons_of_mem hp
    simp only [map_cons, sum_cons] at h
    omega

/-- Each label separately sees exactly the strings of the blocks carrying that label. -/
theorem filterMap_isobaricTwists [DecidableEq α] (s : Multiset (α × ℕ)) (a : α) :
    ((isobaricTwists s).filterMap fun p => if p.1 = a then some p.2 else none) =
      (s.filterMap fun p => if p.1 = a then some p.2 else none).bind twistString := by
  rw [isobaricTwists_def, filterMap_bind, bind_filterMap]
  apply Multiset.bind_congr
  intro p _
  by_cases h : p.1 = a
  · simp [filterMap_map, Function.comp_def, h]
  · have hn : (twistString p.2).filterMap (fun _ => (none : Option ℤ)) = 0 :=
      eq_zero_of_forall_notMem (by simp)
    simp [filterMap_map, Function.comp_def, h, hn]

/-- The multiplicity drop between successive nonnegative exponents of a fixed label counts
the blocks with that highest exponent. Exponents are doubled, so the step is two. -/
theorem count_isobaricTwists [DecidableEq α] (s : Multiset (α × ℕ)) (a : α) (k : ℕ) :
    (isobaricTwists s).count (a, (k : ℤ)) =
      s.count (a, k) + (isobaricTwists s).count (a, (k : ℤ) + 2) := by
  rw [← count_filterMap_fst_eq_some_snd, ← count_filterMap_fst_eq_some_snd,
    ← count_filterMap_fst_eq_some_snd, filterMap_isobaricTwists, count_bind_twistString]

/-- Ellipticity in terms of the labelled twists (Mok, §2.3). A parameter is multiplicity-free
with every block fixed by duality exactly when multiplicities drop by at most one at fixed
labels and never drop at other labels. Only nonnegative doubled exponents are needed. -/
theorem nodup_and_fixed_iff_count_isobaricTwists [DecidableEq α] (d : α → α)
    (s : Multiset (α × ℕ)) :
    (s.Nodup ∧ ∀ p ∈ s, d p.1 = p.1) ↔
      ∀ (a : α) (k : ℕ), (isobaricTwists s).count (a, (k : ℤ)) ≤
        (if d a = a then 1 else 0) + (isobaricTwists s).count (a, (k : ℤ) + 2) := by
  rw [nodup_iff_count_le_one]
  simp only [count_isobaricTwists, Nat.add_le_add_iff_right]
  constructor
  · rintro ⟨h, hd⟩ a k
    split
    · exact h _
    · rename_i hn
      exact (count_eq_zero.mpr fun hm => hn (hd (a, k) hm)).le
  · intro h
    constructor
    · rintro ⟨a, k⟩
      exact (h a k).trans (by split <;> decide)
    · rintro ⟨a, k⟩ hm
      have hp := (count_pos.mpr hm).trans_le (h a k)
      by_contra hn
      dsimp only at hn
      simp [hn] at hp

/-- Even with repeated blocks, the twists recover all labels and dimensions together. -/
theorem isobaricTwists_injective : Function.Injective (isobaricTwists (α := α)) := by
  classical
  intro s t h
  ext ⟨a, n⟩
  rw [← count_filterMap_fst_eq_some_snd, ← count_filterMap_fst_eq_some_snd]
  congr 1
  apply eq_of_count_bind_twistString_eq
  intro k
  rw [← filterMap_isobaricTwists, ← filterMap_isobaricTwists, h]

/-- Two parameters have the same labelled twists exactly when their blocks agree. -/
@[simp]
theorem isobaricTwists_inj {s t : Multiset (α × ℕ)} :
    isobaricTwists s = isobaricTwists t ↔ s = t :=
  isobaricTwists_injective.eq_iff

/-- Relabelling and negating the twists expands the blocks with the new labels. -/
@[simp]
theorem map_prodMap_neg_isobaricTwists {β : Type*} (d : α → β) (s : Multiset (α × ℕ)) :
    (isobaricTwists s).map (Prod.map d Neg.neg) = isobaricTwists (s.map (Prod.map d id)) := by
  rw [isobaricTwists_def, isobaricTwists_def, map_bind, bind_map]
  apply Multiset.bind_congr
  intro p _
  rw [Prod.map_fst, Prod.map_snd, id_eq]
  conv_rhs => rw [← map_neg_twistString]
  simp only [map_map, Function.comp_def, Prod.map_apply]

/-- Test the classical parity condition directly on labelled twists. Here d is
duality (conjugate duality for unitary groups), ε gives the cuspidal signs at
fixed labels, and δ is the required sign of the dual group. -/
theorem even_count_isobaricTwists_iff [DecidableEq α]
    (s : Multiset (α × ℕ)) (d : α → α) (ε : α → ℤˣ) (δ : ℤˣ) :
    (∀ a, d a = a → ∀ k : ℕ, ε a * (-1) ^ k ≠ δ →
      Even ((isobaricTwists s).count (a, (k : ℤ)))) ↔
    ∀ a, d a = a → ∀ n : ℕ, ε a * (-1) ^ n ≠ δ → Even (s.count (a, n)) := by
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  simp only [← count_filterMap_fst_eq_some_snd, filterMap_isobaricTwists]
  exact even_count_bind_twistString_iff _ _ _

end TauCeti.Langlands
