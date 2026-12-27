/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import TauCeti.RepresentationTheory.Langlands.TwistString.Basic

/-!
# Recognizing isobaric twist multisets

For one cuspidal label, symmetry and decreasing multiplicities along the two nonnegative
parity classes characterize the possible doubled exponents in Mok, §2.3, (2.3.1).
The successive differences give the multiplicities of the blocks, without running the
greedy algorithm.
-/

public section

namespace TauCeti.Langlands

open Multiset

/-- Reflection preserves multiplicities in a union of twist strings. -/
theorem count_neg_bind_twistString (s : Multiset ℕ) (k : ℤ) :
    (s.bind twistString).count (-k) = (s.bind twistString).count k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    rw [cons_bind, count_add, count_add, ih]
    simpa using count_map_eq_count' Neg.neg (twistString n) neg_injective k

private theorem exists_tail_counts (t : Multiset ℤ) (d : ℤ) :
    ∃ u : Multiset ℕ, ∀ k : ℕ, u.count k = t.count ((k : ℤ) + d) := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons z t ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases h : d ≤ z
    · refine ⟨(z - d).toNat ::ₘ u, fun k => ?_⟩
      rw [count_cons, count_cons, hu]
      split_ifs <;> omega
    · refine ⟨u, fun k => ?_⟩
      rw [count_cons, hu]
      split <;> omega

private theorem bind_twistString_eq_of_counts {s : Multiset ℕ} {t : Multiset ℤ}
    (hs : ∀ k : ℤ, t.count (-k) = t.count k)
    (hd : ∀ k : ℕ, t.count (k : ℤ) = s.count k + t.count ((k : ℤ) + 2)) :
    s.bind twistString = t := by
  have pos : ∀ k : ℕ, (s.bind twistString).count (k : ℤ) = t.count (k : ℤ) := by
    let bad := ((s.bind twistString + t).toFinset).filter fun z =>
      (s.bind twistString).count z ≠ t.count z
    have mem (z : ℤ) (hz : (s.bind twistString).count z ≠ t.count z) : z ∈ bad := by
      refine Finset.mem_filter.mpr ⟨mem_toFinset.mpr ?_, hz⟩
      rw [← count_pos, count_add]
      omega
    intro k
    by_contra hk
    have hn : bad.Nonempty := ⟨_, mem _ hk⟩
    let m := bad.max' hn
    have hm : (s.bind twistString).count m ≠ t.count m :=
      (Finset.mem_filter.mp (bad.max'_mem hn)).2
    have hkm : (k : ℤ) ≤ m := Finset.le_max' _ _ (mem _ hk)
    have he : (s.bind twistString).count (m + 2) = t.count (m + 2) := by
      by_contra h
      have : m + 2 ≤ m := Finset.le_max' _ _ (mem _ h)
      omega
    have eq := count_bind_twistString s m.toNat
    have ht := hd m.toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ m)] at eq ht
    exact hm (eq.trans (by rw [he, ← ht]))
  ext z
  rcases le_total 0 z with h | h
  · simpa [Int.toNat_of_nonneg h] using pos z.toNat
  · rw [← count_neg_bind_twistString, ← hs]
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -z)] using pos (-z).toNat

/-- A multiset of doubled exponents decomposes into twist strings exactly when it is
symmetric and its multiplicities decrease weakly in steps of two away from zero. -/
theorem exists_bind_twistString_iff (t : Multiset ℤ) :
    (∃ s : Multiset ℕ, s.bind twistString = t) ↔
      (∀ k : ℤ, t.count (-k) = t.count (k : ℤ)) ∧
      ∀ k : ℕ, t.count ((k : ℤ) + 2) ≤ t.count (k : ℤ) := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨count_neg_bind_twistString s, fun k => ?_⟩
    rw [count_bind_twistString]
    exact Nat.le_add_left _ _
  · rintro ⟨hs, hd⟩
    obtain ⟨u, hu⟩ := exists_tail_counts t 0
    obtain ⟨v, hv⟩ := exists_tail_counts t 2
    refine ⟨u - v, bind_twistString_eq_of_counts hs fun k => ?_⟩
    rw [count_sub, hu, hv, add_zero, Nat.sub_add_cancel (hd k)]

end TauCeti.Langlands
