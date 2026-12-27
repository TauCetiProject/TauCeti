/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Range
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Order
import TauCeti.Data.Multiset.CountLE

/-!
# Recovering isobaric twist strings

Fix a unitary cuspidal representation. Each occurrence with an Arthur factor of dimension
`n + 1` contributes twists with exponents `n/2 - j` for `0 ≤ j ≤ n`. Doubling the exponents
keeps both parities integral. At a nonnegative weight `k`, every string reaching `k + 2`
also reaches `k`. The excess counts exactly the strings starting at `k`, so even the
nonnegative part of the multiset determines all the dimensions with multiplicity.

See C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
§2.3, (2.3.1) and (2.3.6).
-/

public section

namespace TauCeti.Langlands

open Multiset

/-- Doubled twist exponents for a single block of dimension `n + 1`. -/
def twistString (n : ℕ) : Multiset ℤ :=
  (range (n + 1)).map fun j : ℕ => (n : ℤ) - 2 * j

/-- Write the twists in terms of the index of the isobaric summand. -/
theorem twistString_def (n : ℕ) :
    twistString n = (range (n + 1)).map fun j : ℕ => (n : ℤ) - 2 * j := (rfl)

/-- A block contributes as many twists as its dimension. -/
@[simp] theorem card_twistString (n : ℕ) : (twistString n).card = n + 1 := by
  simp [twistString_def]

/-- A doubled exponent occurs precisely within the endpoints and in their parity class. -/
@[simp] theorem mem_twistString {n : ℕ} {k : ℤ} :
    k ∈ twistString n ↔ -(n : ℤ) ≤ k ∧ k ≤ n ∧ ((n : ℤ) - k) % 2 = 0 := by
  simp only [twistString_def, mem_map, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨((n : ℤ) - k).toNat / 2, by omega, by omega⟩

/-- A single block contributes once at each of its doubled exponents. -/
theorem nodup_twistString (n : ℕ) : (twistString n).Nodup := by
  rw [twistString_def]
  apply Nodup.map _ (nodup_range _)
  intro i j h
  dsimp at h
  omega

/-- At weight `k`, the multiplicity splits into blocks starting there and blocks
already counted two units higher. Block dimensions are recorded minus one. -/
theorem count_bind_twistString (s : Multiset ℕ) (k : ℕ) :
    (s.bind twistString).count (k : ℤ) =
      s.count k + (s.bind twistString).count ((k : ℤ) + 2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    rw [cons_bind, count_add, count_add, count_cons, ih,
      count_eq_of_nodup (nodup_twistString n), count_eq_of_nodup (nodup_twistString n)]
    simp only [mem_twistString]
    split_ifs <;> omega

/-- The nonnegative doubled exponents determine the multiset of block dimensions minus one. -/
theorem eq_of_count_bind_twistString_eq {s t : Multiset ℕ}
    (h : ∀ k : ℕ, (s.bind twistString).count (k : ℤ) = (t.bind twistString).count (k : ℤ)) :
    s = t := by
  ext k
  have hk := h k
  rw [count_bind_twistString, count_bind_twistString,
    show (k : ℤ) + 2 = ↑(k + 2 : ℕ) by omega] at hk
  rw [h (k + 2)] at hk
  exact Nat.add_right_cancel hk

/-- The doubled exponents of a sum of blocks occur in opposite pairs away from zero. -/
@[simp]
theorem count_neg_bind_twistString (s : Multiset ℕ) (k : ℤ) :
    (s.bind twistString).count (-k) = (s.bind twistString).count k := by
  rw [count_bind, count_bind]
  refine congrArg Multiset.sum (map_congr rfl fun n _ => ?_)
  rw [count_eq_of_nodup (nodup_twistString n), count_eq_of_nodup (nodup_twistString n)]
  simp only [mem_twistString]
  split_ifs <;> omega

/-- A multiset of doubled twists for one unitary cuspidal representation comes from
Arthur blocks precisely when it is symmetric and the nonnegative multiplicities decrease
weakly along each parity class. The recovered block dimensions are recorded minus one. -/
theorem exists_bind_twistString_iff (t : Multiset ℤ) :
    (∃ s : Multiset ℕ, s.bind twistString = t) ↔
      (∀ k : ℤ, t.count (-k) = t.count k) ∧
      ∀ k : ℕ, t.count (k + 2 : ℤ) ≤ t.count (k : ℤ) := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨count_neg_bind_twistString s, fun k => ?_⟩
    rw [count_bind_twistString]
    omega
  rintro ⟨hsymm, hmono⟩
  let c (d : ℤ) := Finsupp.comapDomain (fun k : ℕ => (k : ℤ) + d) t.toFinsupp
    (by intro a _ b _ hab; exact Int.ofNat_inj.mp (add_right_cancel hab))
  let s := (c 0 - c 2).toMultiset
  have heq : ∀ k : ℕ, (s.bind twistString).count (k : ℤ) = t.count (k : ℤ) := by
    apply (s.bind twistString).count_eq_of_step (⟨Nat.cast, Nat.cast_injective⟩ : ℕ ↪ ℤ)
    simp only [Function.Embedding.coeFn_mk]
    intro k ih
    have hk := ih (k + 2) (by omega)
    push_cast at hk
    rw [count_bind_twistString, hk]
    simp only [s, Finsupp.count_toMultiset, Finsupp.tsub_apply, c, Finsupp.comapDomain_apply,
      toFinsupp_apply, add_zero]
    exact Nat.sub_add_cancel (hmono k)
  refine ⟨s, ?_⟩
  ext k
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact heq n
  · rw [count_neg_bind_twistString, hsymm, heq]

end TauCeti.Langlands
