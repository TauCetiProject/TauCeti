/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Range
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule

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

/-- The doubled twist multiset underlies the discrete series block of the same dimension. -/
theorem twistString_eq_doubledBlock_val (n : ℕ) :
    twistString n = (DiscreteSeries.doubledBlock (n + 1)).val := by
  rw [twistString_def, DiscreteSeries.doubledBlock_def, Finset.image_val_of_injOn]
  · simp [Finset.range_val]
  · intro i _ j _ h
    dsimp at h
    omega

/-- The doubled exponents of one block are symmetric about zero. -/
@[simp]
theorem map_neg_twistString (n : ℕ) : (twistString n).map Neg.neg = twistString n := by
  rw [twistString_eq_doubledBlock_val, ← Finset.image_val_of_injOn neg_injective.injOn,
    DiscreteSeries.image_neg_doubledBlock]

/-- The multiples `c * r ^ (n - 2 * j)`, scaled by `r ^ n`, are the multiples `c * (r ^ 2) ^ i` for
`0 ≤ i ≤ n`. -/
theorem map_pow_mul_mul_zpow_twistString {G₀ : Type*} [CommGroupWithZero G₀] {r : G₀} (hr : r ≠ 0)
    (c : G₀) (n : ℕ) :
    (twistString n).map (fun k ↦ r ^ n * (c * r ^ k)) =
      (range (n + 1)).map fun i ↦ c * (r ^ 2) ^ i := by
  rw [← map_neg_twistString, twistString_def, map_map, map_map]
  refine map_congr rfl fun j _ ↦ ?_
  have he : (n : ℤ) + -(n - 2 * j) = (2 * j : ℕ) := by omega
  rw [Function.comp_apply, Function.comp_apply, mul_left_comm, ← zpow_natCast, ← zpow_add₀ hr, he,
    zpow_natCast, pow_mul]

/-- The doubled exponents of a complete isobaric string balance. -/
@[simp] theorem sum_twistString (n : ℕ) : (twistString n).sum = 0 := by
  have h := congrArg Multiset.sum (map_neg_twistString n)
  rw [sum_map_neg'] at h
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

end TauCeti.Langlands
