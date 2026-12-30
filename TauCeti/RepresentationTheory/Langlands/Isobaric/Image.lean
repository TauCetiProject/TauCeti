/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.Isobaric.Twists
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Recognition of labelled isobaric twists

For the strings in Mok, §2.3, (2.3.1), symmetry and decreasing multiplicities
along each nonnegative parity class suffice for reconstruction. Subtracting
the translated upper tail extracts all highest weights at once.
-/

public section

namespace TauCeti.Langlands

open Multiset

variable {α : Type*} [DecidableEq α]

private def tailWeights (t : Multiset (α × ℤ)) (d : ℕ) : Multiset (α × ℕ) :=
  t.filterMap fun p => if (d : ℤ) ≤ p.2 then some (p.1, (p.2 - (d : ℤ)).toNat) else none

private theorem count_tailWeights (t : Multiset (α × ℤ)) (d : ℕ) (a : α) (k : ℕ) :
    (tailWeights t d).count (a, k) = t.count (a, (k : ℤ) + d) := by
  induction t using Multiset.induction_on with
  | empty => simp [tailWeights]
  | cons p t ih =>
    unfold tailWeights at *
    rw [filterMap_cons, count_cons]
    by_cases h : (d : ℤ) ≤ p.2 <;> simp [h, count_cons, Prod.ext_iff] <;> grind

/-- Multiplicities of opposite doubled exponents agree separately at each label. -/
theorem count_isobaricTwists_neg (s : Multiset (α × ℕ)) (a : α) (z : ℤ) :
    (isobaricTwists s).count (a, -z) = (isobaricTwists s).count (a, z) := by
  have h := count_map_eq_count' (Prod.map (id : α → α) (Neg.neg : ℤ → ℤ))
    (isobaricTwists s) (Function.injective_id.prodMap neg_injective) (a, z)
  simpa using h

private theorem eq_of_weight_counts (u t : Multiset (α × ℤ)) (a : α)
    (h : ∀ k : ℕ, u.count (a, (k : ℤ) + 2) = t.count (a, (k : ℤ) + 2) →
      u.count (a, (k : ℤ)) = t.count (a, (k : ℤ))) (k : ℕ) :
    u.count (a, (k : ℤ)) = t.count (a, (k : ℤ)) := by
  let m := (u + t).toFinset.sup fun p => p.2.toNat
  suffices ∀ n : ℕ, m < k + n → u.count (a, (k : ℤ)) = t.count (a, (k : ℤ)) from
    this (m + 1) (by omega)
  intro n
  induction n generalizing k with
  | zero =>
    intro hk
    have hn : (a, (k : ℤ)) ∉ u + t := by
      intro hm
      have := Finset.le_sup (f := fun p : α × ℤ => p.2.toNat) (mem_toFinset.mpr hm)
      change Int.toNat (k : ℤ) ≤ m at this
      omega
    rw [mem_add, not_or] at hn
    rw [count_eq_zero.mpr hn.1, count_eq_zero.mpr hn.2]
  | succ n ih =>
    intro hk
    apply h
    simpa using ih (k + 2) (by omega)

/-- A multiset of labelled doubled exponents comes from Arthur blocks precisely when
multiplicities are symmetric and weakly decreasing outwards in steps of two. -/
theorem mem_range_isobaricTwists_iff (t : Multiset (α × ℤ)) :
    t ∈ Set.range isobaricTwists ↔
      (∀ a z, t.count (a, -z) = t.count (a, z)) ∧
      ∀ a (k : ℕ), t.count (a, (k : ℤ) + 2) ≤ t.count (a, (k : ℤ)) := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨count_isobaricTwists_neg s, fun a k => ?_⟩
    rw [count_isobaricTwists]
    exact Nat.le_add_left _ _
  rintro ⟨hs, hd⟩
  let s := tailWeights t 0 - tailWeights t 2
  have hc (a : α) (k : ℕ) : (isobaricTwists s).count (a, (k : ℤ)) = t.count (a, (k : ℤ)) := by
    refine eq_of_weight_counts _ _ a (fun j hj => ?_) k
    rw [count_isobaricTwists, hj]
    simp only [s, count_sub, count_tailWeights, Nat.cast_zero, add_zero, Nat.cast_ofNat]
    exact Nat.sub_add_cancel (hd a j)
  refine ⟨s, ?_⟩
  ext ⟨a, z⟩
  rcases le_total 0 z with hz | hz
  · simpa [Int.toNat_of_nonneg hz] using hc a z.toNat
  · rw [← count_isobaricTwists_neg, ← hs]
    simpa [Int.toNat_of_nonneg (neg_nonneg.mpr hz)] using hc a (-z).toNat

end TauCeti.Langlands
