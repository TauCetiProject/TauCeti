/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import TauCeti.RepresentationTheory.Langlands.TwistString

/-!
# Greedy recovery of Arthur blocks

For a fixed cuspidal representation, the largest doubled exponent must be the top
of a whole twist string. Remove one copy of that string and repeat. This gives a
decidable reconstruction procedure even when several blocks have the same dimension.

See C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
§2.3, (2.3.6).
-/

public section

namespace TauCeti.Langlands

open Multiset

/-- Recover the block dimensions minus one, or return `none` if the doubled exponents
cannot be partitioned into twist strings. -/
def recoverTwistStrings (t : Multiset ℤ) : Option (Multiset ℕ) :=
  if h : t = 0 then some 0 else
    let n := (t.toFinset.max' (toFinset_nonempty.mpr h)).toNat
    if _hs : twistString n ≤ t then
      (recoverTwistStrings (t - twistString n)).map (n ::ₘ ·)
    else none
termination_by t.card
decreasing_by
  rw [card_sub _hs, card_twistString]
  have := card_le_card _hs
  rw [card_twistString] at this
  omega

/-- The greedy procedure recovers all blocks, including repeated dimensions. -/
@[simp] theorem recoverTwistStrings_bind_twistString (s : Multiset ℕ) :
    recoverTwistStrings (s.bind twistString) = some s := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    rw [recoverTwistStrings]
    split
    next h =>
      have : s = 0 := eq_of_count_bind_twistString_eq fun k => by simp [h]
      simp [this]
    next h =>
      let k := (s.bind twistString).toFinset.max' (toFinset_nonempty.mpr h)
      have hk : k ∈ s.bind twistString := mem_toFinset.mp (Finset.max'_mem _ _)
      obtain ⟨n, hn, hkn⟩ := mem_bind.mp hk
      have htop : (n : ℤ) ∈ s.bind twistString :=
        mem_bind.mpr ⟨n, hn, by simp⟩
      have hle : (n : ℤ) ≤ k := Finset.le_max' _ _ (mem_toFinset.mpr htop)
      have he : k.toNat = n := by
        have := (mem_twistString.mp hkn).2.1
        omega
      change (if _ : twistString k.toNat ≤ _ then _ else _) = _
      rw [he]
      obtain ⟨r, rfl⟩ := exists_cons_of_mem hn
      rw [cons_bind, dite_eq_left (Multiset.le_add_right _ _), add_comm,
        Multiset.add_sub_cancel_right, ih r (lt_cons_self _ _)]
      rfl

/-- The greedy algorithm succeeds precisely on the twist multiset of the returned blocks. -/
theorem recoverTwistStrings_eq_some_iff {t : Multiset ℤ} {s : Multiset ℕ} :
    recoverTwistStrings t = some s ↔ s.bind twistString = t := by
  refine ⟨?_, fun h => h ▸ recoverTwistStrings_bind_twistString s⟩
  intro h
  induction t using recoverTwistStrings.induct generalizing s with
  | case1 =>
    simp [recoverTwistStrings] at h
    simp [h.symm]
  | case2 t ht n hs ih =>
    rw [recoverTwistStrings, dite_eq_right ht, dite_eq_left hs, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    rw [cons_bind, ih hr, add_comm, Multiset.sub_add_cancel hs]
  | case3 t ht n hs =>
    rw [recoverTwistStrings, dite_eq_right ht, dite_eq_right hs] at h
    contradiction

end TauCeti.Langlands
