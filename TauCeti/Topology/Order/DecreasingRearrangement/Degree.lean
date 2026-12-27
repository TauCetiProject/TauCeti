/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Data.Nat.Choose.MonomialDegree
public import TauCeti.Topology.Order.DecreasingRearrangement.Basic

/-!
# Decreasing rearrangement by total degree

`TauCeti.decreasingRearrangement_comp_degree` computes the rearrangement of a nonnegative
antitone function of total degree without choosing an order among monomials of equal degree.
-/

public section

open Finset

namespace TauCeti

variable {J σ : Type*} [Finite J] [Finite σ] [Nonempty J] [Nonempty σ]

/-- Sorting a nonnegative antitone function of total degree across finitely many copies of
the monomials. Plateaus and zero tails are allowed. -/
theorem decreasingRearrangement_comp_degree {f : ℕ → ℝ} (hf : Antitone f)
    (hf₀ : ∀ m, 0 ≤ f m) (k : ℕ) :
    decreasingRearrangement (fun i : J × (σ →₀ ℕ) ↦ f i.2.degree) k =
      f (monomialDegreeAt (Nat.card J) (Nat.card σ) k) := by
  classical
  let := Fintype.ofFinite J
  let := Fintype.ofFinite σ
  let rows (m : ℕ) := (univ : Finset J) ×ˢ
    ((univ : Finset {s : σ →₀ ℕ // s.degree ≤ m}).image Subtype.val)
  have mem (i : J × (σ →₀ ℕ)) (m : ℕ) : i ∈ rows m ↔ i.2.degree ≤ m := by
    simp [rows]
  let D := monomialDegreeAt (Nat.card J) (Nat.card σ) k
  have cutoff (m : ℕ) : D ≤ m ↔ k < (rows m).card := by
    rw [monomialDegreeAt_le_iff Nat.card_pos Nat.card_pos, card_product, card_univ,
      card_image_of_injective _ Subtype.val_injective, card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Finsupp.card_degree_le_eq_choose, Nat.card_eq_fintype_card (α := σ), add_comm m]
  refine le_antisymm ?_ ?_
  · suffices decreasingRearrangement (fun i : J × (σ →₀ ℕ) ↦ f i.2.degree) k ≤ f D from this
    cases hD : D with
    | zero =>
      exact decreasingRearrangement_le_of_card_le (hf₀ _) (s := ∅) (by simp)
        fun i _ ↦ hf (Nat.zero_le _)
    | succ m =>
      have h : (rows m).card ≤ k := not_lt.mp fun hk ↦ by
        have := (cutoff m).mpr hk
        omega
      refine decreasingRearrangement_le_of_card_le (hf₀ _) h fun i hi ↦ hf ?_
      exact Nat.lt_of_not_ge (mt (mem i m).mpr hi)
  · obtain ⟨t, ht, hcard⟩ :=
      exists_subset_card_eq (Nat.succ_le_of_lt ((cutoff D).mp le_rfl))
    exact le_decreasingRearrangement ⟨f 0, by rintro _ ⟨i, rfl⟩; exact hf (Nat.zero_le _)⟩
      hcard fun i hi ↦ hf ((mem i D).mp (ht hi))

end TauCeti
