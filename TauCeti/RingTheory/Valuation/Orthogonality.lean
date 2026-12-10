/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic

/-!
# Orthogonality for valuations

A finite sum of elements with pairwise distinct finite additive valuations has valuation equal to
the least valuation of its terms. Terms of infinite valuation, such as zero terms, cause no
exception, so the same formula also covers a family all of whose terms have infinite valuation.
Dually, for a (multiplicative) valuation, a finite sum whose terms of nonzero valuation have
pairwise distinct valuations has valuation equal to the largest valuation of its terms.

This is the elementary nonarchimedean orthogonality principle used, for the additive valuation of
a discrete valuation ring, for power bases whose terms have valuations in distinct congruence
classes.
-/

public section

namespace AddValuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀] (v : AddValuation R Γ₀)

/-- The additive valuation of a finite sum of terms with pairwise distinct finite valuations is the
infimum of their valuations. -/
theorem map_sum_eq_inf_of_ne {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (f i) ≠ ⊤ → v (f j) ≠ ⊤ → v (f i) ≠ v (f j)) :
    v (∑ i ∈ s, f i) = s.inf fun i ↦ v (f i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨j, hj, hjmin⟩ := s.exists_min_image (fun i ↦ v (f i)) hs
  rw [le_antisymm (Finset.inf_le hj) (Finset.le_inf hjmin)]
  rcases eq_or_ne (v (f j)) ⊤ with htop | htop
  · rw [htop, ← top_le_iff, ← htop]
    exact v.map_le_sum hjmin
  rw [← Finset.add_sum_erase s f hj]
  refine v.map_add_eq_of_lt_left (v.map_lt_sum htop fun i hi ↦ ?_)
  obtain ⟨hij, his⟩ := Finset.mem_erase.mp hi
  exact lt_of_le_of_ne (hjmin i his) fun heq ↦ h i his j hj hij (heq ▸ htop) htop heq.symm

end AddValuation

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

/-- The valuation of a finite sum of terms with pairwise distinct nonzero valuations is the
supremum of their valuations. -/
theorem map_sum_eq_sup_of_ne {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (f i) ≠ 0 → v (f j) ≠ 0 → v (f i) ≠ v (f j)) :
    v (∑ i ∈ s, f i) = s.sup fun i ↦ v (f i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [bot_eq_zero]
  obtain ⟨j, hj, hjmax⟩ := s.exists_max_image (fun i ↦ v (f i)) hs
  rw [le_antisymm (Finset.sup_le hjmax) (Finset.le_sup (f := fun i ↦ v (f i)) hj)]
  rcases eq_or_ne (v (f j)) 0 with h0 | h0
  · rw [h0, ← nonpos_iff_eq_zero, ← h0]
    exact v.map_sum_le hjmax
  rw [← Finset.add_sum_erase s f hj]
  refine v.map_add_eq_of_lt_left (v.map_sum_lt h0 fun i hi ↦ ?_)
  obtain ⟨hij, his⟩ := Finset.mem_erase.mp hi
  exact lt_of_le_of_ne (hjmax i his) fun heq ↦ h i his j hj hij (heq ▸ h0) h0 heq

end Valuation
