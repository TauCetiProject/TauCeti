/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.BigOperators.Finset.Interleave

/-!
# Sums over centered blocks

Consecutive block sizes at the same center interleave. The corresponding sum inequality
controls the change in the number of entries above a threshold when a block gains one entry.
-/

public section

open Finset

namespace TauCeti.DiscreteSeries

/-- Enumerate the entries of a centered block from largest to smallest in a finite sum. -/
theorem sum_centeredBlock_eq_sum_range {G : Type*} [AddCommMonoid G]
    (f : ℤ → G) (c : ℤ) (n : ℕ) :
    ∑ y ∈ centeredBlock c n, f y = ∑ i ∈ range n, f (2 * c + ((n : ℤ) - 1 - 2 * i)) := by
  rw [centeredBlock_def, sum_image (fun _ _ _ _ h ↦ add_left_cancel h), doubledBlock_def,
    sum_image (by intro a _ b _ h; simp only at h; omega)]

/-- For a monotone weight, increasing the size of a centered block by one increases the sum
by an amount bounded by the weight at the two endpoints of the longer block. -/
theorem sum_centeredBlock_succ_sub_sum_centeredBlock_mem_Icc {G : Type*} [AddCommGroup G]
    [PartialOrder G] [IsOrderedAddMonoid G] {f : ℤ → G} (hf : Monotone f) (c : ℤ) (n : ℕ) :
    (∑ y ∈ centeredBlock c (n + 1), f y) - ∑ y ∈ centeredBlock c n, f y ∈
      Set.Icc (f (2 * c - n)) (f (2 * c + n)) := by
  simp only [sum_centeredBlock_eq_sum_range, Nat.cast_succ, add_sub_cancel_right]
  have h := sum_range_succ_sub_sum_range_mem_Icc (n := n)
    (a := fun i ↦ f (2 * c + ((n : ℤ) - 2 * i)))
    (b := fun i ↦ f (2 * c + ((n : ℤ) - 1 - 2 * i)))
    (fun i _ ↦ hf (by omega)) (fun i _ ↦ hf (by omega))
  have he : 2 * c + ((n : ℤ) - 2 * n) = 2 * c - n := by omega
  simpa only [he, Nat.cast_zero, mul_zero, sub_zero] using h

end TauCeti.DiscreteSeries
