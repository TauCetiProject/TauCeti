/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Group.Units.Basic

/-!
# Clearing powers of a normalizing denominator

In the subring obtained by adjoining the inverse of an ambient unit `z`, every element has
a right denominator that is a power of `z`, provided `z` belongs to the original subring
and coefficients can be moved to its right.
-/

public section

namespace Subring

variable {A : Type*} [Ring A]

/-- Inverting a unit `z` of the ambient ring gives precisely the elements whose right
denominators can be cleared by a power of `z`, if `z ∈ S` and `S z ⊆ z S`. -/
theorem mem_closure_insert_inv_iff (S : Subring A) {z : Aˣ} (hz : (z : A) ∈ S)
    (hn : ∀ a ∈ S, ∃ b ∈ S, a * (z : A) = z * b) {f : A} :
    f ∈ closure (insert (↑z⁻¹ : A) (S : Set A)) ↔ ∃ n : ℕ, f * (z : A) ^ n ∈ S := by
  have move (n : ℕ) {a : A} (ha : a ∈ S) :
      ∃ b ∈ S, a * (z : A) ^ n = (z : A) ^ n * b := by
    induction n with
    | zero => exact ⟨a, ha, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb, hab⟩ := ih
      obtain ⟨c, hc, hbc⟩ := hn b hb
      exact ⟨c, hc, by rw [pow_succ, ← mul_assoc, hab, mul_assoc, hbc, ← mul_assoc]⟩
  constructor
  · intro hf
    induction hf using closure_induction with
    | mem a ha =>
      rcases ha with rfl | ha
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simpa using ha⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn'⟩ := hb
      have hsum : (a + b) * (z : A) ^ (m + n) =
          (a * (z : A) ^ m) * (z : A) ^ n + (b * (z : A) ^ n) * (z : A) ^ m := by
        rw [add_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add, Nat.add_comm n m]
      exact ⟨m + n, hsum ▸
        S.add_mem (S.mul_mem hm (S.pow_mem hz n)) (S.mul_mem hn' (S.pow_mem hz m))⟩
    | neg a _ ha =>
      obtain ⟨n, hn'⟩ := ha
      exact ⟨n, by simpa only [neg_mul] using S.neg_mem hn'⟩
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn'⟩ := hb
      obtain ⟨c, hc, he⟩ := move m hn'
      refine ⟨n + m, ?_⟩
      rw [pow_add, mul_assoc a b, ← mul_assoc b, he, ← mul_assoc]
      exact S.mul_mem hm hc
  · rintro ⟨n, hn'⟩
    have h := (closure (insert (↑z⁻¹ : A) (S : Set A))).mul_mem
      (subset_closure (Set.mem_insert_of_mem _ hn'))
      (pow_mem (subset_closure (Set.mem_insert _ _)) n)
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow,
      Units.mul_inv_cancel_right] at h
    exact h

end Subring
