/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# An injective difference operator on finite sequences

The backward shift minus multiplication by a regular scalar is injective
on finite sequences. Truncated geometric sequences have defects supported
at their last coordinate, divisible by increasing powers of the scalar.
-/

public section

noncomputable section

namespace Finsupp

variable {R : Type*} [CommRing R] (x : R)

/-- The shift `e₀ ↦ 0`, `eₙ₊₁ ↦ eₙ`, minus multiplication by `x`. -/
def shiftSub : Module.End R (ℕ →₀ R) :=
  lcomapDomain Nat.succ Nat.succ_injective - x • LinearMap.id

@[simp]
lemma shiftSub_apply (a : ℕ →₀ R) (i : ℕ) :
    shiftSub x a i = a (i + 1) - x * a i :=
  (rfl)

lemma shiftSub_injective (hx : IsLeftRegular x) : Function.Injective (shiftSub x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra h
  have hs : a.support.Nonempty := support_nonempty_iff.mpr h
  let i := a.support.max' hs
  have hi : i ∈ a.support := Finset.max'_mem _ _
  have hj : a (i + 1) = 0 := notMem_support_iff.mp fun hj ↦
    Nat.not_succ_le_self i (Finset.le_max' _ _ hj)
  have he := DFunLike.congr_fun ha i
  rw [shiftSub_apply, hj, zero_apply, sub_eq_zero] at he
  exact mem_support_iff.mp hi (hx (he.symm.trans (mul_zero x).symm))

/-- The first `n` terms of the geometric sequence. -/
def geometricTrunc (n : ℕ) : ℕ →₀ R :=
  onFinset (Finset.range n) (fun i ↦ if i < n then x ^ i else 0)
    (fun i h ↦ Finset.mem_range.mpr (by by_contra hn; exact h (ite_eq_right hn)))

@[simp]
lemma geometricTrunc_apply (n i : ℕ) :
    geometricTrunc x n i = if i < n then x ^ i else 0 :=
  (rfl)

/-- The only defect of the truncated sequence occurs at its last coordinate. -/
lemma shiftSub_geometricTrunc (n : ℕ) :
    shiftSub x (geometricTrunc x (n + 1)) = single n (-(x ^ (n + 1))) := by
  ext i
  rw [shiftSub_apply, geometricTrunc_apply, geometricTrunc_apply, single_apply]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      pow_succ', sub_self]
  · simp [pow_succ']
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      mul_zero, sub_zero]

end Finsupp
