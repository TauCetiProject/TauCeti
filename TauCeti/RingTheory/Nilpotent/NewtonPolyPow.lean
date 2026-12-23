/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Nilpotent.BinomialPow

/-!
# Newton polynomials for powers of a unipotent element

When `(a - 1) ^ d = 0`, each additive coordinate of `a ^ n` is a polynomial
in `n` of degree at most `d - 1`. The coefficients in the Newton basis are
the corresponding coordinates of the powers of `a - 1`.
-/

public section

open Polynomial

namespace TauCeti

variable {A K : Type*} [Ring A] [Field K] {d : ℕ}

/-- The Newton polynomial for an additive coordinate of the powers of `a`. -/
noncomputable def newtonPolyPow (d : ℕ) (a : A) (f : A →+ K) : K[X] :=
  ∑ k ∈ Finset.range d, C (f ((a - 1) ^ k) / k.factorial) * descPochhammer K k

/-- The term of order `k` uses the coordinate of `(a - 1) ^ k`. -/
theorem newtonPolyPow_def (d : ℕ) (a : A) (f : A →+ K) :
    newtonPolyPow d a f =
      ∑ k ∈ Finset.range d, C (f ((a - 1) ^ k) / k.factorial) * descPochhammer K k :=
  (rfl)

/-- The natural degree is less than the truncation order when the order is positive. -/
theorem natDegree_newtonPolyPow_le (d : ℕ) (a : A) (f : A →+ K) :
    (newtonPolyPow d a f).natDegree ≤ d - 1 := by
  rw [newtonPolyPow_def]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)

/-- If `(a - 1) ^ d = 0`, the polynomial of order `d` gives the coordinate
of `a ^ n` at each natural number `n`. -/
@[simp]
theorem eval_newtonPolyPow_natCast [CharZero K] {a : A} (ha : (a - 1) ^ d = 0)
    (f : A →+ K) (n : ℕ) : (newtonPolyPow d a f).eval (n : K) = f (a ^ n) := by
  have hu : IsNilpotent (a - 1) := ⟨d, ha⟩
  rw [newtonPolyPow_def, eval_finsetSum, ← binomialPow_natCast (R := ℤ) hu,
    binomialPow_eq_sum ha, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Ring.choose_natCast, natCast_zsmul, map_nsmul]
  simp [nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div, div_mul_comm]

end TauCeti
