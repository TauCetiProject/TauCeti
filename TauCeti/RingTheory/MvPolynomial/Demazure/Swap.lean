/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Three-variable identities between transpositions and divided differences

For distinct indices `i`, `j`, `k`, write `s` and `t` for the renamings of variables along the
transpositions of `i, j` and of `j, k`, and `∂` and `δ` for the divided differences of the same
two ordered pairs. Besides the braid relations `s t s = t s t` and `∂ δ ∂ = δ ∂ δ`, these four
operators satisfy mixed identities, recorded here:

* `s t ∂ = δ s t` and `t s δ = ∂ t s`
  (`TauCeti.rename_swap_rename_swap_demazure`, `TauCeti.rename_swap_rename_swap_demazure'`);
* `s δ s = t ∂ t` (`TauCeti.rename_swap_demazure_rename_swap_braid`);
* `δ s δ = s δ ∂ + ∂ δ s` and `∂ t ∂ = t ∂ δ + δ ∂ t`
  (`TauCeti.demazure_rename_swap_demazure`, `TauCeti.demazure_rename_swap_demazure'`).

Expanding both sides, these are exactly the identities which make the operators `s ⊗ a + ∂ ⊗ 1` and
`t ⊗ b + δ ⊗ 1` satisfy the braid relation whenever `a` and `b` are involutions in a group with
`a b a = b a b`.
-/

public section

namespace TauCeti

open MvPolynomial

variable {σ R : Type*} [CommRing R] [DecidableEq σ] {i j k : σ}

/-- Renaming along a transposition subtracts a multiple of the divided difference. -/
theorem rename_swap_eq_sub (h : i ≠ j) (f : MvPolynomial σ R) :
    rename (Equiv.swap i j) f = f - (X i - X j) * demazure R h f := by
  rw [X_sub_X_mul_demazure, sub_sub_cancel]

/-- Two successive transpositions carry the divided difference of the first pair to that of the
second pair. -/
theorem rename_swap_rename_swap_demazure (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (f : MvPolynomial σ R) :
    rename (Equiv.swap i j) (rename (Equiv.swap j k) (demazure R hij f)) =
      demazure R hjk (rename (Equiv.swap i j) (rename (Equiv.swap j k) f)) := by
  rw [rename_demazure hij (Equiv.swap j k).injective, rename_demazure _ (Equiv.swap i j).injective]
  congr 2 <;> simp [Equiv.swap_apply_of_ne_of_ne, hij, hik, hik.symm, hjk.symm]

/-- Two successive transpositions carry the divided difference of the second pair to that of the
first pair. -/
theorem rename_swap_rename_swap_demazure' (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (f : MvPolynomial σ R) :
    rename (Equiv.swap j k) (rename (Equiv.swap i j) (demazure R hjk f)) =
      demazure R hij (rename (Equiv.swap j k) (rename (Equiv.swap i j) f)) := by
  rw [rename_demazure hjk (Equiv.swap i j).injective, rename_demazure _ (Equiv.swap j k).injective]
  congr 2 <;> simp [Equiv.swap_apply_of_ne_of_ne, hij, hik, hik.symm, hjk.symm]

/-- Conjugating the divided difference of either pair by the transposition of the other pair gives
the same operator, the divided difference of the outer two variables. -/
theorem rename_swap_demazure_rename_swap_braid (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (f : MvPolynomial σ R) :
    rename (Equiv.swap i j) (demazure R hjk (rename (Equiv.swap i j) f)) =
      rename (Equiv.swap j k) (demazure R hij (rename (Equiv.swap j k) f)) := by
  rw [rename_demazure hjk (Equiv.swap i j).injective,
    rename_demazure hij (Equiv.swap j k).injective,
    rename_leftInverse (Equiv.swap_apply_self i j), rename_leftInverse (Equiv.swap_apply_self j k)]
  congr 2 <;> simp [Equiv.swap_apply_of_ne_of_ne, hij, hik, hik.symm, hjk.symm]

/-- The divided difference of `j, k` on both sides of the transposition of `i, j`. -/
theorem demazure_rename_swap_demazure (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (f : MvPolynomial σ R) :
    demazure R hjk (rename (Equiv.swap i j) (demazure R hjk f)) =
      rename (Equiv.swap i j) (demazure R hjk (demazure R hij f)) +
        demazure R hij (demazure R hjk (rename (Equiv.swap i j) f)) := by
  have hb := LinearMap.congr_fun (demazure_braid (R := R) hij hjk hik) f
  simp only [mul_apply_eq_comp] at hb
  simp only [rename_swap_eq_sub hij, map_sub, demazure_mul, demazure_X_left, demazure_demazure,
    demazure_X_of_ne hjk hij hik, demazure_X_of_ne hij hik.symm hjk.symm, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij hik, demazure_one, map_add, map_zero]
  linear_combination (X i - X k) * hb

/-- The divided difference of `i, j` on both sides of the transposition of `j, k`. -/
theorem demazure_rename_swap_demazure' (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (f : MvPolynomial σ R) :
    demazure R hij (rename (Equiv.swap j k) (demazure R hij f)) =
      rename (Equiv.swap j k) (demazure R hij (demazure R hjk f)) +
        demazure R hjk (demazure R hij (rename (Equiv.swap j k) f)) := by
  have h := demazure_rename_swap_demazure (R := R) hjk.symm hij.symm hik.symm f
  simpa [demazure_reverse hij, demazure_reverse hjk, Equiv.swap_comm k j] using h

end TauCeti
