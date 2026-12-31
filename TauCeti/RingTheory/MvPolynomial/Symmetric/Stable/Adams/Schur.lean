/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.TwoRow
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.GeneratingSeries
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi

/-!
# The Schur expansion of `ψ₂(hₙ)`

The second Adams operation sends the complete homogeneous symmetric function `hₙ` to the
alternating sum `∑_(a + b = 2 n) (-1)ᵇ h_a h_b`. By the Jacobi--Trudi identity for the shapes
`(2 i + j, j)` with at most two rows, this telescopes to the sum of the `(-1)ʲ s_(2 i + j, j)` over
`i + j = n`.

## Main results

* `TauCeti.SymmetricFunction.adams_two_of_stableHsymm_eq_sum_of_stableSchur`:
  `ψ₂(hₙ) = ∑_(i + j = n) (-1)ʲ s_(2 i + j, j)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
-/

public section

open Finset

namespace TauCeti

namespace SymmetricFunction

variable (R : Type*) [CommRing R]

/-- **`ψ₂(hₙ) = ∑_(i + j = n) (-1)ʲ s_(2 i + j, j)`**: the Schur expansion of the value of the
second Adams operation, `p₂[hₙ]`, at a complete homogeneous symmetric function. -/
theorem adams_two_of_stableHsymm_eq_sum_of_stableSchur (n : ℕ) :
    adams R 2 (DirectSum.of _ n (stableHsymm R n)) =
      ∑ p ∈ antidiagonal n, (-1) ^ p.2 *
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur R (Nat.Partition.twoRow (2 * p.1) p.2)) := by
  -- With `F j = h_(2 n - j) h_j`, the Schur function is `F j - F (j - 1)`, and `F` is symmetric.
  let F (j : ℤ) : SymmetricFunction R := hsymmInt R (2 * n - j) * hsymmInt R j
  have hF (N : ℕ) : ∑ j ∈ range (N + 1), (-1) ^ j * (F j - F (j - 1)) =
      ∑ j ∈ range (N + 1), (-1) ^ j * F j + ∑ j ∈ range N, (-1) ^ j * F j := by
    induction N with
    | zero => simp [F]
    | succ N ih =>
      rw [sum_range_succ, ih, sum_range_succ _ (N + 1), sum_range_succ _ N, Nat.cast_succ,
        add_sub_cancel_right, pow_succ]
      ring
  have hFcomm {i j : ℕ} (hij : i + j = 2 * n) : F i = F j := by
    simp only [F]
    rw [mul_comm]
    congr 2 <;> omega
  have hreflect : ∑ j ∈ range n, (-1) ^ (n + 1 + j) * F ((n + 1 + j : ℕ) : ℤ) =
      ∑ j ∈ range n, (-1) ^ j * F j := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have hadd : n + 1 + (n - 1 - j) + j = 2 * n := by omega
    rw [hFcomm hadd, neg_one_pow_congr (Nat.even_add.mp (hadd ▸ even_two_mul n))]
  have hs (j : ℕ) (hj : j ∈ range (n + 1)) :
      DirectSum.of _ (2 * (n - j) + 2 * j)
        (stableSchur R (Nat.Partition.twoRow (2 * (n - j)) j)) = F j - F (j - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.mp hj)
    simp only [add_tsub_cancel_left, of_stableSchur_twoRow_eq_hsymmInt, F]
    push_cast
    ring_nf
  rw [adams_two_of_stableHsymm, ← Nat.sum_antidiagonal_swap, ← Nat.sum_antidiagonal_swap (n := n),
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap_prod_mk]
  rw [sum_congr rfl fun j hj => congrArg ((-1) ^ j * ·) (hs j hj), hF, ← hreflect,
    ← sum_range_add, show n + 1 + n = (2 * n).succ by omega]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range_succ_iff.mp hj
  simp only [F, ← hsymmInt_natCast, Nat.cast_sub hj, Nat.cast_mul, Nat.cast_ofNat]

end SymmetricFunction

end TauCeti
