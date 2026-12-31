/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.TwoRow
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Schur
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Map
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Omega

/-!
# The plethysms `h₂[hₙ]`, `e₂[hₙ]`, `h₂[eₙ]` and `e₂[eₙ]`

A plethysm whose outer function has degree two splits a square: `h₂[g] + e₂[g] = g²` and
`h₂[g] - e₂[g] = p₂[g]`, for `g` in any algebra with a pre-λ structure. Over `ℤ`, where `2` can be
cancelled, these two identities determine `h₂[g]` and `e₂[g]`. When `g` is a complete homogeneous
or an elementary symmetric function, the resulting Schur expansions are multiplicity free:

* `h₂[hₙ] = ∑ s_(2 i + j, j)` over `i + j = n` with `j` even, and `e₂[hₙ]` is the same sum over
  `j` odd;
* `h₂[eₙ] = ∑ s_(2 i + j, j)ᵗ` over `i + j = n` with `i` even, and `e₂[eₙ]` is the same sum over
  `i` odd.

Over the complex numbers the first line is the decomposition of the symmetric and the exterior
square of a symmetric power `Symⁿ V`, and the second that of the squares of an exterior power
`⋀ⁿ V`.

The square `hₙ²` is the sum of all the `s_(2 i + j, j)`, by the Jacobi--Trudi identity, and the same
telescoping with signs, applied to `ψ₂(hₙ) = ∑_(a + b = 2 n) (-1)ᵇ h_a h_b`, shows that `p₂[hₙ]` is
the sum of the `(-1)ʲ s_(2 i + j, j)`. The involution `ω` turns the expansions for `hₙ` into those
for `eₙ`; it exchanges `h₂` and `e₂` when `n` is odd.

The plethysm is taken for the λ-operations `TauCeti.PreLambdaStructure.symmetricFunction` on the
symmetric functions over any commutative ring `A` with a pre-λ structure in which `1` is a line
element, for instance over `ℤ` with its binomial structure. The expansions are proved over `ℤ` and
transferred to `A` by `TauCeti.SymmetricFunction.map_plethysm_intCast`, since over a ring with
2-torsion the sum and the difference do not determine the two summands.

## Main results

* `TauCeti.SymmetricFunction.plethysm_stableHsymm_of_stableHsymm_two`,
  `TauCeti.SymmetricFunction.plethysm_stableHsymm_of_stableEsymm_two`: the Schur expansions of
  `h₂[hₙ]` and `e₂[hₙ]`.
* `TauCeti.SymmetricFunction.plethysm_stableEsymm_of_stableHsymm_two`,
  `TauCeti.SymmetricFunction.plethysm_stableEsymm_of_stableEsymm_two`: the Schur expansions of
  `h₂[eₙ]` and `e₂[eₙ]`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
-/

public section

open Finset

namespace TauCeti

namespace SymmetricFunction

open PreLambdaStructure

/-! ### The Schur expansions -/

section Schur

/-- `h₂[hₙ]` over `ℤ`: twice it is `hₙ² + ψ₂(hₙ)`. -/
private theorem plethysm_stableHsymm_of_stableHsymm_two_int (n : ℕ) :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (DirectSum.of _ n (stableHsymm ℤ n))
        (DirectSum.of _ 2 (stableHsymm ℤ 2)) =
      ∑ p ∈ antidiagonal n with Even p.2,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur ℤ (Nat.Partition.twoRow (2 * p.1) p.2)) := by
  have hadd := plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two ℤ
    (Λ := symmetricFunction (binomial ℤ)) (DirectSum.of _ n (stableHsymm ℤ n))
  have hsub := plethysm_of_stableHsymm_two_sub_plethysm_of_stableEsymm_two ℤ
    (Λ := symmetricFunction (binomial ℤ)) (DirectSum.of _ n (stableHsymm ℤ n))
  rw [symmetricFunction_binomial_adams_apply, adams_two_of_stableHsymm_eq_sum_of_stableSchur]
    at hsub
  rw [of_stableHsymm_sq_eq_sum_of_stableSchur] at hadd
  refine nsmul_right_injective two_ne_zero ?_
  dsimp only
  rw [sum_filter, smul_sum]
  trans ∑ p ∈ antidiagonal n, (1 + (-1) ^ p.2) *
    DirectSum.of _ (2 * p.1 + 2 * p.2) (stableSchur ℤ (Nat.Partition.twoRow (2 * p.1) p.2))
  · simp only [add_mul, one_mul, sum_add_distrib]
    rw [← hadd, ← hsub]
    ring
  · refine sum_congr rfl fun p _ => ?_
    rcases Nat.even_or_odd p.2 with hp | hp
    · simp [hp, hp.neg_one_pow, two_mul, one_add_one_eq_two]
    · simp [hp.neg_one_pow, Nat.not_even_iff_odd.mpr hp]

/-- `e₂[hₙ]` over `ℤ`: it is `hₙ² - h₂[hₙ]`. -/
private theorem plethysm_stableHsymm_of_stableEsymm_two_int (n : ℕ) :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (DirectSum.of _ n (stableHsymm ℤ n))
        (DirectSum.of _ 2 (stableEsymm ℤ 2)) =
      ∑ p ∈ antidiagonal n with Odd p.2,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur ℤ (Nat.Partition.twoRow (2 * p.1) p.2)) := by
  have hadd := plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two ℤ
    (Λ := symmetricFunction (binomial ℤ)) (DirectSum.of _ n (stableHsymm ℤ n))
  rw [of_stableHsymm_sq_eq_sum_of_stableSchur, plethysm_stableHsymm_of_stableHsymm_two_int,
    ← sum_filter_add_sum_filter_not (antidiagonal n) (Even ·.2)] at hadd
  simpa only [Nat.not_even_iff_odd] using add_left_cancel hadd

/-- `h₂[eₙ]` over `ℤ`: it is `ω(h₂[hₙ])` for even `n`, and `ω(e₂[hₙ])` for odd `n`. -/
private theorem plethysm_stableEsymm_of_stableHsymm_two_int (n : ℕ) :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (DirectSum.of _ n (stableEsymm ℤ n))
        (DirectSum.of _ 2 (stableHsymm ℤ 2)) =
      ∑ p ∈ antidiagonal n with Even p.1,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur ℤ (Nat.Partition.twoRow (2 * p.1) p.2).conjugate) := by
  rcases Nat.even_or_odd n with hn | hn
  · have h := omega_plethysm_of_even hn (stableHsymm ℤ n) (DirectSum.of _ 2 (stableHsymm ℤ 2))
    rw [omega_of_stableHsymm, plethysm_stableHsymm_of_stableHsymm_two_int,
      map_sum] at h
    simp only [omega_of_stableSchur] at h
    rw [← h]
    refine sum_congr (filter_congr fun p hp => ?_) fun _ _ => rfl
    rw [← mem_antidiagonal.mp hp] at hn
    exact (Nat.even_add.mp hn).symm
  · have h := omega_plethysm_of_odd hn (stableHsymm ℤ n) (DirectSum.of _ 2 (stableEsymm ℤ 2))
    rw [omega_of_stableHsymm, omega_of_stableEsymm, plethysm_stableHsymm_of_stableEsymm_two_int,
      map_sum] at h
    simp only [omega_of_stableSchur] at h
    rw [← h]
    refine sum_congr (filter_congr fun p hp => ?_) fun _ _ => rfl
    rw [← mem_antidiagonal.mp hp] at hn
    exact Nat.odd_add'.mp hn

/-- `e₂[eₙ]` over `ℤ`: it is `ω(e₂[hₙ])` for even `n`, and `ω(h₂[hₙ])` for odd `n`. -/
private theorem plethysm_stableEsymm_of_stableEsymm_two_int (n : ℕ) :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (DirectSum.of _ n (stableEsymm ℤ n))
        (DirectSum.of _ 2 (stableEsymm ℤ 2)) =
      ∑ p ∈ antidiagonal n with Odd p.1,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur ℤ (Nat.Partition.twoRow (2 * p.1) p.2).conjugate) := by
  have hadd := plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two ℤ
    (Λ := symmetricFunction (binomial ℤ)) (DirectSum.of _ n (stableEsymm ℤ n))
  rw [of_stableEsymm_sq_eq_sum_of_stableSchur, plethysm_stableEsymm_of_stableHsymm_two_int,
    ← sum_filter_add_sum_filter_not (antidiagonal n) (Even ·.1)] at hadd
  simpa only [Nat.not_even_iff_odd] using add_left_cancel hadd

end Schur

section Plethysm

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- **The Schur expansion of `h₂[hₙ]`**: if `1` is a line element of the coefficients, `h₂[hₙ]` is
the sum of the Schur functions `s_(2 i + j, j)` over `i + j = n` with `j` even. -/
theorem plethysm_stableHsymm_of_stableHsymm_two (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ n (stableHsymm A n))
        (DirectSum.of _ 2 (stableHsymm A 2)) =
      ∑ p ∈ antidiagonal n with Even p.2,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur A (Nat.Partition.twoRow (2 * p.1) p.2)) := by
  simpa only [map_plethysm_intCast h1, map_sum, map_of, stableSymmetricMap_stableHsymm,
    stableSymmetricMap_stableEsymm, stableSymmetricMap_stableSchur] using
    congrArg (map (Int.castRingHom A)) (plethysm_stableHsymm_of_stableHsymm_two_int n)

/-- **The Schur expansion of `e₂[hₙ]`**: if `1` is a line element of the coefficients, `e₂[hₙ]` is
the sum of the Schur functions `s_(2 i + j, j)` over `i + j = n` with `j` odd. -/
theorem plethysm_stableHsymm_of_stableEsymm_two (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ n (stableHsymm A n))
        (DirectSum.of _ 2 (stableEsymm A 2)) =
      ∑ p ∈ antidiagonal n with Odd p.2,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur A (Nat.Partition.twoRow (2 * p.1) p.2)) := by
  simpa only [map_plethysm_intCast h1, map_sum, map_of, stableSymmetricMap_stableHsymm,
    stableSymmetricMap_stableEsymm, stableSymmetricMap_stableSchur] using
    congrArg (map (Int.castRingHom A)) (plethysm_stableHsymm_of_stableEsymm_two_int n)

/-- **The Schur expansion of `h₂[eₙ]`**: if `1` is a line element of the coefficients, `h₂[eₙ]` is
the sum of the Schur functions of the conjugates of `(2 i + j, j)` over `i + j = n` with `i`
even. -/
theorem plethysm_stableEsymm_of_stableHsymm_two (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ n (stableEsymm A n))
        (DirectSum.of _ 2 (stableHsymm A 2)) =
      ∑ p ∈ antidiagonal n with Even p.1,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur A (Nat.Partition.twoRow (2 * p.1) p.2).conjugate) := by
  simpa only [map_plethysm_intCast h1, map_sum, map_of, stableSymmetricMap_stableHsymm,
    stableSymmetricMap_stableEsymm, stableSymmetricMap_stableSchur] using
    congrArg (map (Int.castRingHom A)) (plethysm_stableEsymm_of_stableHsymm_two_int n)

/-- **The Schur expansion of `e₂[eₙ]`**: if `1` is a line element of the coefficients, `e₂[eₙ]` is
the sum of the Schur functions of the conjugates of `(2 i + j, j)` over `i + j = n` with `i`
odd. -/
theorem plethysm_stableEsymm_of_stableEsymm_two (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ n (stableEsymm A n))
        (DirectSum.of _ 2 (stableEsymm A 2)) =
      ∑ p ∈ antidiagonal n with Odd p.1,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur A (Nat.Partition.twoRow (2 * p.1) p.2).conjugate) := by
  simpa only [map_plethysm_intCast h1, map_sum, map_of, stableSymmetricMap_stableHsymm,
    stableSymmetricMap_stableEsymm, stableSymmetricMap_stableSchur] using
    congrArg (map (Int.castRingHom A)) (plethysm_stableEsymm_of_stableEsymm_two_int n)

end Plethysm

end SymmetricFunction

end TauCeti
