/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.TwoRow
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.RingTheory.LambdaRing.Binomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.GeneratingSeries
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Map
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Omega

/-!
# The plethysms `h₂[hₙ]`, `e₂[hₙ]`, `h₂[eₙ]` and `e₂[eₙ]`

A plethysm whose outer function has degree two splits a square: `h₂[g] + e₂[g] = g²` and
`h₂[g] - e₂[g] = p₂[g]`, for `g` in any algebra with a pre-λ structure. When `g` is a complete
homogeneous or an elementary symmetric function this determines the Schur expansions of `h₂[g]`
and `e₂[g]`, which are multiplicity free:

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
element, for instance over `ℤ` with its binomial structure.

## Main results

* `TauCeti.SymmetricFunction.plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two`,
  `TauCeti.SymmetricFunction.plethysm_of_stableHsymm_two_sub_plethysm_of_stableEsymm_two`:
  `h₂[g] + e₂[g] = g²` and `h₂[g] - e₂[g] = ψ²(g)`.
* `TauCeti.SymmetricFunction.of_stableHsymm_sq_eq_sum_of_stableSchur`:
  `hₙ² = ∑_(i + j = n) s_(2 i + j, j)`.
* `TauCeti.SymmetricFunction.adams_two_of_stableHsymm_eq_sum_of_stableSchur`:
  `ψ₂(hₙ) = ∑_(i + j = n) (-1)ʲ s_(2 i + j, j)`.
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

/-! ### Outer functions of degree two -/

section General

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {Λ : PreLambdaStructure B}

variable (R) in
/-- **`h₂[g] + e₂[g] = g²`** for the plethysms with any element `g` of an algebra with a pre-λ
structure. -/
theorem plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two (g : B) :
    plethysm R Λ g (DirectSum.of _ 2 (stableHsymm R 2)) +
      plethysm R Λ g (DirectSum.of _ 2 (stableEsymm R 2)) = g ^ 2 := by
  have h : Λ.lambda 2 (-g) + (-(g * g) + Λ.lambda 2 g) = 0 := by
    simpa [Nat.antidiagonal_succ] using (Λ.lambda_add 2 g (-g)).symm
  rw [plethysm_of_stableHsymm, plethysm_of_stableEsymm]
  linear_combination h

variable (R) in
/-- **`h₂[g] - e₂[g] = ψ²(g)`**, the value `p₂[g]` of the second Adams operation at `g`. -/
theorem plethysm_of_stableHsymm_two_sub_plethysm_of_stableEsymm_two (g : B) :
    plethysm R Λ g (DirectSum.of _ 2 (stableHsymm R 2)) -
      plethysm R Λ g (DirectSum.of _ 2 (stableEsymm R 2)) = Λ.adams 2 g := by
  rw [Λ.adams_two, ← plethysm_of_stableEsymm (R := R) (Λ := Λ) g 2,
    ← plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two R (Λ := Λ) g]
  ring

end General

/-! ### The Schur expansions -/

section Schur

variable (R : Type*) [CommRing R]

/-- **`hₙ² = ∑_(i + j = n) s_(2 i + j, j)`**, the case of equal degrees of
`TauCeti.SymmetricFunction.of_stableHsymm_add_mul_of_stableHsymm`. -/
theorem of_stableHsymm_sq_eq_sum_of_stableSchur (n : ℕ) :
    (DirectSum.of _ n (stableHsymm R n) : SymmetricFunction R) ^ 2 =
      ∑ p ∈ antidiagonal n, DirectSum.of _ (2 * p.1 + 2 * p.2)
        (stableSchur R (Nat.Partition.twoRow (2 * p.1) p.2)) := by
  have h := of_stableHsymm_add_mul_of_stableHsymm R 0 n
  rw [zero_add, ← sq] at h
  exact h.trans (sum_congr rfl fun p _ => by rw [zero_add])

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
  have hsq := congrArg (omega ℤ) (of_stableHsymm_sq_eq_sum_of_stableSchur ℤ n)
  simp only [map_pow, omega_of_stableHsymm, map_sum, omega_of_stableSchur] at hsq
  rw [hsq, plethysm_stableEsymm_of_stableHsymm_two_int,
    ← sum_filter_add_sum_filter_not (antidiagonal n) (Even ·.1)] at hadd
  simpa only [Nat.not_even_iff_odd] using add_left_cancel hadd

end Schur

section Plethysm

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- A Schur expansion with integer coefficients of a plethysm over `ℤ` holds over every pre-λ ring
in which `1` is a line element, since `ℤ → A` then commutes with the λ-operations. -/
private theorem plethysm_eq_sum_of_int (h1 : Λ.IsLine 1) {n k : ℕ}
    {g : stableSymmetricSubmodule ℤ n} {f : stableSymmetricSubmodule ℤ k} {ι : Type*}
    {s : Finset ι} {d : ι → ℕ} {μ : ∀ i, (d i).Partition}
    (h : plethysm ℤ (symmetricFunction (binomial ℤ)) (DirectSum.of _ n g) (DirectSum.of _ k f) =
      ∑ i ∈ s, DirectSum.of _ (d i) (stableSchur ℤ (μ i))) :
    plethysm A (symmetricFunction Λ)
        (DirectSum.of _ n (stableSymmetricMap (Λ.intCastHom h1 : ℤ →+* A) n g))
        (DirectSum.of _ k (stableSymmetricMap (Λ.intCastHom h1 : ℤ →+* A) k f)) =
      ∑ i ∈ s, DirectSum.of _ (d i) (stableSchur A (μ i)) := by
  have h := congrArg (map (Λ.intCastHom h1 : ℤ →+* A)) h
  simpa only [map_plethysm, map_sum, map_of, stableSymmetricMap_stableSchur] using h

/-- **The Schur expansion of `h₂[hₙ]`**: if `1` is a line element of the coefficients, `h₂[hₙ]` is
the sum of the Schur functions `s_(2 i + j, j)` over `i + j = n` with `j` even. -/
theorem plethysm_stableHsymm_of_stableHsymm_two (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ n (stableHsymm A n))
        (DirectSum.of _ 2 (stableHsymm A 2)) =
      ∑ p ∈ antidiagonal n with Even p.2,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur A (Nat.Partition.twoRow (2 * p.1) p.2)) := by
  simpa only [stableSymmetricMap_stableHsymm, stableSymmetricMap_stableEsymm] using
    plethysm_eq_sum_of_int h1 (plethysm_stableHsymm_of_stableHsymm_two_int n)

/-- **The Schur expansion of `e₂[hₙ]`**: if `1` is a line element of the coefficients, `e₂[hₙ]` is
the sum of the Schur functions `s_(2 i + j, j)` over `i + j = n` with `j` odd. -/
theorem plethysm_stableHsymm_of_stableEsymm_two (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ n (stableHsymm A n))
        (DirectSum.of _ 2 (stableEsymm A 2)) =
      ∑ p ∈ antidiagonal n with Odd p.2,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur A (Nat.Partition.twoRow (2 * p.1) p.2)) := by
  simpa only [stableSymmetricMap_stableHsymm, stableSymmetricMap_stableEsymm] using
    plethysm_eq_sum_of_int h1 (plethysm_stableHsymm_of_stableEsymm_two_int n)

/-- **The Schur expansion of `h₂[eₙ]`**: if `1` is a line element of the coefficients, `h₂[eₙ]` is
the sum of the Schur functions of the conjugates of `(2 i + j, j)` over `i + j = n` with `i`
even. -/
theorem plethysm_stableEsymm_of_stableHsymm_two (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ n (stableEsymm A n))
        (DirectSum.of _ 2 (stableHsymm A 2)) =
      ∑ p ∈ antidiagonal n with Even p.1,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur A (Nat.Partition.twoRow (2 * p.1) p.2).conjugate) := by
  simpa only [stableSymmetricMap_stableHsymm, stableSymmetricMap_stableEsymm] using
    plethysm_eq_sum_of_int h1 (plethysm_stableEsymm_of_stableHsymm_two_int n)

/-- **The Schur expansion of `e₂[eₙ]`**: if `1` is a line element of the coefficients, `e₂[eₙ]` is
the sum of the Schur functions of the conjugates of `(2 i + j, j)` over `i + j = n` with `i`
odd. -/
theorem plethysm_stableEsymm_of_stableEsymm_two (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ n (stableEsymm A n))
        (DirectSum.of _ 2 (stableEsymm A 2)) =
      ∑ p ∈ antidiagonal n with Odd p.1,
        DirectSum.of _ (2 * p.1 + 2 * p.2)
          (stableSchur A (Nat.Partition.twoRow (2 * p.1) p.2).conjugate) := by
  simpa only [stableSymmetricMap_stableHsymm, stableSymmetricMap_stableEsymm] using
    plethysm_eq_sum_of_int h1 (plethysm_stableEsymm_of_stableEsymm_two_int n)

end Plethysm

end SymmetricFunction

end TauCeti
