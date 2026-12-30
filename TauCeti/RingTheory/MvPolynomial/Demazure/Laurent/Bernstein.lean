/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Laurent.Basic

/-!
# The Bernstein relation on Laurent monomials

For distinct indices `i` and `j`, write `r = X j / X i` and let `s` exchange the two
variables. The correction in the Bernstein relation involves `(p - s p) / (1 - r)`.

## Main results

For a commutative ring and a type of indices with decidable equality:

* `TauCeti.LaurentRing.X_mul_demazure_single` gives the finite sum for this quotient on a
  Laurent monomial, for every integer difference of its two exponents.
* `TauCeti.LaurentRing.demazureLusztig_single_mul` gives the corresponding relation for the
  Demazure–Lusztig operator on the reversed pair, at any parameter in the ring.

## References

* G. Lusztig, *Affine Hecke algebras and their graded version*, J. Amer. Math. Soc. 2
  (1989), 599–635, §3.2–3.7, pp. 607–609, for the Bernstein relation.
* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, 2003, §4.2–4.3, for the relation and the polynomial action.
-/

public section

namespace TauCeti.LaurentRing

open AddMonoidAlgebra

variable {R : Type*} {σ : Type*} [DecidableEq σ] {i j : σ}

variable [CommRing R]

/-- For distinct indices, put `d = m i - m j`, `r = X j / X i` and `p = single m c`.
The quotient `(p - s p) / (1 - r)` is `p` times the sum of the first `d` powers of `r`
when `d ≥ 0` (the empty sum at zero). For `d < 0` it is the negative of the swapped
monomial times the sum of the first `-d` powers. -/
theorem X_mul_demazure_single (h : i ≠ j) (m : σ →₀ ℤ) (c : R) :
    X i * demazure R h (single m c) =
      let r : LaurentRing R σ := ↑(unitX (R := R) j * (unitX (R := R) i)⁻¹)
      if m j ≤ m i then
        single m c * ∑ k ∈ Finset.range (m i - m j).toNat, r ^ k
      else
        -rename (Equiv.swap i j) (single m c) * ∑ k ∈ Finset.range (m j - m i).toNat, r ^ k := by
  let u : (LaurentRing R σ)ˣ := unitX (R := R) j * (unitX (R := R) i)⁻¹
  have hs := rename_swap_single_eq_mul_zpow i j m c
  have hx : X i * (1 - (u : LaurentRing R σ)) = X i - X j := by
    simp only [u, mul_sub, mul_one, Units.val_mul, ← val_unitX i]
    rw [mul_left_comm, Units.mul_inv, mul_one, val_unitX j]
  apply (isRegular_X_sub_X h).left
  dsimp only
  rw [mul_left_comm, X_sub_X_mul_demazure, ← hx, mul_assoc]
  congr 1
  rw [mul_comm (1 - (u : LaurentRing R σ))]
  split_ifs with hle
  · rw [mul_assoc, geom_sum_mul_neg, mul_sub, mul_one, hs]
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hle)]
  · have hp : rename (Equiv.swap i j) (single m c) *
        (u : LaurentRing R σ) ^ (m j - m i).toNat = single m c := by
      have hn : ((m j - m i).toNat : ℤ) = -(m i - m j) := by omega
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hn, zpow_neg]
      rw [hs, Units.mul_inv_cancel_right]
    rw [mul_assoc, geom_sum_mul_neg, neg_mul]
    rw [mul_sub, mul_one, hp, neg_sub]

/-- For distinct indices, the Demazure–Lusztig operator on `(j, i)` moves past multiplication
by a Laurent monomial with the swapped multiplier and the signed finite correction for
`X i * demazure R h`. The parameter `t` is arbitrary. -/
theorem demazureLusztig_single_mul (t : R) (h : i ≠ j) (m : σ →₀ ℤ) (c : R)
    (f : LaurentRing R σ) :
    demazureLusztig t h.symm (single m c * f) =
      rename (Equiv.swap i j) (single m c) * demazureLusztig t h.symm f +
        algebraMap R _ (t - 1) *
          (let r : LaurentRing R σ := ↑(unitX (R := R) j * (unitX (R := R) i)⁻¹)
           if m j ≤ m i then
             single m c * ∑ k ∈ Finset.range (m i - m j).toNat, r ^ k
           else
             -rename (Equiv.swap i j) (single m c) *
               ∑ k ∈ Finset.range (m j - m i).toNat, r ^ k) * f := by
  rw [demazureLusztig_mul, Equiv.swap_comm j i, ← X_mul_demazure_single h]
  rw [demazure_reverse h, LinearMap.neg_apply]
  rw [mul_neg, neg_mul, sub_neg_eq_add, mul_assoc _ (X i)]

end TauCeti.LaurentRing
