/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Prime
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant.Divisibility

/-!
# The squared Vandermonde product is prime among symmetric polynomials

Let `δ = ∏_{i < j} (X j - X i)` be the Vandermonde product of the variables of
`MvPolynomial (Fin n) R`. Permuting the variables multiplies `δ` by the sign of the permutation
(`MvPolynomial.rename_vandermonde`), so `δ ^ 2`, the discriminant of `∏ i, (X - X i)`, is
symmetric.

Over a commutative ring `R` in which `2` is regular:

* a polynomial that changes sign under every transposition of two variables vanishes on each
  diagonal `X i = X j`, so it is divisible by each difference `X j - X i`, and hence by `δ`
  (`MvPolynomial.vandermonde_dvd_of_rename_swap`, in
  `TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant.Divisibility`);
* a symmetric polynomial divisible by one difference `X a - X b` (`a ≠ b`) is divisible by all of
  them, so by `δ ^ 2` (`MvPolynomial.vandermonde_sq_dvd_of_isSymmetric`, in
  `TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant.Divisibility`);
* over a domain and for `n ≥ 2`, `δ ^ 2` is a prime element of the symmetric subalgebra
  (`MvPolynomial.prime_vandermonde_sq`). Through the fundamental theorem of symmetric polynomials
  this says that the discriminant of the generic monic polynomial of degree `n` is prime.

The regularity hypothesis on `2` is essential for primality. In characteristic `2` the
Vandermonde product `δ` is itself symmetric, and `δ ^ 2` is not prime among symmetric polynomials.

## Main results

* `MvPolynomial.isSymmetric_vandermonde_sq`: `δ ^ 2` is symmetric.
* `MvPolynomial.prime_vandermonde_sq`: over an integral domain `R` with `(2 : R) ≠ 0` and
  `2 ≤ n`, `δ ^ 2` is prime in `symmetricSubalgebra (Fin n) R`.
-/

public section

open Finset

namespace MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The square of the Vandermonde product is a symmetric polynomial. -/
theorem isSymmetric_vandermonde_sq :
    ((∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)) ^ 2 : MvPolynomial (Fin n) R).IsSymmetric := by
  intro e
  rw [map_pow, rename_vandermonde, smul_pow, Int.units_sq, one_smul]

variable [IsDomain R]

/-- **The discriminant in the roots is prime among symmetric polynomials.** Over a domain in which
`2 ≠ 0`, for `n ≥ 2`, the square of the Vandermonde product of `n` variables is a prime element of
the subalgebra of symmetric polynomials. -/
theorem prime_vandermonde_sq (h2 : (2 : R) ≠ 0) (hn : 2 ≤ n) :
    Prime (⟨_, isSymmetric_vandermonde_sq⟩ : symmetricSubalgebra (Fin n) R) := by
  set δ : MvPolynomial (Fin n) R := ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, a < b :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.2 one_pos⟩
  have hπ : Prime (X b - X a : MvPolynomial (Fin n) R) := prime_X_sub_X hab.ne'
  have hπδ : X b - X a ∣ δ ^ 2 :=
    (dvd_prod_of_mem (fun j ↦ X j - X a) (mem_Ioi.2 hab)).trans
      ((dvd_prod_of_mem (fun i ↦ ∏ j ∈ Ioi i, (X j - X i)) (mem_univ a)).trans
        (dvd_pow_self δ two_ne_zero))
  -- A symmetric polynomial divisible by `X b - X a` is a multiple of `δ ^ 2` in the subalgebra.
  have hdvd (x : symmetricSubalgebra (Fin n) R) (hx : X b - X a ∣ (x : MvPolynomial (Fin n) R)) :
      (⟨_, isSymmetric_vandermonde_sq⟩ : symmetricSubalgebra (Fin n) R) ∣ x := by
    obtain ⟨t, ht⟩ :=
      vandermonde_sq_dvd_of_isSymmetric (IsRegular.of_ne_zero h2).left x.property hab.ne' hx
    have hδ : δ ^ 2 ≠ 0 := pow_ne_zero 2 vandermonde_ne_zero
    have hts : t.IsSymmetric := fun e ↦ mul_left_cancel₀ hδ <|
      calc δ ^ 2 * rename e t = rename e (δ ^ 2 * t) := by
            rw [map_mul, isSymmetric_vandermonde_sq e]
        _ = δ ^ 2 * t := by rw [← ht, x.property e]
    exact ⟨⟨t, hts⟩, Subtype.ext ht⟩
  refine ⟨fun h0 ↦ pow_ne_zero 2 vandermonde_ne_zero congr(Subtype.val $h0), fun hu ↦
    hπ.not_isUnit (isUnit_of_dvd_unit hπδ (hu.map (symmetricSubalgebra (Fin n) R).val)),
    fun x y hxy ↦ ?_⟩
  have := hπδ.trans (map_dvd (symmetricSubalgebra (Fin n) R).val hxy)
  rw [map_mul] at this
  exact (hπ.dvd_or_dvd this).imp (hdvd x) (hdvd y)

end MvPolynomial
