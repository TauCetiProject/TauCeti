/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Vieta

import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The discriminant of the generic monic polynomial

Mathlib's `Polynomial.freeMonic R n` is the generic monic polynomial
`Xⁿ + cₙ₋₁ Xⁿ⁻¹ + ⋯ + c₀` of formal degree `n` over `R[c₀, …, cₙ₋₁]`.
Using `MvPolynomial.vietaAlgHom R m` embeds `MvPolynomial (Fin m) R` onto the symmetric
polynomials in `m` root variables, factoring `Polynomial.freeMonic R m` into `∏ j, (X - X j)`
(`MvPolynomial.map_vietaAlgHom_freeMonic`, in `TauCeti.RingTheory.MvPolynomial.Symmetric.Vieta`)
and mapping `(Polynomial.freeMonic R m).discr` to the squared Vandermonde product
(`MvPolynomial.vietaAlgHom_discr_freeMonic`), and via `MvPolynomial.vietaAlgEquiv R m` to the
bundled squared Vandermonde product (`MvPolynomial.vietaAlgEquiv_discr_freeMonic`). When `R` is an
integral domain with `(2 : R) ≠ 0` and `2 ≤ n` the squared Vandermonde product is prime among
symmetric polynomials (`MvPolynomial.prime_vandermonde_sq`), so `(Polynomial.freeMonic R n).discr`
is prime (`Polynomial.prime_discr_freeMonic`).

When `(2 : R) = 0`, the Vandermonde alternant is symmetric and descends to a square root of
`(Polynomial.freeMonic R m).discr` in every formal degree `m`
(`Polynomial.isSquare_discr_freeMonic_of_two_eq_zero`), giving the full characterization
`Prime (freeMonic R m).discr ↔ (2 : R) ≠ 0` for `2 ≤ m` over an integral domain
(`Polynomial.prime_discr_freeMonic_iff`).

The hypotheses are needed: for `n ≤ 1` the discriminant is `1`, a unit; in characteristic `2` the
discriminant `c₁ ^ 2 - 4 c₀` of `X ^ 2 + c₁ X + c₀` is the square `c₁ ^ 2`.

## Main results

* `MvPolynomial.vietaAlgHom_discr_freeMonic`: `MvPolynomial.vietaAlgHom` sends
  `(Polynomial.freeMonic R m).discr` to the squared Vandermonde product.
* `MvPolynomial.vietaAlgEquiv_discr_freeMonic`,
  `MvPolynomial.vietaAlgEquiv_symm_vandermonde_sq`: forward and inverse simp rules between
  `(Polynomial.freeMonic R m).discr` and the bundled squared Vandermonde product under
  `MvPolynomial.vietaAlgEquiv`.
* `Polynomial.prime_discr_freeMonic`: over an integral domain `R` with `(2 : R) ≠ 0` and `2 ≤ n`,
  `(Polynomial.freeMonic R n).discr` is prime.
* `Polynomial.isSquare_discr_freeMonic_of_two_eq_zero`: over any commutative ring `R` with
  `(2 : R) = 0`, `(Polynomial.freeMonic R m).discr` is a square in every formal degree `m`.
* `Polynomial.prime_discr_freeMonic_iff`: over an integral domain `R` with `2 ≤ m`,
  `Prime (Polynomial.freeMonic R m).discr ↔ (2 : R) ≠ 0`.
-/

public section

open MvPolynomial Finset

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Applying `MvPolynomial.vietaAlgHom` to `(Polynomial.freeMonic R m).discr` yields the squared
Vandermonde product `(∏ i : Fin m, ∏ j ∈ Ioi i, (MvPolynomial.X j - MvPolynomial.X i)) ^ 2`. -/
@[simp]
theorem _root_.MvPolynomial.vietaAlgHom_discr_freeMonic (R : Type*) [CommRing R] (m : ℕ) :
    vietaAlgHom R m (freeMonic R m).discr =
      (∏ i : Fin m, ∏ j ∈ Ioi i,
        (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin m) R)) ^ 2 := by
  have h := congrArg Polynomial.discr (map_vietaAlgHom_freeMonic R m)
  rw [(monic_freeMonic R m).discr_map, discr_prod_X_sub_C_eq_sq] at h
  have h' : vietaAlgHom R m (freeMonic R m).discr =
      (∏ i : Fin m, ∏ j ∈ Ioi i, (MvPolynomial.X i - MvPolynomial.X j :
        MvPolynomial (Fin m) R)) ^ 2 := by
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h
  exact h'.trans ((TauCeti.alternant_fin_val_sq m).symm.trans
    (congrArg (· ^ 2) (TauCeti.alternant_fin_val_eq_vandermonde m)))

/-- `MvPolynomial.vietaAlgEquiv` sends `(Polynomial.freeMonic R m).discr` to the bundled squared
Vandermonde product in `MvPolynomial.symmetricSubalgebra (Fin m) R`. -/
@[simp]
theorem _root_.MvPolynomial.vietaAlgEquiv_discr_freeMonic (R : Type*) [CommRing R] (m : ℕ) :
    vietaAlgEquiv R m (freeMonic R m).discr =
      ⟨(∏ i : Fin m, ∏ j ∈ Ioi i, (MvPolynomial.X j - MvPolynomial.X i)) ^ 2,
        isSymmetric_vandermonde_sq⟩ :=
  Subtype.ext (by rw [coe_vietaAlgEquiv_apply, vietaAlgHom_discr_freeMonic])

/-- The inverse of `MvPolynomial.vietaAlgEquiv` sends the bundled squared Vandermonde product in
`MvPolynomial.symmetricSubalgebra (Fin m) R` to `(Polynomial.freeMonic R m).discr`. -/
@[simp]
theorem _root_.MvPolynomial.vietaAlgEquiv_symm_vandermonde_sq (R : Type*) [CommRing R] (m : ℕ) :
    (vietaAlgEquiv R m).symm
        ⟨(∏ i : Fin m, ∏ j ∈ Ioi i, (MvPolynomial.X j - MvPolynomial.X i)) ^ 2,
          isSymmetric_vandermonde_sq⟩ =
      (freeMonic R m).discr :=
  (vietaAlgEquiv R m).symm_apply_eq.mpr (vietaAlgEquiv_discr_freeMonic R m).symm

/-- **The generic discriminant is prime.** Over a domain in which `2 ≠ 0`, the discriminant of the
free monic polynomial `Xⁿ + cₙ₋₁ Xⁿ⁻¹ + ⋯ + c₀` of degree `n ≥ 2` is a prime element of
`R[c₀, …, cₙ₋₁]`. -/
theorem prime_discr_freeMonic [IsDomain R] (h2 : (2 : R) ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    Prime (freeMonic R n).discr := by
  rw [← MulEquiv.prime_iff (vietaAlgEquiv R n), vietaAlgEquiv_discr_freeMonic]
  exact prime_vandermonde_sq h2 hn

/-- When `(2 : R) = 0`, the discriminant of `Polynomial.freeMonic R m` is a square in
`MvPolynomial (Fin m) R`. -/
theorem isSquare_discr_freeMonic_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (m : ℕ) : IsSquare (freeMonic R m).discr := by
  -- When `2 = 0`, `-1 = 1`, so the Vandermonde alternant is invariant under every permutation of
  -- the roots and descends along `vietaAlgHom` to a square root of the discriminant.
  obtain ⟨s, hs⟩ := mem_range_vietaAlgHom_iff.mpr
    (TauCeti.isSymmetric_alternant_of_two_eq_zero h2 (fun j : Fin m ↦ (j : ℕ)))
  refine ⟨s, vietaAlgHom_injective R m ?_⟩
  rw [vietaAlgHom_discr_freeMonic, map_mul, ← sq, hs, TauCeti.alternant_fin_val_eq_vandermonde]

/-- Over an integral domain `R` and for `m ≥ 2`, the discriminant of `Polynomial.freeMonic R m`
is prime if and only if `(2 : R) ≠ 0`. -/
theorem prime_discr_freeMonic_iff {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} (hm : 2 ≤ m) :
    Prime (freeMonic R m).discr ↔ (2 : R) ≠ 0 :=
  ⟨fun hp h2 ↦ (isSquare_discr_freeMonic_of_two_eq_zero h2 m).not_prime hp,
    fun h2 ↦ prime_discr_freeMonic h2 hm⟩

end Polynomial
