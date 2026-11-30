/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Vieta
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

import TauCeti.LinearAlgebra.Matrix.LeibnizPart
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.WeightedHomogeneous
import TauCeti.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# The discriminant of the generic monic polynomial

Mathlib's `Polynomial.freeMonic R n` is the generic monic polynomial
`Xⁿ + cₙ₋₁ Xⁿ⁻¹ + ⋯ + c₀` of formal degree `n` over `R[c₀, …, cₙ₋₁]`.
Using `MvPolynomial.vietaAlgHom R m` embeds `MvPolynomial (Fin m) R` onto the symmetric
polynomials in `m` root variables, factoring `Polynomial.freeMonic R m` into `∏ j, (X - X j)`
(`MvPolynomial.map_vietaAlgHom_freeMonic`, in
`TauCeti.RingTheory.Polynomial.UniversalFactorizationRing`) and mapping
`(Polynomial.freeMonic R m).discr` to the square of the Vandermonde alternant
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

The even and odd parts of the Vandermonde determinant also show that the discriminant of
every monic polynomial is a square modulo four. This uses Stickelberger's argument as
formalized in `TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger`: the permanent and
the product of the two parts descend to the coefficients via `MvPolynomial.vietaAlgEquiv`.

With variable `X i` carrying weight `m - i`, `(Polynomial.freeMonic R m).discr` is weighted
homogeneous of weight `m * (m - 1)` (`Polynomial.isWeightedHomogeneous_discr_freeMonic`).

## Main results

* `MvPolynomial.vietaAlgHom_discr_freeMonic`: `MvPolynomial.vietaAlgHom` sends
  `(Polynomial.freeMonic R m).discr` to the square of the Vandermonde alternant.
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
* `Polynomial.Monic.exists_discr_eq_sq_sub_four_mul`: the discriminant of a monic polynomial
  is a square modulo four.
* `Polynomial.isWeightedHomogeneous_discr_freeMonic`: `(Polynomial.freeMonic R m).discr` is
  weighted homogeneous of weight `m * (m - 1)` for weights `i ↦ m - i`.
-/

public section

open MvPolynomial Finset

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Applying `MvPolynomial.vietaAlgHom` to `(Polynomial.freeMonic R m).discr` yields the square of
the Vandermonde alternant `TauCeti.alternant (Fin m) R (fun j ↦ (j : ℕ))`. -/
@[simp]
theorem _root_.MvPolynomial.vietaAlgHom_discr_freeMonic (R : Type*) [CommRing R] (m : ℕ) :
    vietaAlgHom R m (freeMonic R m).discr =
      TauCeti.alternant (Fin m) R (fun j ↦ (j : ℕ)) ^ 2 := by
  have h := congrArg Polynomial.discr (map_vietaAlgHom_freeMonic R m)
  rw [(monic_freeMonic R m).discr_map, discr_prod_X_sub_C_eq_sq] at h
  have h' : vietaAlgHom R m (freeMonic R m).discr =
      (∏ i : Fin m, ∏ j ∈ Ioi i, (MvPolynomial.X i - MvPolynomial.X j :
        MvPolynomial (Fin m) R)) ^ 2 := by
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h
  exact h'.trans (TauCeti.alternant_fin_val_sq m).symm

/-- `MvPolynomial.vietaAlgEquiv` sends `(Polynomial.freeMonic R m).discr` to the bundled squared
Vandermonde product in `MvPolynomial.symmetricSubalgebra (Fin m) R`. -/
@[simp]
theorem _root_.MvPolynomial.vietaAlgEquiv_discr_freeMonic (R : Type*) [CommRing R] (m : ℕ) :
    vietaAlgEquiv R m (freeMonic R m).discr =
      ⟨(∏ i : Fin m, ∏ j ∈ Ioi i, (MvPolynomial.X j - MvPolynomial.X i)) ^ 2,
        isSymmetric_vandermonde_sq⟩ := by
  apply Subtype.ext
  rw [coe_vietaAlgEquiv_apply, vietaAlgHom_discr_freeMonic,
    TauCeti.alternant_fin_val_eq_vandermonde]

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

private theorem exists_discr_freeMonic_eq_sq_sub_four_mul (R : Type*) [CommRing R] (n : ℕ) :
    ∃ s t : MvPolynomial (Fin n) R, (freeMonic R n).discr = s ^ 2 - 4 * t := by
  let A := MvPolynomial (Fin n) R
  let M : Matrix (Fin n) (Fin n) A := Matrix.vandermonde (MvPolynomial.X (R := R))
  have hM (σ : Equiv.Perm (Fin n)) : M.map (rename σ) = M.submatrix σ id := by
    ext i j
    simp [M, Matrix.vandermonde_apply]
  have hS : M.permanent.IsSymmetric := fun σ ↦ by
    have hperm : (rename σ) M.permanent = (M.map (rename σ)).permanent := by
      simp [Matrix.permanent, map_sum, map_prod]
    rw [hperm, hM, Matrix.permanent_permute_cols]
  have hT : (M.leibnizPart 1 * M.leibnizPart (-1)).IsSymmetric := fun σ ↦ by
    rw [map_mul, ← Matrix.leibnizPart_map, ← Matrix.leibnizPart_map, hM,
      Matrix.leibnizPart_one_mul_leibnizPart_neg_one_submatrix_left]
  obtain ⟨s, hs⟩ := (vietaAlgEquiv R n).surjective ⟨_, hS⟩
  obtain ⟨t, ht⟩ := (vietaAlgEquiv R n).surjective ⟨_, hT⟩
  refine ⟨s, t, (vietaAlgEquiv R n).injective (Subtype.ext ?_)⟩
  rw [coe_vietaAlgEquiv_apply, vietaAlgHom_discr_freeMonic,
    TauCeti.alternant_fin_val_eq_vandermonde, ← Matrix.det_vandermonde]
  have hfour : (↑(4 : symmetricSubalgebra (Fin n) R) : A) = 4 :=
    map_ofNat (symmetricSubalgebra (Fin n) R).val 4
  simpa [hs, ht, map_ofNat, hfour] using M.det_sq_eq_permanent_sq_sub_four_mul

/-- The discriminant of a monic polynomial is a square minus four times an element of its
coefficient ring. -/
theorem Monic.exists_discr_eq_sq_sub_four_mul {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    ∃ s t : R, f.discr = s ^ 2 - 4 * t := by
  let φ := MvPolynomial.aeval (R := R) fun i : Fin f.natDegree ↦ f.coeff i
  obtain ⟨s, t, h⟩ := exists_discr_freeMonic_eq_sq_sub_four_mul R f.natDegree
  refine ⟨φ s, φ t, ?_⟩
  have hmap : (freeMonic R f.natDegree).map φ.toRingHom = f :=
    map_aeval_coeff_freeMonic hf rfl
  calc
    f.discr = ((freeMonic R f.natDegree).map φ.toRingHom).discr := congrArg discr hmap.symm
    _ = φ s ^ 2 - 4 * φ t := by
      rw [(monic_freeMonic R _).discr_map, h]
      simp [map_ofNat]

/-- When `(2 : R) = 0`, the discriminant of `Polynomial.freeMonic R m` is a square in
`MvPolynomial (Fin m) R`. -/
theorem isSquare_discr_freeMonic_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (m : ℕ) : IsSquare (freeMonic R m).discr := by
  -- When `2 = 0`, `-1 = 1`, so the Vandermonde alternant is invariant under every permutation of
  -- the roots and descends along `vietaAlgHom` to a square root of the discriminant.
  obtain ⟨s, hs⟩ := mem_range_vietaAlgHom_iff.mpr
    (TauCeti.isSymmetric_alternant_of_two_eq_zero h2 (fun j : Fin m ↦ (j : ℕ)))
  refine ⟨s, vietaAlgHom_injective R m ?_⟩
  rw [vietaAlgHom_discr_freeMonic, map_mul, ← sq, hs]

/-- Over an integral domain `R` and for `m ≥ 2`, the discriminant of `Polynomial.freeMonic R m`
is prime if and only if `(2 : R) ≠ 0`. -/
theorem prime_discr_freeMonic_iff {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} (hm : 2 ≤ m) :
    Prime (freeMonic R m).discr ↔ (2 : R) ≠ 0 :=
  ⟨fun hp h2 ↦ (isSquare_discr_freeMonic_of_two_eq_zero h2 m).not_prime hp,
    fun h2 ↦ prime_discr_freeMonic h2 hm⟩

/-- The discriminant of `Polynomial.freeMonic R m` is weighted homogeneous of weight `m * (m - 1)`
when the variable `X i` (the coefficient in degree `i`) is given weight `m - i`. -/
theorem isWeightedHomogeneous_discr_freeMonic (R : Type*) [CommRing R] (m : ℕ) :
    (freeMonic R m).discr.IsWeightedHomogeneous (fun i : Fin m ↦ m - (i : ℕ)) (m * (m - 1)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (freeMonic R m).discr 0]
    exact MvPolynomial.isWeightedHomogeneous_zero R _ _
  let w : Fin m → ℕ := fun i ↦ m - (i : ℕ)
  have h := isWeightedHomogeneous_discr (w := w) (p := freeMonic R m) fun i ↦ by
    rw [natDegree_freeMonic, coeff_freeMonic]
    split_ifs with hi him
    · exact MvPolynomial.isWeightedHomogeneous_X R w ⟨i, hi⟩
    · rw [him, Nat.sub_self]; exact MvPolynomial.isWeightedHomogeneous_one R w
    · exact MvPolynomial.isWeightedHomogeneous_zero R w (m - i)
  rw [natDegree_freeMonic] at h
  exact h

end Polynomial
