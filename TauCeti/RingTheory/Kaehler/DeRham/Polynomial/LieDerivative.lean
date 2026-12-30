/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Polynomial.Basic
import TauCeti.Data.Multiset.Sort
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation

/-!
# Lie derivatives along weighted Euler derivations

Let `E` be a derivation of the polynomial algebra `MvPolynomial σ R` that scales each variable,
`E (X j) = c j • X j` for some weights `c`; for instance the total Euler derivation
`∑ⱼ X j ∂ⱼ` (`c = 1`) or the Euler derivation `X i ∂ᵢ` in one variable (`c = Pi.single i 1`).
Its Lie derivative `L_E` on the de Rham complex `⋀ Ω[MvPolynomial σ R⁄R]` multiplies each product of
coordinate differentials `dX_{j₁} ∧ ⋯ ∧ dX_{jₖ}` by `c j₁ + ⋯ + c jₖ`.

For natural weights `w : σ → ℕ`, that is `E (X j) = w j • X j`, `L_E` also acts diagonally on the
monomial forms `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` of `TauCeti.KaehlerDeRham.mvPolynomialFormBasis`,
with eigenvalue `∑ⱼ a j * w j + ∑_{j ∈ s} w j`; the polynomial factor is Euler's identity for
weighted homogeneous polynomials.

## Main results

* `TauCeti.KaehlerDeRham.deRhamLieDeriv_prod_ι_D_X`: `L_E` multiplies a product
  `dX_{j₁} ∧ ⋯ ∧ dX_{jₖ}` by `c j₁ + ⋯ + c jₖ`.
* `TauCeti.KaehlerDeRham.deRhamLieDeriv_mvPolynomialFormBasis`: for natural weights, the
  monomial forms are eigenvectors of `L_E`.
-/

public section

open KaehlerDifferential MvPolynomial

namespace TauCeti.KaehlerDeRham

variable {R σ : Type*} [CommRing R] {E : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
  {c : σ → R}

/-- The Lie derivative along a derivation `E` with `E (X j) = c j • X j` multiplies a product of
coordinate differentials `dX_{j₁} ∧ ⋯ ∧ dX_{jₖ}` by the sum of the weights `c j₁ + ⋯ + c jₖ`. -/
theorem deRhamLieDeriv_prod_ι_D_X (hE : ∀ j, E (X j) = c j • X j) (l : List σ) :
    E.deRhamLieDeriv E.D_apply_algebraMap_eq_zero
        ((l.map fun j ↦ ExteriorAlgebra.ι _ (D R (MvPolynomial σ R) (X j))).prod) =
      (l.map c).sum • (l.map fun j ↦ ExteriorAlgebra.ι _ (D R (MvPolynomial σ R) (X j))).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Derivation.deRhamLieDeriv_mul, ih,
      Derivation.deRhamLieDeriv_ι, Derivation.kaehlerLieDeriv_D, hE, Derivation.map_smul,
      LinearMap.map_smul_of_tower, smul_mul_assoc, mul_smul_comm, List.map_cons, List.sum_cons,
      add_smul]

/-- The monomial form `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` of `mvPolynomialFormBasis` is an eigenvector
of the Lie derivative along a derivation `E` with `E (X j) = w j • X j` for natural weights `w`,
with eigenvalue `∑ⱼ a j * w j + ∑_{j ∈ s} w j`. The polynomial factor is Euler's identity
`MvPolynomial.IsWeightedHomogeneous.derivation_eq_nsmul`. -/
theorem deRhamLieDeriv_mvPolynomialFormBasis [LinearOrder σ] {w : σ → ℕ}
    (hE : ∀ j, E (X j) = w j • X j) (x : (σ →₀ ℕ) × Finset σ) :
    E.deRhamLieDeriv E.D_apply_algebraMap_eq_zero (mvPolynomialFormBasis R σ x) =
      (Finsupp.weight w x.1 + ∑ j ∈ x.2, w j) • mvPolynomialFormBasis R σ x := by
  have hsum : (x.2.sort.map fun j ↦ (w j : R)).sum = ((∑ j ∈ x.2, w j : ℕ) : R) := by
    rw [Nat.cast_sum, Finset.sum_eq_multiset_sum]
    exact Multiset.sum_map_sort (· ≤ ·) _ _
  rw [mvPolynomialFormBasis_eq_smul_prod, Derivation.deRhamLieDeriv_smul,
    deRhamLieDeriv_prod_ι_D_X (c := fun j ↦ (w j : R)) fun j ↦ by rw [hE, Nat.cast_smul_eq_nsmul],
    (isWeightedHomogeneous_monomial w x.1 1 rfl).derivation_eq_nsmul E hE, hsum,
    ← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R (_ + _), Nat.cast_add, add_smul,
    smul_assoc]
  module

/-- Every iterate of the Lie derivative along `E` with `E (X j) = c j • X j` multiplies a product
of coordinate differentials `dX_{j₁} ∧ ⋯ ∧ dX_{jₖ}` by `(c j₁ + ⋯ + c jₖ) ^ n`. -/
theorem iterate_deRhamLieDeriv_prod_ι_D_X (hE : ∀ j, E (X j) = c j • X j) (l : List σ) (n : ℕ) :
    (E.deRhamLieDeriv E.D_apply_algebraMap_eq_zero)^[n]
        ((l.map fun j ↦ ExteriorAlgebra.ι _ (D R (MvPolynomial σ R) (X j))).prod) =
      (l.map c).sum ^ n •
        (l.map fun j ↦ ExteriorAlgebra.ι _ (D R (MvPolynomial σ R) (X j))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, LinearMap.map_smul, deRhamLieDeriv_prod_ι_D_X hE,
      smul_smul, pow_succ]

/-- Every iterate of the Lie derivative along `E` with `E (X j) = w j • X j` multiplies each
monomial basis form `mvPolynomialFormBasis R σ x` by `(weight w x.1 + ∑ j ∈ x.2, w j) ^ n`. -/
theorem iterate_deRhamLieDeriv_mvPolynomialFormBasis [LinearOrder σ] {w : σ → ℕ}
    (hE : ∀ j, E (X j) = w j • X j) (x : (σ →₀ ℕ) × Finset σ) (n : ℕ) :
    (E.deRhamLieDeriv E.D_apply_algebraMap_eq_zero)^[n] (mvPolynomialFormBasis R σ x) =
      (Finsupp.weight w x.1 + ∑ j ∈ x.2, w j) ^ n • mvPolynomialFormBasis R σ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, deRhamLieDeriv_mvPolynomialFormBasis hE,
      ← mul_nsmul, pow_succ']

end TauCeti.KaehlerDeRham
