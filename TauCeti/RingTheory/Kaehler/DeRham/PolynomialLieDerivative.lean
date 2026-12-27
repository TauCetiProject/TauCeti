/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
public import TauCeti.RingTheory.Kaehler.DeRham.Polynomial
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Lie derivatives along weighted Euler derivations

Let `E` be a derivation of the polynomial algebra `MvPolynomial σ R` that scales each variable,
`E (X j) = c j • X j` for some weights `c : σ → R`; for instance the total Euler derivation
`∑ⱼ X j ∂ⱼ` (`c = 1`) or the Euler derivation `X i ∂ᵢ` in one variable (`c = Pi.single i 1`).
Its Lie derivative `L_E` on the de Rham complex `⋀ Ω[MvPolynomial σ R⁄R]` acts diagonally on the
monomial forms `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` of `TauCeti.KaehlerDeRham.mvPolynomialFormBasis`,
with eigenvalue `∑ⱼ a j * c j + ∑_{j ∈ s} c j`.

## Main results

* `TauCeti.KaehlerDeRham.deRhamLieDeriv_prod_ι_D_X`: `L_E` multiplies a product
  `dX_{j₁} ∧ ⋯ ∧ dX_{jₖ}` by `c j₁ + ⋯ + c jₖ`.
* `TauCeti.KaehlerDeRham.deRhamLieDeriv_mvPolynomialFormBasis`: the monomial forms are
  eigenvectors of `L_E`.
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
of the Lie derivative along a derivation `E` with `E (X j) = c j • X j`, with eigenvalue
`∑ⱼ a j * c j + ∑_{j ∈ s} c j`. -/
theorem deRhamLieDeriv_mvPolynomialFormBasis [LinearOrder σ] (hE : ∀ j, E (X j) = c j • X j)
    (x : (σ →₀ ℕ) × Finset σ) :
    E.deRhamLieDeriv E.D_apply_algebraMap_eq_zero (mvPolynomialFormBasis R σ x) =
      ((x.1.sum fun j k ↦ (k : R) * c j) + ∑ j ∈ x.2, c j) • mvPolynomialFormBasis R σ x := by
  have hsum : (x.2.sort.map c).sum = ∑ j ∈ x.2, c j := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq x.2 (· ≤ ·), Multiset.map_coe,
      Multiset.sum_coe]
  rw [mvPolynomialFormBasis_eq_smul_prod, Derivation.deRhamLieDeriv_smul,
    deRhamLieDeriv_prod_ι_D_X hE, derivation_monomial_of_X_eq_smul hE, hsum, add_smul, smul_assoc]
  module

end TauCeti.KaehlerDeRham
