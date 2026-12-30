/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Kaehler.MvPolynomial

/-!
# Algebraic de Rham coordinate formulas over multivariate polynomial algebras

Over a multivariate polynomial ring `MvPolynomial σ R` (for an arbitrary, possibly infinite
variable set `σ`), the universal Kähler differential `D R (MvPolynomial σ R) p` expands in terms
of formal partial derivatives (`KaehlerDifferential.mvPolynomial_D_apply_eq_sum_vars`). This file
transfers those coordinate formulas to the algebraic exterior derivative
`TauCeti.KaehlerDeRham.extDeriv` on `ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]`.
It also records the monomial `R`-basis of that exterior algebra.

## Main definitions

* `TauCeti.KaehlerDeRham.mvPolynomialFormBasis`: for a linearly ordered `σ`, the `R`-basis of
  monomial forms `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`, indexed by `(σ →₀ ℕ) × Finset σ`.

## Main results

* `TauCeti.KaehlerDeRham.extDeriv_algebraMap_mvPolynomial_eq_sum_vars`:
  `d p = ∑ i ∈ p.vars, MvPolynomial.pderiv i p • ι (D (X i))` for arbitrary `σ`.
* `TauCeti.KaehlerDeRham.extDeriv_algebraMap_mvPolynomial`:
  `d p = ∑ i : σ, MvPolynomial.pderiv i p • ι (D (X i))` when `[Fintype σ]`.
* `TauCeti.KaehlerDeRham.extDeriv_smul_eq_sum_vars_of_extDeriv_eq_zero`:
  for any closed form `x` (`extDeriv R (MvPolynomial σ R) x = 0`),
  `d (p • x) = ∑ j ∈ p.vars, MvPolynomial.pderiv j p • (ι (D (X j)) * x)`.
* `TauCeti.KaehlerDeRham.restrictScalarsIntegerGrading_mvPolynomial_eq_bot_of_card_lt`: for finite
  `σ`, there are no forms of degree above the number of variables.
* `TauCeti.KaehlerDeRham.mvPolynomialFormBasis_eq_smul_prod`: the monomial basis form of index
  `(a, s)` as `X ^ a` times a product of coordinate differentials.
* `TauCeti.KaehlerDeRham.mvPolynomialFormBasis_zero`: the basis form of index `(0, ∅)` is `1`.
-/

public section

namespace TauCeti.KaehlerDeRham

variable {R σ : Type*} [CommRing R]

/-- Over a multivariate polynomial ring `MvPolynomial σ R` (with `σ` possibly infinite), the
algebraic exterior derivative of a polynomial `p` is the finite sum over `p.vars` of its formal
partial derivatives wedged with the coordinate differentials `D (X i)`. -/
theorem extDeriv_algebraMap_mvPolynomial_eq_sum_vars (p : MvPolynomial σ R) :
    extDeriv R (MvPolynomial σ R)
        (algebraMap (MvPolynomial σ R) (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R])
          p) =
      ∑ i ∈ p.vars,
        MvPolynomial.pderiv i p •
          ExteriorAlgebra.ι (MvPolynomial σ R)
            (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i)) := by
  rw [extDeriv_algebraMap, KaehlerDifferential.mvPolynomial_D_apply_eq_sum_vars, map_sum]
  simp only [LinearMap.map_smul]

/-- Over a multivariate polynomial ring on a finite variable set `σ`, the exterior derivative of `p`
is `∑ i : σ, MvPolynomial.pderiv i p • ι (D (X i))`. -/
theorem extDeriv_algebraMap_mvPolynomial [Fintype σ] (p : MvPolynomial σ R) :
    extDeriv R (MvPolynomial σ R)
        (algebraMap (MvPolynomial σ R) (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R])
          p) =
      ∑ i : σ,
        MvPolynomial.pderiv i p •
          ExteriorAlgebra.ι (MvPolynomial σ R)
            (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i)) := by
  rw [extDeriv_algebraMap, KaehlerDifferential.mvPolynomial_D_apply, map_sum]
  simp only [LinearMap.map_smul]

/-- Coordinate formula for `extDeriv` on `p • x` for any closed form `x`
(`extDeriv R (MvPolynomial σ R) x = 0`) over `MvPolynomial σ R`, valid without finiteness
hypotheses on `σ`. -/
theorem extDeriv_smul_eq_sum_vars_of_extDeriv_eq_zero (p : MvPolynomial σ R)
    {x : ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]}
    (hx : extDeriv R (MvPolynomial σ R) x = 0) :
    extDeriv R (MvPolynomial σ R) (p • x) =
      ∑ j ∈ p.vars,
        MvPolynomial.pderiv j p •
          (ExteriorAlgebra.ι (MvPolynomial σ R)
              (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X j)) * x) := by
  rw [extDeriv_smul, hx, smul_zero, add_zero, ← extDeriv_algebraMap,
    extDeriv_algebraMap_mvPolynomial_eq_sum_vars, Finset.sum_mul]
  simp only [smul_mul_assoc]

/-- The de Rham algebra of a polynomial ring on a finite variable set `σ` vanishes in degrees above
the number of variables. -/
theorem restrictScalarsIntegerGrading_mvPolynomial_eq_bot_of_card_lt [Finite σ] {p : ℤ}
    (hp : Nat.card σ < p) :
    ExteriorAlgebra.restrictScalarsIntegerGrading R (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R] p =
      ⊥ :=
  ExteriorAlgebra.restrictScalarsIntegerGrading_eq_bot_of_span_eq_top_of_card_lt _
    (KaehlerDifferential.mvPolynomialBasis R σ).span_eq hp

variable (R σ) [LinearOrder σ]

/-- The monomial `R`-basis of the de Rham complex of `MvPolynomial σ R`: the basis vector of index
`(a, s)` is the monomial form `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`, where `s = {s₁ < ⋯ < sₖ}`. -/
noncomputable def mvPolynomialFormBasis :
    Module.Basis ((σ →₀ ℕ) × Finset σ) R
      (ExteriorAlgebra (MvPolynomial σ R) Ω[MvPolynomial σ R⁄R]) :=
  (MvPolynomial.basisMonomials σ R).smulTower
    (KaehlerDifferential.mvPolynomialBasis R σ).ExteriorAlgebra

variable {R σ}

/-- The basis vector of `mvPolynomialFormBasis` of index `(a, s)` is
`X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`, with `dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` the exterior basis vector of `s`. -/
@[simp]
theorem mvPolynomialFormBasis_apply (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialFormBasis R σ x = MvPolynomial.monomial x.1 (1 : R) •
      (KaehlerDifferential.mvPolynomialBasis R σ).ExteriorAlgebra x.2 := by
  rw [mvPolynomialFormBasis, Module.Basis.smulTower_apply, MvPolynomial.coe_basisMonomials]

/-- The basis vector of `mvPolynomialFormBasis` of index `(a, s)` is the monomial `X ^ a` times the
product of the coordinate differentials `dX_j`, taken over `s` in increasing order. -/
theorem mvPolynomialFormBasis_eq_smul_prod (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialFormBasis R σ x = MvPolynomial.monomial x.1 (1 : R) •
      (x.2.sort.map fun j ↦ ExteriorAlgebra.ι (MvPolynomial σ R)
        (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X j))).prod := by
  rw [mvPolynomialFormBasis_apply, Module.Basis.exteriorAlgebra_eq_prod_map_sort, List.map_map]
  simp [Function.comp_def]

/-- The basis vector of `mvPolynomialFormBasis` of index `(0, ∅)` is the unit form `1`. -/
theorem mvPolynomialFormBasis_zero : mvPolynomialFormBasis R σ (0, ∅) = 1 := by
  simp [mvPolynomialFormBasis_apply, Module.Basis.exteriorAlgebra_eq_prod_map_sort]

/-- The basis vector of `mvPolynomialFormBasis` of index `(a, ∅)` is the `0`-form `X ^ a`. -/
theorem mvPolynomialFormBasis_empty (a : σ →₀ ℕ) :
    mvPolynomialFormBasis R σ (a, ∅) =
      algebraMap (MvPolynomial σ R) _ (MvPolynomial.monomial a (1 : R)) := by
  simp [mvPolynomialFormBasis_apply, Module.Basis.exteriorAlgebra_eq_prod_map_sort,
    Algebra.algebraMap_eq_smul_one]

/-- The basis vector of `mvPolynomialFormBasis` of index `(a, {i})` is the `1`-form
`X ^ a • dX_i`. -/
theorem mvPolynomialFormBasis_singleton (a : σ →₀ ℕ) (i : σ) :
    mvPolynomialFormBasis R σ (a, {i}) = MvPolynomial.monomial a (1 : R) •
      ExteriorAlgebra.ι (MvPolynomial σ R)
        (KaehlerDifferential.D R (MvPolynomial σ R) (MvPolynomial.X i)) := by
  simp

/-- Every basis vector `mvPolynomialFormBasis R σ (a, s)` is homogeneous of degree `s.card`. -/
theorem mvPolynomialFormBasis_mem_exteriorPower (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialFormBasis R σ x ∈ ⋀[MvPolynomial σ R]^(x.2.card) Ω[MvPolynomial σ R⁄R] := by
  rw [mvPolynomialFormBasis_apply]
  exact Submodule.smul_mem _ _
    (_root_.ExteriorAlgebra.basis_mem_exteriorPower (KaehlerDifferential.mvPolynomialBasis R σ) x.2)

end TauCeti.KaehlerDeRham
