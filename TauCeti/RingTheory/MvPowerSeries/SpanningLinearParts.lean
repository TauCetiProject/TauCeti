/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Order
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Coefficient witnesses from spanning linear parts

If the linear parts of a family of series span scaled coordinate variables over a coefficient
ring, a polynomial in the series realizes any corresponding scaled monomial in its lowest
possible degree. Multiplying by an arbitrary series then contributes only its constant term
to that coefficient. For integral theta multipliers, this gives a norm-one coefficient in a
chosen multidegree when the coordinate scales and the theta product's constant term have norm one.

The theta application is `New.CMLattice.leastValLE_zero_of_span` in
[lsernau/grh-lean][short-proof], `New/Derivatives/Sharpness/LeastValuation.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

namespace MvPowerSeries

/-- Suppose the series `G j` have zero constant coefficient and their linear parts span
`s x • X x` over `A` for each variable occurring in `d`. There is a polynomial in the `G j`
over `A` whose product with `F` has coefficient `constantCoeff F * ∏ x, s x ^ d x`
at the multidegree `d`. -/
theorem exists_coeff_mul_aeval_eq_of_span_linearParts {A R ι σ : Type*}
    [CommSemiring A] [CommSemiring R] [Algebra A R] (F : MvPowerSeries σ R)
    {G : ι → MvPowerSeries σ R} (hG : ∀ j, constantCoeff (G j) = 0) (d : σ →₀ ℕ)
    {s : σ → R} (hspan : ∀ x ∈ d.support, s x • X x ∈
      Submodule.span A (Set.range fun j ↦ homogeneousComponent 1 (G j))) :
    ∃ P : MvPolynomial ι A, coeff d (F * MvPolynomial.aeval G P) =
      constantCoeff F * d.prod (fun x k ↦ s x ^ k) := by
  classical
  choose a ha using fun x hx ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan x hx)
  let c (x : σ) : ι →₀ A := if hx : x ∈ d.support then a x hx else 0
  let L (x : σ) : MvPolynomial ι A := (c x).sum fun j b ↦ b • MvPolynomial.X j
  let T (x : σ) : MvPowerSeries σ R := MvPolynomial.aeval G (L x)
  have hT (x : σ) : T x = (c x).sum (fun j b ↦ b • G j) := by
    simp [T, L, Finsupp.sum]
  have hT₀ (x : σ) : constantCoeff (T x) = 0 := by
    rw [hT]
    simp [Finsupp.sum, algebra_compatible_smul R, hG]
  have hT₁ (x : σ) (hx : x ∈ d.support) : homogeneousComponent 1 (T x) = s x • X x := by
    rw [hT]
    have hc : c x = a x hx := dite_eq_left hx
    rw [hc]
    simpa [Finsupp.sum, algebra_compatible_smul R] using ha x hx
  let P : MvPolynomial ι A := d.prod fun x k ↦ L x ^ k
  have hP : MvPolynomial.aeval G P = d.prod (fun x k ↦ T x ^ k) := by
    simp [P, T, Finsupp.prod]
  have hord := degree_le_order_prod_pow hT₀ d
  have hcomponent : homogeneousComponent d.degree (F * MvPolynomial.aeval G P) =
      C (constantCoeff F) * monomial d (d.prod fun x k ↦ s x ^ k) := by
    rw [hP, ← Nat.zero_add d.degree, homogeneousComponent_mul_of_le_order (by simp) hord,
      homogeneousComponent_zero, homogeneousComponent_degree_prod_pow hT₀]
    rw [monomial_eq d s]
    congr 1
    exact Finsupp.prod_congr fun x hx ↦ by rw [hT₁ x hx]
  exact ⟨P, by simpa [coeff_homogeneousComponent, coeff_C_mul] using congrArg (coeff d) hcomponent⟩

end MvPowerSeries
