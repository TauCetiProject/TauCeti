/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant

/-!
`TauCeti.Determinant.charCoeff_one_add_of_dim_eq_one` states that for a
dimension-one determinant, the first characteristic coefficient is additive.
-/

public section

namespace TauCeti.Determinant

/-- In dimension one, the first characteristic coefficient `Λ₁` of a sum is the sum
of the first characteristic coefficients. This is the dimension-one case of Amitsur's
formula ([Chenevier, *The p-adic analytic space of pseudocharacters of a profinite
group and pseudorepresentations over arbitrary rings*,
Lemma 1.12(ii)](https://arxiv.org/abs/0809.0415v2)). -/
theorem charCoeff_one_add_of_dim_eq_one {A R : Type*} [CommSemiring A] [Semiring R]
    [Algebra A R] (D : Determinant A R 1) (x y : R) :
    D.charCoeff 1 (x + y) = D.charCoeff 1 x + D.charCoeff 1 y := by
  have hadd : D.toLaw.ground (x + y) = D.toLaw.ground x + D.toLaw.ground y := by
    simpa only [PolynomialLaw.IsHomogeneousOfDegree.coe_toLinearMap] using
      map_add D.isHomogeneousOfDegree.toLinearMap x y
  simpa only [charCoeff_dim, ground_toLaw] using hadd

end TauCeti.Determinant
