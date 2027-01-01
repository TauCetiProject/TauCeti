/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-!
# Normalized evaluation in a homogeneous quotient

On the chart of a variable, evaluation at the coordinate ratios sends the entire homogeneous
ideal to the kernel of the map of degree-zero localizations induced by the quotient.
The proof adapts the argument by the Tau Ceti contributors in `aeval_awayCoord_eq_zero`
from `HomogeneousLocalization/Dehomogenization.lean`. Here we evaluate each homogeneous
component in the ambient chart before mapping to the quotient, for any index type.
-/

public section

open HomogeneousLocalization

namespace HomogeneousIdeal

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I R : Type*} [CommRing R]

/-- For a polynomial in a homogeneous ideal, evaluation at the ratios with denominator
`X i` vanishes after mapping to the corresponding chart of the quotient. -/
theorem map_quotientGradingMk_aeval_awayXRatio_eq_zero
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule I R))
    {p : MvPolynomial I R} (hpJ : p ∈ J.toIdeal) (i : I) :
    Away.map J.quotientGradingMk (MvPolynomial.X i)
      (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := R) i) p) = 0 := by
  -- Each homogeneous component gives a fraction with zero numerator in the quotient.
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hp := (MvPolynomial.mem_homogeneousSubmodule _ _).mp
    (MvPolynomial.homogeneousComponent_mem n p)
  rw [hp.aeval_awayXRatio, Away.map_mk, Away.mk]
  refine mk_eq_zero_of_num _ (Subtype.ext ?_)
  simp only [HomogeneousIdeal.quotientGradingMk_apply, ZeroMemClass.coe_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (MvPolynomial.homogeneousComponent_mem_of_mem J.isHomogeneous hpJ n)

end HomogeneousIdeal
