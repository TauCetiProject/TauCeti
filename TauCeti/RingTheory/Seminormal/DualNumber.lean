/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Seminormal.Cusp

/-!
# An equalizer with nonreduced codomain

The equalizer of evaluation at ε and at zero in the dual numbers is the subring
generated over the coefficient ring by X² and X³ (`Polynomial.eqLocus_aeval_eps_zero`).
For a nontrivial coefficient ring it fails to be seminormal
(`Polynomial.not_isSeminormalRing_eqLocus_aeval_eps_zero`). Over ℚ the source
polynomial ring is seminormal, so the example detects the need for reducedness
of the codomain.
-/

public section

namespace Polynomial

/-- Over a nontrivial ring the equalizer of evaluation at ε and at zero is not seminormal. -/
theorem not_isSeminormalRing_eqLocus_aeval_eps_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ TauCeti.IsSeminormalRing ((aeval (R := R) (DualNumber.eps : DualNumber R)).toRingHom.eqLocus
      (aeval (R := R) (0 : DualNumber R)).toRingHom) := by
  rw [eqLocus_aeval_eps_zero]
  -- Subalgebra.toCommRing is defined as S.toSubring.toCommRing, so the two rings
  -- agree definitionally for S = Algebra.adjoin R {X ^ 2, X ^ 3}.
  exact not_isSeminormalRing_adjoin_X_sq_X_pow_three R

end Polynomial
