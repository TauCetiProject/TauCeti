/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.ReesAlgebra.AnalyticSpread

import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded

/-!
# The analytic spread of the maximal ideal of a regular local ring

Let `(R, 𝔪)` be a regular local ring. The fibre cone of `𝔪` is the associated graded ring
`gr_𝔪 R`, a polynomial ring over the residue field in `dim R` variables, so `𝔪` has analytic
spread `dim R`. This is also the minimal number of generators of `𝔪`, so `𝔪` is a minimal reduction
of itself, that is, its only reduction. The residue field may be finite.

## Main results

* `TauCeti.IsRegularLocalRing.analyticSpread_maximalIdeal`: `𝔪` has analytic spread `dim R`.
* `TauCeti.IsRegularLocalRing.isReductionOf_maximalIdeal_iff`: the only reduction of `𝔪` is `𝔪`.
-/

public section

open _root_.IsLocalRing Ideal

namespace TauCeti.IsRegularLocalRing

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

variable (R) in
/-- The analytic spread of the maximal ideal of a regular local ring is the dimension of the
ring. -/
@[simp]
theorem analyticSpread_maximalIdeal : (maximalIdeal R).analyticSpread = ringKrullDim R := by
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  have hofList : ofList s.toList = maximalIdeal R := by simpa [ofList] using hspan
  let e := (associatedGradedEquiv hofList (by simp [hcard])).toRingEquiv.trans
    (ReesQuotient.equivAssociatedGraded (maximalIdeal R)).symm.toRingEquiv
  -- The Rees quotient of the maximal ideal is by definition its fibre cone.
  rw [analyticSpread_def, ← ringKrullDim_eq_of_ringEquiv e,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, ← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal, ← hcard]
  simp

/-- The maximal ideal of a regular local ring has no reduction other than itself. -/
@[simp]
theorem isReductionOf_maximalIdeal_iff {J : Ideal R} :
    J.IsReductionOf (maximalIdeal R) ↔ J = maximalIdeal R := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isReductionOf_refl _⟩
  have hm : (maximalIdeal R).FG := (maximalIdeal R).fg_of_isNoetherianRing
  exact ((isReductionOf_refl _).minimal_of_spanFinrank_le_analyticSpread hm hm
    (by rw [analyticSpread_maximalIdeal,
      _root_.IsRegularLocalRing.spanFinrank_maximalIdeal])).eq_of_le h h.le

end TauCeti.IsRegularLocalRing
