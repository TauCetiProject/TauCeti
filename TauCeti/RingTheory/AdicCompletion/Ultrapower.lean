/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Valuation.ValuationRing

import TauCeti.Order.Filter.Germ
import TauCeti.Order.Filter.Germ.RingTheory
import TauCeti.RingTheory.AdicCompletion.ValuationRing

/-!
# Adic completions of ultrapowers of pre-valuation rings

Criteria for the principal-adic completion of an ultrapower `(u : Filter α).Germ R` of a
`PreValuationRing` to be an integral domain.

## Main results

* `AdicCompletion.isDomain_ultrafilter_germ`: for an `a`-regular `PreValuationRing` `R` with
  `¬ a ∣ 1` and any ultrafilter `u`, the `(a)`-adic completion of `(u : Filter α).Germ R` is an
  integral domain.

## Provenance

Adapted and generalized from `New.Variety.isCell_principalCompletion` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of
[grh-lean](https://github.com/lsernau/grh-lean)
(commit `b504dd34faadc6232ff7f2655016741b82a431ec`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter

namespace AdicCompletion

variable {R : Type*} [CommRing R]

/-- For any `a`-regular `PreValuationRing` `R` with `¬ a ∣ 1` and any ultrafilter `u`, the
`(a)`-adic completion of `(u : Filter α).Germ R` is an integral domain. -/
theorem isDomain_ultrafilter_germ {α : Type*} [PreValuationRing R] {a : R}
    (hreg : IsSMulRegular R a) (hnu : ¬ a ∣ 1) (u : Ultrafilter α) :
    IsDomain (AdicCompletion (Ideal.span {(Filter.Germ.const (l := (u : Filter α)) a)})
      ((u : Filter α).Germ R)) := by
  have ha : IsRegular a := by
    simpa [isLeftRegular_iff, ← isLeftRegular_iff_isRegular] using hreg
  have hreg' : IsSMulRegular ((u : Filter α).Germ R)
      (Germ.const (l := (u : Filter α)) a) := by
    simpa [isLeftRegular_iff, ← isLeftRegular_iff_isRegular] using
      ha.germ_const (l := (u : Filter α))
  have hnu' : ¬ (Filter.Germ.const (l := (u : Filter α)) a) ∣ 1 :=
    mt (Filter.Germ.const_dvd_const_iff (l := (u : Filter α)) (b := (1 : R))).mp hnu
  exact isDomain_of_preValuationRing hreg' hnu'

end AdicCompletion
