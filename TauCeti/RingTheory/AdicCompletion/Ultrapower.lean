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
`PreValuationRing` to be an integral domain and (when `α = ℕ` and `u ≤ Filter.atTop`) a
`PreValuationRing`.

## Main results

* `AdicCompletion.isDomain_ultrafilter_germ`: for an `a`-regular `PreValuationRing` `R` with
  `¬ a ∣ 1` and any ultrafilter `u`, the `(a)`-adic completion of `(u : Filter α).Germ R` is an
  integral domain.
* `AdicCompletion.preValuationRing_ultrafilter_germ`: for a `PreValuationRing` `R`, an ultrafilter
  `u ≤ Filter.atTop` on `ℕ`, and any germ `t : (u : Filter ℕ).Germ R`, the `(t)`-adic completion of
  `(u : Filter ℕ).Germ R` is a `PreValuationRing`.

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
  have hreg' : IsSMulRegular ((u : Filter α).Germ R) (Filter.Germ.const a) :=
    isLeftRegular_iff.mp
      (IsRegular.germ_const (l := (u : Filter α))
        (isLeftRegular_iff_isRegular.mp (isLeftRegular_iff.mpr hreg))).left
  have hnu' : ¬ (Filter.Germ.const (l := (u : Filter α)) a) ∣ 1 :=
    mt (Filter.Germ.const_dvd_const_iff (l := (u : Filter α)) (b := (1 : R))).mp hnu
  exact isDomain_of_preValuationRing hreg' hnu'

/-- For any `PreValuationRing` `R`, ultrafilter `u ≤ Filter.atTop` on `ℕ`, and germ
`t : (u : Filter ℕ).Germ R`, the `(t)`-adic completion of `(u : Filter ℕ).Germ R` is a
`PreValuationRing`. -/
theorem preValuationRing_ultrafilter_germ [PreValuationRing R] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) (t : (u : Filter ℕ).Germ R) :
    PreValuationRing (AdicCompletion (Ideal.span {t}) ((u : Filter ℕ).Germ R)) :=
  have : IsPrecomplete (Ideal.span {t}) ((u : Filter ℕ).Germ R) :=
    Filter.Germ.isPrecomplete_span_singleton_of_le_atTop hu t
  inferInstance

end AdicCompletion
