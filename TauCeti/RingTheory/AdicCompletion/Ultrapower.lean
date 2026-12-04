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

Criterion for the principal-adic completion of an ultrapower `(u : Filter ℕ).Germ R` of a
`PreValuationRing` along an ultrafilter `u ≤ Filter.atTop` to be an integral domain and a
`PreValuationRing` (hence a `ValuationRing`).

## Main results

* `AdicCompletion.isDomain_ultrafilter_germ`: for an `a`-regular `PreValuationRing` `R` with
  `¬ a ∣ 1` and an ultrafilter `u ≤ Filter.atTop` on `ℕ`, the `(a)`-adic completion of
  `(u : Filter ℕ).Germ R` is an integral domain and a `PreValuationRing`.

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

/-- For any `a`-torsion-free `PreValuationRing` `R` with `¬ a ∣ 1` and any ultrafilter `u` on `ℕ`
with `(u : Filter ℕ) ≤ Filter.atTop`, the `(a)`-adic completion of `(u : Filter ℕ).Germ R` is an
integral domain and a `PreValuationRing` (hence a `ValuationRing`). -/
theorem isDomain_ultrafilter_germ [PreValuationRing R] {a : R}
    (hreg : IsSMulRegular R a) (hnu : ¬ a ∣ 1) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    IsDomain (AdicCompletion (Ideal.span {(Filter.Germ.const (l := (u : Filter ℕ)) a)})
      ((u : Filter ℕ).Germ R)) ∧
    PreValuationRing (AdicCompletion (Ideal.span {(Filter.Germ.const (l := (u : Filter ℕ)) a)})
      ((u : Filter ℕ).Germ R)) := by
  let a' : (u : Filter ℕ).Germ R := Filter.Germ.const a
  have : IsPrecomplete (Ideal.span {a'}) ((u : Filter ℕ).Germ R) :=
    Filter.Germ.isPrecomplete_span_singleton_of_le_atTop hu a'
  have hreg' : IsSMulRegular ((u : Filter ℕ).Germ R) a' :=
    (IsRegular.germ_const (l := (u : Filter ℕ))
      ⟨hreg, fun _ _ h ↦ hreg (by simpa [mul_comm] using h)⟩).left
  have hnu' : ¬ a' ∣ 1 := by
    rintro ⟨g, hg⟩
    obtain ⟨f, rfl⟩ := Quotient.exists_rep g
    obtain ⟨k, hk⟩ := (Filter.Germ.coe_eq.mp hg).exists
    exact hnu ⟨f k, by simpa using hk⟩
  exact ⟨isDomain_of_preValuationRing hreg' hnu',
    preValuationRing_of_isPrecomplete (Ideal.span {a'})⟩

end AdicCompletion
