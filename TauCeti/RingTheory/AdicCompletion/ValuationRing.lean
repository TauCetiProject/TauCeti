/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.SpanSingleton

/-!
# Adic completions of pre-valuation rings

This file provides the `PreValuationRing` instance for the `I`-adic completion of a
`PreValuationRing` `R` in two cases: `R` is `I`-adically precomplete, or `I` is principal.

## Main results

* `AdicCompletion.preValuationRing_of_isPrecomplete`: instance showing the `I`-adic completion of
  an `I`-adically precomplete `PreValuationRing` is a `PreValuationRing`.
* `AdicCompletion.exists_associated_algebraMap`: if `R` is a `PreValuationRing`, every nonzero
  element of the `(t)`-adic completion of `R` is associated to an element of `R`.
* `AdicCompletion.preValuationRing_span_singleton`: instance showing the `(t)`-adic completion of a
  `PreValuationRing` is a `PreValuationRing`.

## Provenance

`AdicCompletion.preValuationRing_of_isPrecomplete` is adapted and generalized from
`New.Variety.isCell_principalCompletion` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of
[grh-lean](https://github.com/lsernau/grh-lean)
(commit `b504dd34faadc6232ff7f2655016741b82a431ec`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Ideal

namespace AdicCompletion

variable {R : Type*} [CommRing R]

/-- The `I`-adic completion of an `I`-adically precomplete `PreValuationRing` is a
`PreValuationRing`. -/
instance preValuationRing_of_isPrecomplete [PreValuationRing R] (I : Ideal R)
    [IsPrecomplete I R] : PreValuationRing (AdicCompletion I R) :=
  (algebraMap_surjective I).preValuationRing (algebraMap R (AdicCompletion I R)).toMulHom

section SpanSingleton

variable [PreValuationRing R] {t : R}

/-- If divisibility in `R` is total, every nonzero element of the `(t)`-adic completion of `R` is
associated to an element of `R`. -/
theorem exists_associated_algebraMap {x : AdicCompletion (span {t}) R} (hx : x ≠ 0) :
    ∃ a : R, Associated (algebraMap R _ a) x := by
  obtain ⟨n, hn⟩ : ∃ n, ¬algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ x := by
    by_contra! h
    exact hx (IsHausdorff.eq_zero_of_forall_pow_dvd (algebraMap R _ t) h)
  obtain ⟨a, s, hs⟩ := exists_algebraMap_pow_dvd_sub x (n + 1)
  obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a (t ^ n)
  · have hu : IsUnit (algebraMap R (AdicCompletion (span {t}) R) t * (algebraMap R _ c * s) + 1) :=
      Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson _ (mem_span_singleton_self _)) _
    refine ⟨a, hu.unit, ?_⟩
    have hc' := congrArg (algebraMap R (AdicCompletion (span {t}) R)) hc
    rw [map_mul, map_pow] at hc'
    rw [IsUnit.unit_spec]
    linear_combination -hs + algebraMap R (AdicCompletion (span {t}) R) t * s * hc'
  · refine (hn ?_).elim
    have h₁ : algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ algebraMap R _ a :=
      algebraMap_pow_dvd_algebraMap_iff.mpr ⟨c, hc.symm⟩
    have h₂ : algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ x - algebraMap R _ a :=
      (pow_dvd_pow _ n.le_succ).trans ⟨s, hs⟩
    simpa using dvd_add h₂ h₁

/-- If divisibility in `R` is total, then it is total in the `(t)`-adic completion of `R`. -/
instance preValuationRing_span_singleton : PreValuationRing (AdicCompletion (span {t}) R) where
  cond' x y := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, .inr (mul_zero y)⟩
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, .inl (mul_zero x)⟩
    obtain ⟨a, ha⟩ := exists_associated_algebraMap hx
    obtain ⟨b, hb⟩ := exists_associated_algebraMap hy
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a b
    · obtain ⟨d, hd⟩ := (ha.dvd_iff_dvd_left.mp
        ((map_dvd (algebraMap R (AdicCompletion (span {t}) R)) ⟨c, hc.symm⟩))).trans hb.dvd
      exact ⟨d, .inl hd.symm⟩
    · obtain ⟨d, hd⟩ := (hb.dvd_iff_dvd_left.mp
        ((map_dvd (algebraMap R (AdicCompletion (span {t}) R)) ⟨c, hc.symm⟩))).trans ha.dvd
      exact ⟨d, .inr hd.symm⟩

end SpanSingleton

end AdicCompletion
