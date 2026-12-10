/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.RingTheory.Localization.DenIdeal
import TauCeti.RingTheory.Ideal.Colon

/-!
# Cancelling a denominator ideal in a Dedekind domain

If `a / d` is a fraction over a Dedekind domain, its denominator ideal removes the common
ideal factor of `a` and `d` from the principal ideal `(d)`. This allows its absolute norm to
be computed without choosing a principal generator of the denominator ideal.
-/

public section

namespace Algebra

open Ideal

/-- The denominator ideal of `a / d` multiplied by the ideal `(a, d)` is `(d)`. -/
theorem denIdeal_div_mul_sup_span_singleton {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Semifield K] [Algebra R K] [FaithfulSMul R K] (a : R) {d : R} (hd : d ≠ 0) :
    denIdeal K (algebraMap R K a / algebraMap R K d) * (span {a} ⊔ span {d}) = span {d} := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  apply mul_left_cancel₀ (a := span {a}) (by simp [ha])
  rw [denIdeal_div_eq_colon a hd]
  calc
    _ = (span {a} ⊔ span {d}) * (span {a} * (span {d}).colon {a}) := by ac_rfl
    _ = (span {a} ⊔ span {d}) * (span {a} ⊓ span {d}) := by
      rw [← inf_span_singleton_eq_span_singleton_mul_colon, inf_comm]
    _ = span {a} * span {d} := sup_mul_inf _ _

end Algebra
