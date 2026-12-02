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
    [Field K] [Algebra R K] [FaithfulSMul R K] (a : R) {d : R} (hd : d ≠ 0) :
    denIdeal K (algebraMap R K a / algebraMap R K d) * (span {a} ⊔ span {d}) = span {d} := by
  have htop : denIdeal K (0 : K) = (⊤ : Ideal R) := by
    rw [denIdeal_def, Submodule.colon_singleton_zero]
  obtain rfl | ha := eq_or_ne a 0
  · rw [map_zero, zero_div, htop, ← Ideal.one_eq_top, one_mul]
    simp
  have hinj := FaithfulSMul.algebraMap_injective R K
  have hdk : algebraMap R K d ≠ 0 := (hinj.ne hd).trans_eq (map_zero _)
  have hD : denIdeal K (algebraMap R K a / algebraMap R K d) = (span {d}).colon {a} := by
    ext r
    simp only [mem_denIdeal_iff, Submodule.mem_colon_singleton, smul_eq_mul, mem_span_singleton']
    constructor
    · rintro ⟨s, hs⟩
      rw [← mul_div_assoc, div_eq_iff hdk, ← map_mul, ← map_mul] at hs
      exact ⟨s, (hinj hs).symm⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, by rw [← mul_div_assoc, div_eq_iff hdk, ← map_mul, ← map_mul, hs]⟩
  apply mul_left_cancel₀ (a := span {a}) (by simp [ha])
  rw [← mul_assoc, hD, ← inf_span_singleton_eq_span_singleton_mul_colon,
    mul_comm _ (span {a} ⊔ span {d}), inf_comm]
  exact sup_mul_inf _ _

end Algebra
