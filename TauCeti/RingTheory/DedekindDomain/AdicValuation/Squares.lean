/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.Henselian.Basic

/-!
# Squares in adic completions

Let `v` be a nonzero prime of a Dedekind domain `R` with fraction field `K`. An element of `K` that
is close enough to `1` at `v` is a square in the completion `K_v`. Close enough means that the
distance is smaller than the absolute value of `4`, so this includes primes above `2`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isSquare_algebraMap_adicCompletion_of_valuation_sub_one_lt`:
  the local square theorem.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §63A.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- **The local square theorem.** Let `v` be a nonzero prime of a Dedekind domain with fraction
field `K`. An element `a` of `K` with `v (a - 1) < v 4` is a square in the completion at `v`. -/
theorem isSquare_algebraMap_adicCompletion_of_valuation_sub_one_lt {a : K}
    (ha : v.valuation K (a - 1) < v.valuation K 4) :
    IsSquare (algebraMap K (v.adicCompletion K) a) := by
  have h4 : 0 < v.valuation K 4 := zero_le.trans_lt ha
  -- By Hensel's lemma `1 + 4 c` is a square for `c = (a - 1) / 4`, which lies in the maximal ideal.
  have hc : Valued.v (algebraMap K (v.adicCompletion K) ((a - 1) / 4)) < 1 := by
    refine (v.valuedAdicCompletion_eq_valuation' ((a - 1) / 4)).trans_lt ?_
    rwa [map_div₀, div_lt_one₀ h4]
  let c : v.adicCompletionIntegers K := ⟨algebraMap K (v.adicCompletion K) ((a - 1) / 4), hc.le⟩
  have hcm : c ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :=
    (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K) _))).mpr hc
  convert (TauCeti.HenselianRing.isSquare_one_add_four_mul_of_mem hcm).map
    (v.adicCompletionIntegers K).subtype using 1
  have h : a = 1 + 4 * ((a - 1) / 4) := by
    rw [mul_div_cancel₀ _ ((Valuation.ne_zero_iff _).mp h4.ne')]
    ring
  conv_lhs => rw [h]
  rw [map_add, map_mul, map_one, map_ofNat, map_add, map_mul, map_one, map_ofNat]
  rfl

end IsDedekindDomain.HeightOneSpectrum
