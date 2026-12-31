/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Squares in adic completions

Let `v` be a nonzero prime of a Dedekind domain `R` with fraction field `K`. An element of the
completion `K_v` that is close enough to `1` is a square. Close enough means that the distance is
smaller than the absolute value of `4`, so this includes primes above `2`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isSquare_of_valued_sub_one_lt`: the local square theorem.
* `IsDedekindDomain.HeightOneSpectrum.isSquare_algebraMap_adicCompletion_of_valuation_sub_one_lt`:
  the local square theorem for elements of `K`.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §63A.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- **The local square theorem.** Let `v` be a nonzero prime of a Dedekind domain with fraction
field `K`. An element `a` of the completion `K_v` with `v (a - 1) < v 4` is a square. -/
theorem isSquare_of_valued_sub_one_lt {a : v.adicCompletion K}
    (ha : Valued.v (a - 1) < Valued.v (4 : v.adicCompletion K)) : IsSquare a := by
  have h4 : 0 < Valued.v (4 : v.adicCompletion K) := zero_le.trans_lt ha
  -- By Hensel's lemma `1 + 4 c` is a square for `c = (a - 1) / 4`, which lies in the maximal ideal.
  have hc : Valued.v ((a - 1) / 4) < 1 := by rwa [map_div₀, div_lt_one₀ h4]
  let c : v.adicCompletionIntegers K := ⟨(a - 1) / 4, hc.le⟩
  have hcm : c ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :=
    (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K) _))).mpr hc
  have h : a = 1 + 4 * (c : v.adicCompletion K) := by
    rw [mul_div_cancel₀ _ ((Valuation.ne_zero_iff _).mp h4.ne')]
    ring
  rw [h]
  simpa only [map_add, map_mul, map_one, map_ofNat, ValuationSubring.subtype_apply] using
    (TauCeti.HenselianRing.isSquare_one_add_four_mul_of_mem hcm).map
      (v.adicCompletionIntegers K).subtype

/-- **The local square theorem for elements of `K`.** An element `a` of the fraction field `K` with
`v (a - 1) < v 4` is a square in the completion at `v`. -/
theorem isSquare_algebraMap_adicCompletion_of_valuation_sub_one_lt {a : K}
    (ha : v.valuation K (a - 1) < v.valuation K 4) :
    IsSquare (algebraMap K (v.adicCompletion K) a) := by
  refine v.isSquare_of_valued_sub_one_lt ?_
  rwa [← map_one (algebraMap K (v.adicCompletion K)), ← map_sub,
    ← map_ofNat (algebraMap K (v.adicCompletion K)) 4, valuedAdicCompletion_algebraMap,
    valuedAdicCompletion_algebraMap]

end IsDedekindDomain.HeightOneSpectrum
