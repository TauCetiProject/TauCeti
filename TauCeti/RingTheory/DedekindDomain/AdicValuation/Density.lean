/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Density of a field in its adic completion, with precision

Let `K` be the fraction field of a Dedekind domain `R`, and let `v` be a height-one prime of `R`.
Mathlib proves that `K` is dense in the completion `K_v`. This file gives the quantitative form:
every element of `K_v` is approximated by an element of `K` to any prescribed integer precision.
The corresponding statement for `R` and the ring of integers `𝒪_v` is
`IsDedekindDomain.HeightOneSpectrum.exists_valued_sub_le`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_valued_sub_algebraMap_le`: an element of `K_v` is
  approximated by an element of `K` to any integer precision.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

open WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **`K` is dense in `K_v`, with precision.** Every element of the completion of `K` at `v` is
approximated by an element of `K` to any prescribed integer precision `N`, which may be negative. -/
theorem exists_valued_sub_algebraMap_le (v : HeightOneSpectrum R) (x : v.adicCompletion K) (N : ℤ) :
    ∃ c : K, Valued.v (x - algebraMap K (v.adicCompletion K) c) ≤ exp (-N) := by
  -- Multiply `x` by an element `a` of `K` of valuation `exp (-k)` to make it integral.
  let k : ℤ := log (Valued.v x)
  obtain ⟨a, ha⟩ := v.valuation_surjective K (exp (-k))
  have hva : Valued.v (algebraMap K (v.adicCompletion K) a) = exp (-k) := by
    rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation']
    exact ha
  have ha0 : algebraMap K (v.adicCompletion K) a ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (hva ▸ exp_ne_zero)
  have hxa : Valued.v (x * algebraMap K (v.adicCompletion K) a) ≤ 1 := by
    rw [map_mul, hva]
    by_cases hx : Valued.v x = 0
    · simp [hx]
    · rw [← exp_log hx, ← exp_add, add_neg_cancel, exp_zero]
  -- An element `r` of `R` approximates the product, and `r / a` approximates `x`.
  obtain ⟨r, hr⟩ := v.exists_valued_sub_le (K := K)
    ⟨x * algebraMap K (v.adicCompletion K) a, (mem_adicCompletionIntegers R K v).mpr hxa⟩
    (N + k).toNat
  refine ⟨algebraMap R K r / a, ?_⟩
  have h : x - algebraMap K (v.adicCompletion K) (algebraMap R K r / a) =
      (x * algebraMap K (v.adicCompletion K) a - algebraMap R (v.adicCompletion K) r) /
        algebraMap K (v.adicCompletion K) a := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply R K (v.adicCompletion K), sub_div,
      mul_div_cancel_right₀ _ ha0]
  have hk := Int.self_le_toNat (N + k)
  rw [h, map_div₀, hva]
  calc _ ≤ exp (-((N + k).toNat : ℤ)) / exp (-k) := by
        gcongr
        exact zero_le
    _ ≤ exp (-N) := by rw [← exp_sub, exp_le_exp]; omega

end IsDedekindDomain.HeightOneSpectrum

end
