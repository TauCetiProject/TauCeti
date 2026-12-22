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
    ∃ c : K, Valued.v (x - algebraMap K (v.adicCompletion K) c) ≤ exp (-N) :=
  -- The elements of `K_v` that approximate `x` to precision `N` form an open set containing `x`.
  (denseRange_algebraMap (K := K) v).exists_mem_open
    ((v.isOpen_setOf_valued_le (K := K) (γ := exp (-N)) exp_ne_zero).preimage
      (continuous_sub_left x)) ⟨x, by simp⟩

end IsDedekindDomain.HeightOneSpectrum

end
