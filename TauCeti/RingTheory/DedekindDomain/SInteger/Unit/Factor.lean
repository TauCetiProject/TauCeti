/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SInteger.Power

import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

/-!
# `S`-integral factors of `S`-units

Let `R` be a Dedekind domain with fraction field `K` and `S` a set of height-one primes of `R`.
If a product of `S`-integers is an `S`-unit, then so is every factor: away from `S` each factor
has valuation at most `1` and the valuations multiply to `1`. With `Set.pow_mem_unit_iff`, the
same holds for every factor that occurs with a positive exponent in a product of powers.

This is how the values of the linear factors of a decomposable form at an `S`-integral point are
seen to be `S`-units once the value of the form is.

## Main results

* `Set.mem_unit_of_mul_mem_unit`: if `x` and `y` are `S`-integers and `x * y` is an `S`-unit, then
  `x` is an `S`-unit.
* `Set.mem_unit_of_prod_pow_mem_unit`: if every `f i` is an `S`-integer and `∏ i ∈ s, f i ^ e i`
  is an `S`-unit, then `f i` is an `S`-unit whenever `i ∈ s` and `e i ≠ 0`.
-/

public section

open IsDedekindDomain

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (S : Set (HeightOneSpectrum R)) {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An `S`-integral factor of an `S`-unit with `S`-integral cofactor is an `S`-unit. -/
theorem mem_unit_of_mul_mem_unit {x y : Kˣ} (hx : (x : K) ∈ S.integer K)
    (hy : (y : K) ∈ S.integer K) (hxy : x * y ∈ S.unit K) : x ∈ S.unit K := by
  refine (mem_unit_iff ..).mpr fun v hv ↦ eq_one_of_one_le_mul_left
    ((mem_integer_iff ..).mp hx v hv) ((mem_integer_iff ..).mp hy v hv) ?_
  rw [← map_mul, ← Units.val_mul, (mem_unit_iff ..).mp hxy v hv]

/-- If a product of powers of `S`-integers is an `S`-unit, then every factor that occurs with a
positive exponent is an `S`-unit. -/
theorem mem_unit_of_prod_pow_mem_unit {ι : Type*} {s : Finset ι} {f : ι → Kˣ} {e : ι → ℕ}
    (hf : ∀ i ∈ s, (f i : K) ∈ S.integer K) (h : ∏ i ∈ s, f i ^ e i ∈ S.unit K) {i : ι}
    (hi : i ∈ s) (hei : e i ≠ 0) : f i ∈ S.unit K := by
  classical
  have hint (j : ι) (hj : j ∈ s) : ((f j ^ e j : Kˣ) : K) ∈ S.integer K := by
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem (hf j hj) _
  rw [← Finset.mul_prod_erase s _ hi] at h
  refine (pow_mem_unit_iff S K hei).mp (mem_unit_of_mul_mem_unit S (hint i hi) ?_ h)
  rw [Units.coe_prod]
  exact prod_mem fun j hj ↦ hint j (Finset.mem_of_mem_erase hj)

end Set
