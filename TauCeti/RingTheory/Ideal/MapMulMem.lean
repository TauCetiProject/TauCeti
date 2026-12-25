/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Products carried into an ideal by a ring homomorphism

Let `φ : R →+* B` be a ring homomorphism into a commutative ring `B`, let `I : Ideal B`, and let
`f : B`. These lemmas combine single membership statements `φ r * f ∈ I` into membership of
richer products, using only the ideal and ring-homomorphism structure (no multivariate-polynomial
structure, despite the application below instantiating `φ` at `MvPolynomial.C`):

* `TauCeti.map_prod_sub_prod_mul_mem`: if `φ (β i) * f ∈ I` for every `i`, then
  `φ (∏ k, (value k - β (g k)) - ∏ k, value k) * f ∈ I`. Quotienting by `(I.colon {f}).comap φ`
  turns each `β i` into zero, so the product-difference vanishes there.
* `TauCeti.map_smul_mul_pow_sub_mul_mem`: if `φ (δ₀ - algebraMap R T n₀) * f ∈ I` for a ring
  homomorphism `φ : T →+* B` out of an `R`-algebra `T`, then
  `φ ((c • (A * δ₀)) ^ m - (n₀ * c) ^ m • A ^ m) * f ∈ I`. The geometric-series divisibility
  `x - y ∣ x ^ m - y ^ m` exposes the factor `δ₀ - algebraMap R T n₀`.

## Provenance

The product-difference lemma is adapted from `New.Patching.BaseLevel.C_prod_sub_prod_mul_mem` in
`grh/src/New/Congruences/FirstOrder/AuxiliaryPrimeTie.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), abstracted from ideals of `MvPolynomial` and `C` to an
arbitrary ideal and ring homomorphism.
-/

public section

namespace TauCeti

/-- If `f : B` multiplies every `φ (β i)` into an ideal `I`, then it multiplies
`φ (∏ k, (value k - β (g k)) - ∏ k, value k)` into `I`, for any ring homomorphism `φ : R →+* B`. -/
theorem map_prod_sub_prod_mul_mem {R B ι K : Type*} [CommRing R] [CommRing B] [Fintype K]
    {I : Ideal B} (φ : R →+* B) (f : B) {β : ι → R}
    (hI : ∀ i : ι, φ (β i) * f ∈ I) (g : K → ι) (value : K → R) :
    φ (∏ k : K, (value k - β (g k)) - ∏ k : K, value k) * f ∈ I := by
  suffices h_mem : ∏ k : K, (value k - β (g k)) - ∏ k : K, value k ∈ (I.colon {f}).comap φ by
    simpa [Submodule.mem_colon_singleton] using h_mem
  have h_zero (i : ι) : Ideal.Quotient.mk ((I.colon {f}).comap φ) (β i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [Submodule.mem_colon_singleton] using hI i)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp [map_prod, h_zero]

/-- If `φ (δ₀ - algebraMap R T n₀) * f ∈ I` for a ring homomorphism `φ : T →+* B` out of an
`R`-algebra `T`, then for any `A : T`, `c : R`, and `m : ℕ`,
`φ ((c • (A * δ₀)) ^ m - (n₀ * c) ^ m • A ^ m) * f ∈ I`. -/
theorem map_smul_mul_pow_sub_mul_mem {R T B : Type*} [CommSemiring R] [CommRing T] [Algebra R T]
    [CommSemiring B] {I : Ideal B} (φ : T →+* B) (f : B) {A δ₀ : T} {n₀ : R}
    (hf : φ (δ₀ - algebraMap R T n₀) * f ∈ I) (c : R) (m : ℕ) :
    φ ((c • (A * δ₀)) ^ m - (n₀ * c) ^ m • A ^ m) * f ∈ I := by
  obtain ⟨v, hv⟩ := sub_dvd_pow_sub_pow (c • (A * δ₀)) ((n₀ * c) • A) m
  have hbase : c • (A * δ₀) - (n₀ * c) • A = (c • A) * (δ₀ - algebraMap R T n₀) := by
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [← smul_pow, hv, hbase, mul_assoc, mul_comm (δ₀ - algebraMap R T n₀), ← mul_assoc,
    map_mul, mul_assoc]
  exact I.mul_mem_left _ hf

end TauCeti
