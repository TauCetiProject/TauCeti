/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.FractionalIdeal.Operations

import TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Basic
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction

/-!
# Hilbert's Theorem 90 for fractional ideals

Let `σ` be a ring automorphism of a Dedekind domain `R` with fraction field `K`. If the product
`J · σ J ⋯ σ ^ (n - 1) J` of an invertible fractional ideal `J` is `1` for some `n ≠ 0`, then
`J = σ I / I` for an invertible fractional ideal `I`. If `σ ^ n = 1`, the converse holds. The proof
passes to divisors, where `σ` permutes the height-one primes.

## Main results

* `FractionalIdeal.exists_ringEquivOfRingEquiv_div_eq_of_prod_eq_one`: a fractional ideal whose
  first `n ≠ 0` conjugates have product `1` is a quotient `σ I / I`.
* `FractionalIdeal.exists_ringEquivOfRingEquiv_div_eq_iff_prod_eq_one`: Hilbert 90 for ideals,
  an equivalence when `σ ^ n = 1` and `n ≠ 0`.
-/

public section

open IsDedekindDomain TauCeti.AlgebraicGeometry.WeilDivisor MonoidAlgebra Representation
open scoped nonZeroDivisors Pointwise

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- If the product of the conjugates `σ ^ i J`, `i < n`, of an invertible fractional ideal `J` is
`1` for some `n ≠ 0`, then `J = σ I / I` for an invertible fractional ideal `I`. -/
theorem exists_ringEquivOfRingEquiv_div_eq_of_prod_eq_one (σ : R ≃+* R) {n : ℕ} (hn : n ≠ 0)
    {J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∏ i ∈ Finset.range n,
      Units.mapEquiv (ringEquivOfRingEquiv K K (σ ^ i)).toMulEquiv J = 1) :
    ∃ I : (FractionalIdeal R⁰ K)ˣ,
      Units.mapEquiv (ringEquivOfRingEquiv K K σ).toMulEquiv I / I = J := by
  -- the divisor of an ideal, as an element of the permutation module on the height-one primes
  let d : Additive (FractionalIdeal R⁰ K)ˣ ≃+ ℤ[HeightOneSpectrum R] :=
    (fractionalIdealDivisorAddEquiv R K).trans (coeffLinearEquiv ℤ).symm.toAddEquiv
  have hd (τ : RingAut R) (I : (FractionalIdeal R⁰ K)ˣ) :
      d (Additive.ofMul (Units.mapEquiv (ringEquivOfRingEquiv K K τ).toMulEquiv I)) =
        ofMulAction ℤ (RingAut R) (HeightOneSpectrum R) τ (d (Additive.ofMul I)) := by
    have hτ : ⇑(HeightOneSpectrum.equivOfRingEquiv τ) = (τ • · :
        HeightOneSpectrum R → HeightOneSpectrum R) :=
      funext (HeightOneSpectrum.equivOfRingEquiv_toRingEquiv τ)
    simp only [d, AddEquiv.trans_apply, fractionalIdealDivisorAddEquiv_apply,
      fractionalIdealDivisor_ringEquivOfRingEquiv K, pushforward_apply, hτ]
    -- what is left is the definition of `ofMulAction`: `mapDomain (τ • ·)` on the coefficients
    rfl
  have hsum := congrArg (fun I => d (Additive.ofMul I)) h
  simp only [ofMul_prod, map_sum, hd, ofMul_one, map_zero] at hsum
  obtain ⟨w, hw⟩ := mem_range_ofMulAction_sub_id_of_sum_pow_eq_zero (k := ℤ) (G := RingAut R) σ
    (n := n) (fun _ _ hab => nsmul_right_injective hn hab) hsum
  refine ⟨(d.symm w).toMul, Additive.ofMul.injective (d.injective ?_)⟩
  rw [ofMul_div, map_sub, hd, ofMul_toMul, d.apply_symm_apply]
  exact hw

/-- **Hilbert's Theorem 90 for fractional ideals.** Let `σ ^ n = 1` with `n ≠ 0`. An invertible
fractional ideal `J` is of the form `σ I / I` if and only if the product of its conjugates
`σ ^ i J`, `i < n`, is `1`. -/
theorem exists_ringEquivOfRingEquiv_div_eq_iff_prod_eq_one {σ : R ≃+* R} {n : ℕ} (hn : n ≠ 0)
    (hσ : σ ^ n = 1) {J : (FractionalIdeal R⁰ K)ˣ} :
    (∃ I : (FractionalIdeal R⁰ K)ˣ,
      Units.mapEquiv (ringEquivOfRingEquiv K K σ).toMulEquiv I / I = J) ↔
      ∏ i ∈ Finset.range n,
        Units.mapEquiv (ringEquivOfRingEquiv K K (σ ^ i)).toMulEquiv J = 1 := by
  refine ⟨?_, exists_ringEquivOfRingEquiv_div_eq_of_prod_eq_one σ hn⟩
  rintro ⟨I, rfl⟩
  -- the product telescopes, since `σ ^ i (σ I) = σ ^ (i + 1) I`
  have hstep (i : ℕ) : Units.mapEquiv (ringEquivOfRingEquiv K K (σ ^ i)).toMulEquiv
      (Units.mapEquiv (ringEquivOfRingEquiv K K σ).toMulEquiv I) =
        Units.mapEquiv (ringEquivOfRingEquiv K K (σ ^ (i + 1))).toMulEquiv I := by
    refine Units.ext ?_
    rw [pow_succ]
    exact (ringEquivOfRingEquiv_trans_apply K K K σ (σ ^ i) _).symm
  simp only [map_div, hstep]
  rw [Finset.prod_range_div
    (fun i => Units.mapEquiv (ringEquivOfRingEquiv K K (σ ^ i)).toMulEquiv I), hσ, pow_zero,
    div_self']

end FractionalIdeal
