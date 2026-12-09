/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished

/-!
# Distinguished polynomials as power series

A polynomial `g ∈ R[X]` distinguished at an ideal `I` is monic with all lower coefficients in
`I`, so its image in `(R ⧸ I)⟦X⟧` is `X ^ deg g`
(`Polynomial.IsDistinguishedAt.map_coe_eq_X_pow`). For a proper ideal `I` this rules out two
divisibilities in `R⟦X⟧`: no power of `g` is divisible by a constant from `I`, and `g` is not a
unit once its degree is positive. For an Eisenstein polynomial `E(u)` over `W(k)` with `I = (p)`
these say that `E(u)` is not a unit of `W(k)⟦u⟧` and that `p` divides no power of `E(u)`, since
`E(u) ≡ u ^ e` modulo `p`.

## Main results

* `Polynomial.IsDistinguishedAt.map_coe_eq_X_pow`: modulo `I`, the power series of `g` is
  `X ^ g.natDegree`.
* `Polynomial.IsDistinguishedAt.not_C_dvd_coe_pow`: for `a ∈ I` and `I ≠ ⊤`, the constant `a`
  divides no power of `g` in `R⟦X⟧`.
* `Polynomial.IsDistinguishedAt.not_isUnit_coe`: for `I ≠ ⊤` and `g` of positive degree, `g` is
  not a unit of `R⟦X⟧`.
-/

public section

open PowerSeries

namespace Polynomial.IsDistinguishedAt

variable {R : Type*} [CommRing R] {I : Ideal R} {g : R[X]}

/-- Modulo `I`, the power series of a polynomial distinguished at `I` is `X ^ g.natDegree`. -/
theorem map_coe_eq_X_pow (hg : g.IsDistinguishedAt I) :
    PowerSeries.map (Ideal.Quotient.mk I) (g : R⟦X⟧) = PowerSeries.X ^ g.natDegree := by
  rw [← Polynomial.polynomial_map_coe, hg.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X]

/-- For a proper ideal `I` and `a ∈ I`, the constant `a` divides no power of a polynomial
distinguished at `I` in `R⟦X⟧`: modulo `I` the power is a nonzero power of `X`. -/
theorem not_C_dvd_coe_pow (hg : g.IsDistinguishedAt I) (hI : I ≠ ⊤) {a : R} (ha : a ∈ I)
    (n : ℕ) : ¬ PowerSeries.C a ∣ (g : R⟦X⟧) ^ n := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  rintro ⟨q, hq⟩
  have h : (PowerSeries.X : (R ⧸ I)⟦X⟧) ^ (g.natDegree * n) = 0 := by
    simpa [hg.map_coe_eq_X_pow, Ideal.Quotient.eq_zero_iff_mem.mpr ha, ← pow_mul] using
      congrArg (PowerSeries.map (Ideal.Quotient.mk I)) hq
  simpa using congrArg (PowerSeries.coeff (g.natDegree * n)) h

/-- For a proper ideal `I`, a polynomial of positive degree distinguished at `I` is not a unit of
`R⟦X⟧`: modulo `I` it is a positive power of `X`. -/
theorem not_isUnit_coe (hg : g.IsDistinguishedAt I) (hI : I ≠ ⊤) (hd : 0 < g.natDegree) :
    ¬ IsUnit (g : R⟦X⟧) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  intro hu
  have h := (hu.map (PowerSeries.map (Ideal.Quotient.mk I))).map PowerSeries.constantCoeff
  rw [hg.map_coe_eq_X_pow, map_pow, PowerSeries.constantCoeff_X, zero_pow hd.ne'] at h
  exact not_isUnit_zero h

end Polynomial.IsDistinguishedAt
