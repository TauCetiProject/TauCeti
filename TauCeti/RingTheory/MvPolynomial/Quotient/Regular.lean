/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.RingTheory.Ideal.Quotient.Regular
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic

/-!
# Regularity and divisibility saturation in polynomial quotients

If `r : R` is regular in `R` and `D : MvPolynomial σ R` maps to a regular element modulo `r`,
then divisibility by `D` in `MvPolynomial σ R` is saturated with respect to powers of `C r`
(`MvPolynomial.dvd_of_C_pow_mul_dvd_of_isRegular_map_quotient`).

## Main results

* `MvPolynomial.dvd_of_C_pow_mul_dvd_of_isRegular_map_quotient`: divisibility saturation from
  regularity modulo `r`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- If `D : MvPolynomial σ R` is regular modulo `r` and `r` is regular in `R`, then divisibility
by `D` is saturated with respect to `MvPolynomial.C (r ^ k)`. -/
theorem dvd_of_C_pow_mul_dvd_of_isRegular_map_quotient {r : R} (hr : IsRegular r)
    {D : MvPolynomial σ R}
    (hreg : IsRegular (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {r})) D)) :
    ∀ k : ℕ, ∀ f : MvPolynomial σ R, D ∣ C (r ^ k) * f → D ∣ f := by
  have hCr : IsRegular (C r : MvPolynomial σ R) := by
    rw [C_apply]
    exact hr.monomial
  let e : MvPolynomial σ (R ⧸ Ideal.span {r}) ≃+*
      MvPolynomial σ R ⧸ Ideal.span {C r} :=
    (quotientEquivQuotientMvPolynomial (Ideal.span {r}) (σ := σ)).toRingEquiv.trans
      (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton]))
  have heD : e (map (Ideal.Quotient.mk (Ideal.span {r})) D) =
      Ideal.Quotient.mk (Ideal.span {C r}) D := by
    simp [e]
  have hD' : IsRegular (Ideal.Quotient.mk (Ideal.span {C r}) D) := by
    rw [← heD]
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨x', rfl⟩ := e.surjective x
      obtain ⟨y', rfl⟩ := e.surjective y
      dsimp only at hxy
      rw [← map_mul, ← map_mul] at hxy
      exact congrArg e (hreg.left (e.injective hxy))
    · obtain ⟨x', rfl⟩ := e.surjective x
      obtain ⟨y', rfl⟩ := e.surjective y
      dsimp only at hxy
      rw [← map_mul, ← map_mul] at hxy
      exact congrArg e (hreg.right (e.injective hxy))
  intro k f hf
  rw [map_pow] at hf
  exact Ideal.dvd_of_pow_mul_dvd_of_isRegular_mk hCr hD' k f hf

end MvPolynomial
