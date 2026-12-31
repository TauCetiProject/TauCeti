/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.FormalFlow
public import TauCeti.RingTheory.DifferentialPolynomial.Basic
public import TauCeti.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.Derivation.MapCoeffs
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Differential polynomials and families of power series

Let `k` be a commutative `ℚ`-algebra. A family `y : ι → R⟦X⟧` of power series over a commutative
`k`-algebra `R` is the same as an `R`-valued point of the algebra of differential polynomials: the
point sends `P` to the constant coefficient of the value `P(y)`. The generic family is the family of
the Taylor expansions `∑ₙ yⱼ⁽ⁿ⁾ Xⁿ / n!` of the indeterminates. Its point is the identity
(`TauCeti.DifferentialPolynomial.lift_formalTaylor`), and every family `y` is the image of the
generic one under its point (`TauCeti.DifferentialPolynomial.map_formalTaylor_X`).

This file describes vector fields in the same way. A derivation `D` of the differential polynomials
is determined by its coefficientwise action on the generic family, and all families of power series
occur (`TauCeti.DifferentialPolynomial.existsUnique_mapCoeffsPowerSeries_formalTaylor_eq`). If a
derivation of `R` acts on a family `y` as a combination of such vector fields, then it acts in this
way on the values of all differential polynomials
(`Derivation.apply_constantCoeff_lift_eq_sum`).

## Main results

* `TauCeti.DifferentialPolynomial.lift_formalTaylor`: substitution of the generic family is the
  Taylor expansion.
* `TauCeti.DifferentialPolynomial.map_formalTaylor`: the Taylor expansion at a point.
* `TauCeti.DifferentialPolynomial.existsUnique_mapCoeffsPowerSeries_formalTaylor_eq`: derivations as
  families of power series.
* `Derivation.apply_constantCoeff_lift_eq_sum`: the chain rule.
-/

public section

namespace TauCeti.DifferentialPolynomial

open MvPolynomial
open scoped PowerSeries

variable {k ι : Type*} [CommRing k] [Algebra ℚ k]

/-- Substitution of the Taylor expansions of the indeterminates is the Taylor expansion. -/
@[simp]
theorem lift_formalTaylor (P : DifferentialPolynomial k ι) :
    lift (PowerSeries.derivative.restrictScalars k)
      (fun j ↦ (deriv k ι).formalTaylor (X (j, 0))) P = (deriv k ι).formalTaylor P :=
  (DFunLike.congr_fun (eq_lift (φ := (deriv k ι).formalTaylor)
    (fun P ↦ (Derivation.derivative_formalTaylor _ P).symm) fun _ ↦ rfl) P).symm

section Point

variable {R : Type*} [CommRing R] [Algebra k R]

/-- **The Taylor expansion at a point.** For a family `y` of power series over `R`, the point
`P ↦ P(y)(0)` of the algebra of differential polynomials carries the Taylor expansion of `P` to
`P(y)`. -/
@[simp]
theorem map_formalTaylor (y : ι → R⟦X⟧) (P : DifferentialPolynomial k ι) :
    PowerSeries.mapAlgHom ((PowerSeries.constantCoeffAlgHom k).comp
      (lift (PowerSeries.derivative.restrictScalars k) y)) ((deriv k ι).formalTaylor P) =
        lift (PowerSeries.derivative.restrictScalars k) y P := by
  let := Algebra.compHom R (algebraMap ℚ k)
  have hcomp : (((PowerSeries.constantCoeffAlgHom k).comp
      (lift (PowerSeries.derivative.restrictScalars k) y) : DifferentialPolynomial k ι →ₐ[k] R) :
        DifferentialPolynomial k ι →+* R) = PowerSeries.constantCoeff.comp
          (lift (PowerSeries.derivative.restrictScalars k) y :
            DifferentialPolynomial k ι →+* R⟦X⟧) :=
    RingHom.ext fun Q ↦ by simp
  rw [PowerSeries.mapAlgHom_apply, hcomp, PowerSeries.map_comp, RingHom.comp_apply,
    Derivation.map_formalTaylor _ (PowerSeries.derivative : Derivation R R⟦X⟧ R⟦X⟧)]
  · exact PowerSeries.map_constantCoeff_formalTaylor_derivative _
  · intro P
    simp

/-- A family of power series is the image of the family of the Taylor expansions of the
indeterminates under its point. -/
theorem map_formalTaylor_X (y : ι → R⟦X⟧) (j : ι) :
    PowerSeries.mapAlgHom ((PowerSeries.constantCoeffAlgHom k).comp
      (lift (PowerSeries.derivative.restrictScalars k) y)) ((deriv k ι).formalTaylor (X (j, 0))) =
        y j := by
  simp

end Point

/-- **Derivations as families of power series.** For every family `g` of power series over the
differential polynomials there is exactly one derivation whose coefficientwise extension carries the
Taylor expansion of the indeterminate `yⱼ` to `g j`, for all `j`. -/
theorem existsUnique_mapCoeffsPowerSeries_formalTaylor_eq
    (g : ι → (DifferentialPolynomial k ι)⟦X⟧) :
    ∃! D : Derivation k (DifferentialPolynomial k ι) (DifferentialPolynomial k ι),
      ∀ j, D.mapCoeffsPowerSeries ((deriv k ι).formalTaylor (X (j, 0))) = g j := by
  have hcoeff (D : Derivation k (DifferentialPolynomial k ι) (DifferentialPolynomial k ι)) (j : ι)
      (n : ℕ) : PowerSeries.coeff n (D.mapCoeffsPowerSeries ((deriv k ι).formalTaylor (X (j, 0)))) =
        (n.factorial : ℚ)⁻¹ • D (X (j, n)) := by
    rw [Derivation.coeff_mapCoeffsPowerSeries, Derivation.coeff_formalTaylor, map_rat_smul,
      iterate_deriv_X, zero_add]
  have hn (n : ℕ) : (n.factorial : ℚ) ≠ 0 := mod_cast n.factorial_ne_zero
  refine ⟨mkDerivation k fun p ↦ (p.2.factorial : ℚ) • PowerSeries.coeff p.2 (g p.1), fun j ↦ ?_,
    fun D hD ↦ derivation_ext fun ⟨j, n⟩ ↦ ?_⟩
  · ext1 n
    rw [hcoeff, mkDerivation_X, inv_smul_smul₀ (hn n)]
  · rw [mkDerivation_X, ← hD, hcoeff, smul_inv_smul₀ (hn n)]

/-- **The chain rule.** Let `y` be a family of power series over `R` and let `∂` be a derivation
of `R`. If the coefficientwise action of `∂` on `y` is the value at the point of `y` of a
combination `∑ c i • D i` of derivations of the differential polynomials, then the same combination
computes the derivative along `∂` of the value at this point of every differential polynomial. -/
theorem _root_.Derivation.apply_constantCoeff_lift_eq_sum {R : Type*} [CommRing R] [Algebra k R]
    {y : ι → R⟦X⟧} (E : Derivation k R R) {κ : Type*} (s : Finset κ) (c : κ → R)
    (D : κ → Derivation k (DifferentialPolynomial k ι) (DifferentialPolynomial k ι))
    (h : ∀ j, E.mapCoeffsPowerSeries (y j) = ∑ i ∈ s, PowerSeries.C (c i) *
      PowerSeries.mapAlgHom ((PowerSeries.constantCoeffAlgHom k).comp
        (lift (PowerSeries.derivative.restrictScalars k) y))
          ((D i).mapCoeffsPowerSeries ((deriv k ι).formalTaylor (X (j, 0)))))
    (P : DifferentialPolynomial k ι) :
    E (PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars k) y P)) =
      ∑ i ∈ s, c i * PowerSeries.constantCoeff
        (lift (PowerSeries.derivative.restrictScalars k) y (D i P)) := by
  let := Algebra.compHom R (algebraMap ℚ k)
  induction P using MvPolynomial.induction_on with
  | C a => simp [derivation_C, PowerSeries.algebraMap_apply]
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P p hP =>
    have hp : E (PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars k) y
        (X p))) = ∑ i ∈ s, c i * PowerSeries.constantCoeff
          (lift (PowerSeries.derivative.restrictScalars k) y (D i (X p))) := by
      obtain ⟨j, n⟩ := p
      have hn : (n.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (mod_cast n.factorial_ne_zero)
      have hy := congrArg (PowerSeries.coeff n) (h j)
      nth_rw 1 [← map_formalTaylor_X (k := k) y j] at hy
      simp only [Derivation.coeff_mapCoeffsPowerSeries, PowerSeries.mapAlgHom_apply,
        PowerSeries.coeff_map, RingHom.coe_coe, map_sum, PowerSeries.coeff_C_mul,
        Derivation.coeff_formalTaylor, map_rat_smul, iterate_deriv_X, zero_add, mul_smul_comm,
        ← Finset.smul_sum] at hy
      simpa using smul_right_injective _ hn hy
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hP, hp, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

end TauCeti.DifferentialPolynomial
