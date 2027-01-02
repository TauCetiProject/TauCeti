/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Integral
import TauCeti.RingTheory.HahnSeries.PowerSeries
import Mathlib.Algebra.Polynomial.Basis
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Derivative

/-!
# Transcendence of the formal exponential

Over a commutative `ℚ`-algebra `R`, the exponentials `exp (aᵢ X)` with pairwise distinct frequencies
`aᵢ` are linearly independent over `R[X]`: the terms `pᵢ(X) exp (aᵢ X)` of a relation lie in
distinct generalized eigenspaces of formal differentiation, so they vanish separately. The
frequencies are taken in a domain `k` over which `R` is a torsion-free algebra, for instance
`k = ℚ`, or `k = R` if `R` is a domain. With the frequencies `0, 1, 2, …`
this gives the transcendence of the formal exponential over `R[X]`. Passing to Laurent series over a
field gives transcendence over the rational function field by clearing denominators.

## Main results

* `PowerSeries.linearIndependent_rescale_exp`: linear independence of exponentials over `R[X]`.
* `PowerSeries.transcendental_exp`, `PowerSeries.transcendental_coe_exp`: transcendence of the
  formal exponential.
-/

public section

open Polynomial Module

namespace PowerSeries

variable {k R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Linear independence of exponentials.** Let `R` be a commutative `ℚ`-algebra that is a
torsion-free algebra over a domain `k`. For pairwise distinct `aᵢ ∈ k` the power series `exp (aᵢ X)`
are linearly independent over `R[X]`. -/
theorem linearIndependent_rescale_exp [CommRing k] [IsDomain k] [Algebra k R]
    [IsTorsionFree k R] {ι : Type*} {a : ι → k} (ha : Function.Injective a) :
    LinearIndependent R[X] fun i ↦ rescale (algebraMap k R (a i)) (exp R) := by
  let D := (derivative (R := R)).toLinearMap.restrictScalars k
  have hind := (End.independent_maxGenEigenspace D).comp ha
  refine linearIndependent_iff'.mpr fun s p hp i hi ↦ ?_
  have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind s
    (fun i ↦ (p i : R⟦X⟧) * rescale (algebraMap k R (a i)) (exp R))
    (fun i _ ↦ (p i).coe_mul_rescale_exp_mem_maxGenEigenspace (a i))
    (by simpa [Algebra.smul_def, algebraMap_apply'] using hp) i hi
  exact coe_eq_zero_iff.mp (((isUnit_exp R).map _).mul_left_eq_zero.mp h)

/-- The formal exponential is transcendental over the polynomial ring in its parameter. -/
theorem transcendental_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    Transcendental R[X] (exp R) := by
  refine transcendental_iff_injective.mpr <| LinearMap.injective_of_linearIndependent
    (f := (Polynomial.aeval (exp R) : R[X][X] →ₐ[R[X]] R⟦X⟧).toLinearMap)
    (basisMonomials R[X]).span_eq ?_
  simpa [Function.comp_def, coe_basisMonomials, aeval_monomial, exp_pow_eq_rescale_exp] using
    linearIndependent_rescale_exp (R := R) (Nat.cast_injective (R := ℚ))

open scoped LaurentSeries RatFunc

/-- As a Laurent series, the formal exponential is transcendental over the rational functions. -/
theorem transcendental_coe_exp (K : Type*) [Field K] [CharZero K] :
    Transcendental (RatFunc K) (exp K : K⸨X⸩) :=
  (IsFractionRing.isAlgebraic_iff K[X] (RatFunc K) K⸨X⸩).not.mp <|
    (transcendental_algebraMap_iff (R := K[X]) (S := K⟦X⟧) (A := K⸨X⸩)
      (IsFractionRing.injective _ _)).mpr (transcendental_exp K)

end PowerSeries
