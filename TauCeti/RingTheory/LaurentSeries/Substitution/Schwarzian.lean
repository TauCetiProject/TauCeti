/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Schwarzian
public import TauCeti.RingTheory.LaurentSeries.Substitution.Form
import TauCeti.Algebra.Ring.Invertible

/-!
# The Schwarzian of a formal coordinate

Let `R` be a commutative ring in which `2` is invertible. The Schwarzian of a formal coordinate
`φ = a₁ X + a₂ X² + ⋯`, `a₁` a unit, is

`{φ, X} = φ'''/φ' - (3/2) (φ''/φ')²`

(`TauCeti.FormalCoordinate.schwarzian`). It is recorded as a Laurent series, for use with the
pullbacks `TauCeti.LaurentSeries.substFormEquiv n φ` of `n`-forms, but it has no pole
(`TauCeti.FormalCoordinate.schwarzian_eq_coe`). It is a cocycle for the pullback of quadratic
differentials: `{φ ∘ ψ, X} = {φ, X}(ψ) (ψ')² + {ψ, X}`.

## Main definitions

* `TauCeti.FormalCoordinate.schwarzian φ`: the Schwarzian of `φ`.

## Main results

* `TauCeti.FormalCoordinate.schwarzian_eq`: the formula in terms of the derivatives of `φ`.
* `TauCeti.FormalCoordinate.schwarzian_mul`, `TauCeti.FormalCoordinate.schwarzian_inv`: the
  Schwarzians of a composite and of an inverse.
* `TauCeti.FormalCoordinate.schwarzian_infinitesimal`: the Schwarzian of `X + e a`, `e² = 0`, is
  `e a'''`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.5.7.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries

namespace TauCeti.FormalCoordinate

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- The **Schwarzian** `{φ, X} = φ'''/φ' - (3/2) (φ''/φ')²` of a formal coordinate `φ`, as a Laurent
series. -/
noncomputable def schwarzian (φ : FormalCoordinate R) : R⸨X⸩ :=
  (laurentSeriesAlgebraDerivation R).schwarzian φ.derivativeUnit

theorem schwarzian_def (φ : FormalCoordinate R) :
    φ.schwarzian = (laurentSeriesAlgebraDerivation R).schwarzian φ.derivativeUnit := (rfl)

/-- The Schwarzian in terms of the first three derivatives of `φ`. -/
theorem schwarzian_eq (φ : FormalCoordinate R) :
    φ.schwarzian =
      (↑φ.derivativeUnit⁻¹ : R⸨X⸩) *
          (_root_.LaurentSeries.derivative R)^[3] (φ.toPowerSeries : R⸨X⸩) -
        HahnSeries.C (3 * ⅟(2 : R)) * ((↑φ.derivativeUnit⁻¹ : R⸨X⸩) *
          (_root_.LaurentSeries.derivative R)^[2] (φ.toPowerSeries : R⸨X⸩)) ^ 2 := by
  rw [schwarzian_def, Derivation.schwarzian_eq,
    invOf_eq_right_inv (two_mul_map_invOf_two (HahnSeries.C : R →+* R⸨X⸩)), map_mul, map_ofNat]
  simp only [laurentSeriesAlgebraDerivation_apply, val_derivativeUnit, Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply, id_eq]

/-- The Schwarzian of the identity coordinate vanishes. -/
@[simp]
theorem schwarzian_one : (1 : FormalCoordinate R).schwarzian = 0 := by
  rw [schwarzian_def, derivativeUnit_one, Derivation.schwarzian_one]

/-- **The composition law of the Schwarzian**: `{φ ∘ ψ, X} = {φ, X}(ψ) (ψ')² + {ψ, X}`. -/
theorem schwarzian_mul (φ ψ : FormalCoordinate R) :
    (φ * ψ).schwarzian = LaurentSeries.substFormEquiv 2 ψ φ.schwarzian + ψ.schwarzian := by
  have h := (laurentSeriesAlgebraDerivation R).schwarzian_map_mul (laurentSeriesAlgebraDerivation R)
    (σ := (LaurentSeries.substAlgEquiv ψ : R⸨X⸩ →+* R⸨X⸩)) (v := ψ.derivativeUnit)
    (fun b ↦ by
      rw [laurentSeriesAlgebraDerivation_apply, laurentSeriesAlgebraDerivation_apply,
        RingHom.coe_coe, LaurentSeries.derivative_substAlgEquiv, val_derivativeUnit, mul_comm])
    φ.derivativeUnit
  rw [schwarzian_def, derivativeUnit_mul, LaurentSeries.substFormEquiv_apply, zpow_ofNat,
    Units.val_pow_eq_pow_val, mul_comm (LaurentSeries.substAlgEquiv ψ _)]
  exact h

/-- The Schwarzian of the compositional inverse of `φ`. -/
theorem schwarzian_inv (φ : FormalCoordinate R) :
    φ⁻¹.schwarzian = -LaurentSeries.substFormEquiv 2 φ⁻¹ φ.schwarzian := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← schwarzian_mul, mul_inv_cancel, schwarzian_one]

/-- The Schwarzian of a formal coordinate has no pole: it is the Schwarzian of the power series
`φ'`, along the derivation `d/dX` of `R⟦X⟧`. -/
theorem schwarzian_eq_coe [Invertible (2 : R⟦X⟧)] (φ : FormalCoordinate R) {u : R⟦X⟧ˣ}
    (hu : (u : R⟦X⟧) = d⁄dX φ.toPowerSeries) :
    φ.schwarzian = ((d⁄dX : Derivation R R⟦X⟧ R⟦X⟧).schwarzian u : R⟦X⟧) := by
  have h : φ.derivativeUnit = Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) u :=
    Units.ext <| by simp [hu, PowerSeries.coe_derivative]
  rw [schwarzian_def, h]
  exact ((d⁄dX : Derivation R R⟦X⟧ R⟦X⟧).map_schwarzian (laurentSeriesAlgebraDerivation R)
    (fun f ↦ by
      rw [laurentSeriesAlgebraDerivation_apply, PowerSeries.coe_derivative]) u).symm

/-- The Schwarzian of a formal coordinate is a power series. -/
theorem schwarzian_mem_range (φ : FormalCoordinate R) :
    φ.schwarzian ∈ (ofPowerSeries ℤ R).range := by
  have hu : IsUnit (d⁄dX φ.toPowerSeries) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative]
    simpa using φ.isUnit_coeff_one
  let _ : Invertible (2 : R⟦X⟧) :=
    (Invertible.map (PowerSeries.C : R →+* R⟦X⟧) 2).copy 2 (map_ofNat _ 2).symm
  exact ⟨_, (φ.schwarzian_eq_coe hu.unit_spec).symm⟩

/-- The Schwarzian is natural in the coefficient ring. -/
theorem mapRingHom_schwarzian {S : Type*} [CommRing S] [Invertible (2 : S)] (σ : R →+* S)
    (φ : FormalCoordinate R) :
    mapRingHom σ φ.schwarzian = (map σ φ).schwarzian := by
  rw [schwarzian_def, schwarzian_def, ← map_derivativeUnit]
  exact (laurentSeriesAlgebraDerivation R).map_schwarzian (laurentSeriesAlgebraDerivation S)
    (fun f ↦ by
      rw [laurentSeriesAlgebraDerivation_apply, laurentSeriesAlgebraDerivation_apply,
        _root_.LaurentSeries.derivative_mapRingHom]) φ.derivativeUnit

/-- The Schwarzian of the linear coordinate `a X` vanishes. -/
@[simp]
theorem schwarzian_homothety (a : Rˣ) : (homothety a).schwarzian = 0 := by
  refine Derivation.schwarzian_eq_zero_of_apply_eq_zero _ ?_
  rw [laurentSeriesAlgebraDerivation_apply, val_derivativeUnit, ← PowerSeries.coe_derivative,
    ← PowerSeries.coe_derivative, toPowerSeries_homothety]
  simp

/-- The Schwarzian of the infinitesimal coordinate change `X + e a`, `e² = 0`, is `e a'''`. -/
theorem schwarzian_infinitesimal {e : R} (he : e ^ 2 = 0) {a : R⟦X⟧}
    (ha : e * constantCoeff a = 0) :
    (infinitesimal e he a ha).schwarzian =
      HahnSeries.C e * (_root_.LaurentSeries.derivative R)^[3] (a : R⸨X⸩) := by
  refine (Derivation.schwarzian_of_val_eq_one_add _ (e := HahnSeries.C e)
    (w := _root_.LaurentSeries.derivative R (a : R⸨X⸩)) (by rw [← map_pow, he, map_zero]) ?_
    (LaurentSeries.val_derivativeUnit_infinitesimal he ha)).trans ?_
  · rw [laurentSeriesAlgebraDerivation_apply, ← PowerSeries.coe_C, ← PowerSeries.coe_derivative]
    simp
  · rw [laurentSeriesAlgebraDerivation_apply, laurentSeriesAlgebraDerivation_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]

end TauCeti.FormalCoordinate
