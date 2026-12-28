/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Schwarzian
public import TauCeti.RingTheory.LaurentSeries.Substitution.Form
public import TauCeti.RingTheory.PowerSeries.Basic

import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic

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
* `TauCeti.FormalCoordinate.schwarzian_relativeLaurentSeriesDerivation`: the Schwarzian computed
  with the derivation `d/dX` over a base ring of the coefficients.
* `TauCeti.FormalCoordinate.schwarzian_mul`, `TauCeti.FormalCoordinate.schwarzian_inv`: the
  Schwarzians of a composite and of an inverse.
* `TauCeti.FormalCoordinate.schwarzian_eq_zero_of_three_eq_zero`: the Schwarzian vanishes in
  characteristic three.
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

section RestrictScalars

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- The Schwarzian may be computed with the relative derivation `d/dX` over a base ring `k` of the
coefficients. -/
@[simp]
theorem schwarzian_relativeLaurentSeriesDerivation (k : Type*) [CommRing k] [Algebra k R]
    (φ : FormalCoordinate R) :
    (relativeLaurentSeriesDerivation k R).schwarzian φ.derivativeUnit = φ.schwarzian := by
  simp [schwarzian_def, Derivation.schwarzian_def]

end RestrictScalars

/-- The Schwarzian in terms of the first three derivatives of `φ`. -/
theorem schwarzian_eq (φ : FormalCoordinate R) :
    φ.schwarzian =
      (↑φ.derivativeUnit⁻¹ : R⸨X⸩) *
          (_root_.LaurentSeries.derivative R)^[3] (φ.toPowerSeries : R⸨X⸩) -
        HahnSeries.C (3 * ⅟(2 : R)) * ((↑φ.derivativeUnit⁻¹ : R⸨X⸩) *
          (_root_.LaurentSeries.derivative R)^[2] (φ.toPowerSeries : R⸨X⸩)) ^ 2 := by
  rw [schwarzian_def, Derivation.schwarzian_eq, HahnSeries.invOf_ofNat, map_mul, map_ofNat]
  simp only [laurentSeriesAlgebraDerivation_apply, val_derivativeUnit, Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply, id_eq]

/-- The Schwarzian of the identity coordinate vanishes. -/
@[simp]
theorem schwarzian_one : (1 : FormalCoordinate R).schwarzian = 0 := by
  rw [schwarzian_def, derivativeUnit_one, Derivation.schwarzian_one]

/-- **The composition law of the Schwarzian**: `{φ ∘ ψ, X} = {φ, X}(ψ) (ψ')² + {ψ, X}`. -/
theorem schwarzian_mul (φ ψ : FormalCoordinate R) :
    (φ * ψ).schwarzian = LaurentSeries.substFormEquiv 2 ψ φ.schwarzian + ψ.schwarzian := by
  have hu : (φ * ψ).derivativeUnit =
      Units.map ((LaurentSeries.substAlgEquiv ψ : R⸨X⸩ →+* R⸨X⸩) : R⸨X⸩ →* R⸨X⸩)
        φ.derivativeUnit * ψ.derivativeUnit := by
    ext1
    simp [derivativeUnit_mul]
  rw [schwarzian_def, hu, Derivation.schwarzian_map_mul (laurentSeriesAlgebraDerivation R) _
      (fun f ↦ by rw [RingHom.coe_coe, ψ.laurentSeriesAlgebraDerivation_substAlgEquiv]),
    RingHom.coe_coe, ← schwarzian_def, ← schwarzian_def, LaurentSeries.substFormEquiv_apply,
    zpow_ofNat, Units.val_pow_eq_pow_val, mul_comm]

/-- The Schwarzian of the compositional inverse of `φ`. -/
theorem schwarzian_inv (φ : FormalCoordinate R) :
    φ⁻¹.schwarzian = -LaurentSeries.substFormEquiv 2 φ⁻¹ φ.schwarzian := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← schwarzian_mul, mul_inv_cancel, schwarzian_one]

/-- The Schwarzian of a formal coordinate has no pole: it is the Schwarzian of the power series
`φ'`, along the derivation `d/dX` of `R⟦X⟧`. -/
theorem schwarzian_eq_coe (φ : FormalCoordinate R) {u : R⟦X⟧ˣ}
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
    φ.schwarzian ∈ (ofPowerSeries ℤ R).range :=
  ⟨_, (φ.schwarzian_eq_coe φ.isUnit_derivative_toPowerSeries.unit_spec).symm⟩

/-- The Schwarzian is natural in the coefficient ring. -/
theorem mapRingHom_schwarzian {S : Type*} [CommRing S] [Invertible (2 : S)] (σ : R →+* S)
    (φ : FormalCoordinate R) :
    mapRingHom σ φ.schwarzian = (map σ φ).schwarzian := by
  rw [schwarzian_def, schwarzian_def, ← map_derivativeUnit, RingHom.toMonoidHom_eq_coe]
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

/-- In characteristic three every Schwarzian vanishes: a third derivative is divisible by `6`. -/
theorem schwarzian_eq_zero_of_three_eq_zero (h3 : (3 : R) = 0) (φ : FormalCoordinate R) :
    φ.schwarzian = 0 := by
  have h : (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧)^[3] φ.toPowerSeries = 0 := by
    have h6 : ((Nat.factorial 3 : ℕ) : R) = 0 := by
      rw [show Nat.factorial 3 = 2 * 3 by decide, Nat.cast_mul, Nat.cast_ofNat (n := 3), h3,
        mul_zero]
    rw [← PowerSeries.factorial_smul_hasseDeriv, ← Nat.cast_smul_eq_nsmul R, h6, zero_smul]
  rw [schwarzian_eq, h3, zero_mul, map_zero, zero_mul, sub_zero]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    ← PowerSeries.coe_derivative] at h ⊢
  rw [h, PowerSeries.coe_zero, mul_zero]

/-- The Schwarzian of the infinitesimal coordinate change `X + e a`, `e² = 0`, is `e a'''`. -/
@[simp]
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
