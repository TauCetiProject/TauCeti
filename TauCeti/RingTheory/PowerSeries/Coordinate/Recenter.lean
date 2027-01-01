/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
public import TauCeti.RingTheory.PowerSeries.Diagonal
public import TauCeti.RingTheory.PowerSeries.Translation
import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Recentred formal coordinates

A formal coordinate `φ` vanishes at the origin. At a nearby point `w` of the formal disc the
corresponding coordinate is `t ↦ φ(w + t) - φ(w)`. For a variable point `w` this is a formal
coordinate with coefficients in `R⟦w⟧`, the recentred coordinate
`TauCeti.FormalCoordinate.recenter φ`. Its linear coefficient is the derivative `φ'(w)`, and its
value at `w = 0` is `φ`.

Substituting `t = z - w` gives the factorization `φ(z) - φ(w) = (z - w) Δφ(w, z)`, where the divided
difference `Δφ = PowerSeries.dividedDifference φ` is a unit of `R⟦w⟧⟦z⟧`. This factorization moves
the expansions of `(φ(z) - φ(w))ⁿ`, for `n : ℤ`, in the regions `|z| > |w|` and `|w| > |z|` back to
those of `(z - w)ⁿ`.

## Main definitions

* `TauCeti.FormalCoordinate.recenter`: the coordinate `φ(w + t) - φ(w)` over `R⟦w⟧`.

## Main results

* `TauCeti.FormalCoordinate.val_linearCoeff_recenter`: its linear coefficient is `φ'`.
* `TauCeti.FormalCoordinate.map_constantCoeff_recenter`: its value at `w = 0` is `φ`.
* `TauCeti.FormalCoordinate.map_recenter`: recentring commutes with base change.
* `TauCeti.FormalCoordinate.recenter_homothety`: homotheties are their own recentred coordinates.
* `TauCeti.FormalCoordinate.recenter_mul`: the chain rule for recentred coordinates.
* `TauCeti.FormalCoordinate.toPowerSeries_recenter_eq_X_mul`: the recentred coordinate in terms of
  the divided difference of `φ`.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §6.5, where the
  recentred coordinate is denoted `ρ_z`.
-/

public section

noncomputable section

open PowerSeries
open scoped PowerSeries

namespace TauCeti.FormalCoordinate

variable {R : Type*} [CommRing R]

/-- The Taylor coefficients of `f(w + t) - f(w)` are the Hasse derivatives of positive order. -/
private theorem coeff_diagonalTaylor_map_C_sub_C (f : R⟦X⟧) (j : ℕ) :
    coeff j (diagonalTaylor (PowerSeries.map C f - C f)) =
      hasseDeriv j f - if j = 0 then f else 0 := by
  rw [map_sub, diagonalTaylor_C, map_sub, coeff_diagonalTaylor_map_C, coeff_C]

/-- **The recentred coordinate** `φ(w + t) - φ(w)`, a formal coordinate in `t` with coefficients in
`R⟦w⟧`. -/
def recenter (φ : FormalCoordinate R) : FormalCoordinate R⟦X⟧ where
  toPowerSeries := diagonalTaylor (PowerSeries.map C φ.toPowerSeries - C φ.toPowerSeries)
  constantCoeff_toPowerSeries := by
    simp
  isUnit_coeff_one := by
    simpa [coeff_diagonalTaylor_map_C_sub_C] using φ.isUnit_derivative_toPowerSeries

/-- The series of the recentred coordinate is the diagonal Taylor expansion of `φ(z) - φ(w)`. -/
@[simp]
theorem toPowerSeries_recenter (φ : FormalCoordinate R) : φ.recenter.toPowerSeries =
    diagonalTaylor (PowerSeries.map C φ.toPowerSeries - C φ.toPowerSeries) := (rfl)

/-- The linear coefficient of the recentred coordinate is the derivative of the coordinate. -/
theorem val_linearCoeff_recenter (φ : FormalCoordinate R) :
    (φ.recenter.linearCoeff : R⟦X⟧) = PowerSeries.derivative φ.toPowerSeries := by
  rw [val_linearCoeff, toPowerSeries_recenter, coeff_diagonalTaylor_map_C_sub_C,
    hasseDeriv_one_apply, ite_eq_right one_ne_zero, sub_zero]

/-- The recentred coordinate at the origin `w = 0` is the coordinate itself. -/
@[simp]
theorem map_constantCoeff_recenter (φ : FormalCoordinate R) :
    FormalCoordinate.map (constantCoeff (R := R)) φ.recenter = φ := by
  refine FormalCoordinate.ext (PowerSeries.ext fun j ↦ ?_)
  rw [toPowerSeries_map, coeff_map, toPowerSeries_recenter, coeff_diagonalTaylor_map_C_sub_C,
    map_sub, ← coeff_zero_eq_constantCoeff_apply, coeff_hasseDeriv]
  split_ifs with hj <;> simp [hj]

/-- Recentring commutes with base change of the coefficients. -/
@[simp]
theorem map_recenter {S : Type*} [CommRing S] (f : R →+* S) (φ : FormalCoordinate R) :
    FormalCoordinate.map (PowerSeries.map f) φ.recenter = (FormalCoordinate.map f φ).recenter := by
  have hC : PowerSeries.map (PowerSeries.map f) (PowerSeries.map C φ.toPowerSeries) =
      PowerSeries.map C (PowerSeries.map f φ.toPowerSeries) := by
    ext1 k
    simp
  refine FormalCoordinate.ext ?_
  rw [toPowerSeries_map, toPowerSeries_recenter, toPowerSeries_recenter, map_diagonalTaylor,
    map_sub, map_C, toPowerSeries_map, hC]

/-- A homothety is linear, so the recentred coordinate is the same homothety. -/
@[simp]
theorem recenter_homothety (u : Rˣ) :
    (homothety u).recenter = homothety (Units.map (C : R →+* R⟦X⟧) u) := by
  refine FormalCoordinate.ext ?_
  rw [toPowerSeries_recenter, toPowerSeries_homothety, toPowerSeries_homothety, smul_eq_C_mul]
  simp [smul_eq_C_mul, mul_add]

/-- The identity coordinate `z` is its own recentred coordinate. -/
@[simp]
theorem recenter_one : (1 : FormalCoordinate R).recenter = 1 := by
  simpa using recenter_homothety (1 : Rˣ)

/-- **The chain rule for recentred coordinates.** The recentred coordinate of `φ ∘ ψ` at `w` is the
composite of the recentred coordinates of `φ` at `ψ(w)` and of `ψ` at `w`. -/
theorem recenter_mul (φ ψ : FormalCoordinate R) : (φ * ψ).recenter =
    FormalCoordinate.map (ψ.substAlgEquiv : R⟦X⟧ →+* R⟦X⟧) φ.recenter * ψ.recenter := by
  let σ : R⟦X⟧ →+* R⟦X⟧ := ψ.substAlgEquiv
  let Ψ : R⟦X⟧⟦X⟧ →+* R⟦X⟧⟦X⟧ := ψ.recenter.substAlgEquiv
  have hσ (f : R⟦X⟧) : σ f = ψ.substAlgEquiv f := congrFun (RingHom.coe_coe _) f
  have hΨ (F : R⟦X⟧⟦X⟧) : Ψ F =
      ψ.recenter.substAlgEquiv F := congrFun (RingHom.coe_coe _) F
  have hΨC (f : R⟦X⟧) : Ψ (C f) = C f := by rw [hΨ, substAlgEquiv_C]
  have hΨX : Ψ X = diagonalTaylor (PowerSeries.map C ψ.toPowerSeries) - C ψ.toPowerSeries := by
    rw [hΨ, substAlgEquiv_X, toPowerSeries_recenter, map_sub, diagonalTaylor_C]
  have hσX : σ X = ψ.toPowerSeries := by rw [hσ, substAlgEquiv_X]
  have hσC (r : R) : σ (C r) = C r := by rw [hσ, substAlgEquiv_C]
  -- Both sides of the chain rule are Taylor expansions of ring homomorphisms in `f = φ`.
  have key : diagonalTaylor.symm.toRingHom.comp (Ψ.comp
      ((PowerSeries.map σ).comp (diagonalTaylor.toRingHom.comp (PowerSeries.map C)))) =
      (PowerSeries.map C).comp σ := by
    refine ringHom_ext_of_mem (I := Ideal.span {X}) ?_ ?_ ?_
    · ext1 r
      simp [hΨC, hσC]
    · simp [hΨC, hΨX, hσX]
    · simp [hΨC, hΨX, hσX, Ideal.mem_span_singleton, X_dvd_iff]
  have key' (f : R⟦X⟧) : Ψ (PowerSeries.map σ (diagonalTaylor (PowerSeries.map C f))) =
      diagonalTaylor (PowerSeries.map C (σ f)) := by
    simpa using congr(diagonalTaylor ($key f))
  have hφ : σ φ.toPowerSeries = (φ * ψ).toPowerSeries := by
    rw [hσ, substAlgEquiv_apply, toPowerSeries_mul]
  have hmul : (FormalCoordinate.map σ φ.recenter * ψ.recenter).toPowerSeries =
      Ψ (PowerSeries.map σ φ.recenter.toPowerSeries) := by
    rw [hΨ, substAlgEquiv_apply, toPowerSeries_mul, toPowerSeries_map]
  ext1
  rw [hmul, toPowerSeries_recenter, toPowerSeries_recenter, ← hφ]
  simp [hΨC, ← key']

/-- **The recentred coordinate and divided differences.** As `φ(z) - φ(w) = (z - w) Δφ(w, z)` with
the divided difference `Δφ`, the recentred coordinate is `t Δφ(w, w + t)`. -/
theorem toPowerSeries_recenter_eq_X_mul (φ : FormalCoordinate R) :
    φ.recenter.toPowerSeries = X * diagonalTaylor (dividedDifference φ.toPowerSeries) := by
  rw [toPowerSeries_recenter, ← neg_sub, ← C_X_sub_X_mul_dividedDifference, ← neg_mul, neg_sub,
    map_mul, map_sub, diagonalTaylor_X, diagonalTaylor_C, add_sub_cancel_right]

end TauCeti.FormalCoordinate
