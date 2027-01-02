/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication

/-!
# Novikov series with exponents in `σ →₀ ℕ` are multivariate power series

Let `N : (σ →₀ ℕ) →+ ℝ` be a period map on the exponents of multivariate power series in the
variables `σ`. A Novikov series for `N` is a multivariate power series with finitely many exponents
below each period, and both semirings multiply by the same convolution. So the identity of
coefficient functions is an injective ring homomorphism `TauCeti.NovikovSeries.toMvPowerSeries` from
the Novikov series into `MvPowerSeries σ R`, and its image is the subsemiring of the power series
that satisfy this finiteness condition. The image is a proper subsemiring in general: for `N = 0` it
consists of the polynomials. Power series in one variable, with exponents in `ℕ`, are treated in
`TauCeti.NovikovSeries.toPowerSeries`.

## Main definitions

* `TauCeti.NovikovSeries.toMvPowerSeries`: the coefficient-preserving ring homomorphism from the
  Novikov series on `σ →₀ ℕ` to the multivariate power series.

## Main results

* `TauCeti.NovikovSeries.toMvPowerSeries_injective`: the comparison is injective.
* `TauCeti.NovikovSeries.mem_rangeS_toMvPowerSeries_iff`: a power series is in the image exactly
  when it has finitely many exponents below each period.
-/

public section

namespace TauCeti

namespace NovikovSeries

variable {R σ : Type*} [Semiring R] {N : (σ →₀ ℕ) →+ ℝ}

/-- The ring homomorphism from the Novikov series on `σ →₀ ℕ`, for any period map, to the
multivariate power series, which keeps every coefficient. -/
def toMvPowerSeries : NovikovSeries R (σ →₀ ℕ) N →+* MvPowerSeries σ R where
  toFun a := a.coeff
  map_zero' := coeff_zero'
  map_add' := coeff_add'
  map_one' := by
    classical
    exact MvPowerSeries.ext fun d => (coeff_one d).trans (MvPowerSeries.coeff_one d).symm
  map_mul' a b := by
    classical
    refine MvPowerSeries.ext fun d => Eq.trans ?_ (MvPowerSeries.coeff_mul d _ _).symm
    exact coeff_mul_eq_sum (fun p hp => Finset.mem_antidiagonal.1 hp)
      fun u v huv _ _ => Finset.mem_antidiagonal.2 huv

@[simp]
theorem coeff_toMvPowerSeries (a : NovikovSeries R (σ →₀ ℕ) N) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (toMvPowerSeries a) = a.coeff d :=
  (rfl)

theorem toMvPowerSeries_injective :
    Function.Injective (toMvPowerSeries : NovikovSeries R (σ →₀ ℕ) N → MvPowerSeries σ R) :=
  fun a b hab => ext fun d => by rw [← coeff_toMvPowerSeries, hab, coeff_toMvPowerSeries]

/-- The comparison sends the monomial `r e^d` to the monomial `r x^d`. -/
@[simp]
theorem toMvPowerSeries_single (d : σ →₀ ℕ) (r : R) :
    toMvPowerSeries (single d r : NovikovSeries R (σ →₀ ℕ) N) = MvPowerSeries.monomial d r := by
  classical
  ext e
  rw [coeff_toMvPowerSeries, MvPowerSeries.coeff_monomial, coeff_single, Pi.single_apply]

/-- A multivariate power series comes from a Novikov series for the period map `N` exactly when it
has finitely many exponents below each period. -/
theorem mem_rangeS_toMvPowerSeries_iff {F : MvPowerSeries σ R} :
    F ∈ (toMvPowerSeries : NovikovSeries R (σ →₀ ℕ) N →+* MvPowerSeries σ R).rangeS ↔
      ∀ C : ℝ, {d | MvPowerSeries.coeff d F ≠ 0 ∧ N d < C}.Finite := by
  rw [RingHom.mem_rangeS]
  constructor
  · rintro ⟨a, rfl⟩ C
    simpa using a.finite_lt C
  · exact fun h => ⟨⟨fun d => MvPowerSeries.coeff d F, h⟩, by ext; simp⟩

end NovikovSeries

end TauCeti
