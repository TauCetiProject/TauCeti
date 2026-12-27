/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.PowerSeries.Jet.Basic

/-!
# Comparing Laurent series by finite jets after a change of coefficients

If `X ^ a * f` is a power series, the coefficients of `f` in degrees strictly below
`k` are determined by its regularization modulo `X ^ (k + a).toNat`. This includes
negative precision and the empty jet. The comparison can be performed after
extending scalars on that one jet.
-/

public section

open scoped PowerSeries LaurentSeries

namespace TauCeti.LaurentSeries

open _root_.HahnSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A Laurent series has order at least `k` if and only if its regularization by
`X ^ a` vanishes on the jet of length `(k + a).toNat`. -/
theorem le_orderTop_iff_jet_eq_zero {f : R⸨X⸩} {p : R⟦X⟧} {a : ℤ}
    (h : ofPowerSeries ℤ R p = single a (1 : R) * f) (k : ℤ) :
    (k : WithTop ℤ) ≤ f.orderTop ↔ PowerSeries.jet R (k + a).toNat p = 0 := by
  rw [le_orderTop_iff_forall, PowerSeries.jet_eq_zero_iff, PowerSeries.X_pow_dvd_iff]
  have hc (i : ℤ) : (p : R⸨X⸩).coeff i = f.coeff (i - a) := by
    rw [h, coeff_single_mul, one_mul]
  constructor
  · intro hf n hn
    have he := hc n
    rw [ofPowerSeries_apply_coeff] at he
    exact he.trans (hf _ (WithTop.coe_lt_coe.mpr (by omega)))
  · intro hp i hi
    have hlt : i < k := WithTop.coe_lt_coe.mp hi
    have he := hc (i + a)
    rw [add_sub_cancel_right, PowerSeries.coeff_coe] at he
    rw [← he]
    split_ifs with hneg
    · rfl
    · exact hp _ (by omega)

/-- The coefficient extension of `f` agrees with `g` in degrees below `k` if and only if
the corresponding jet of the regularization of `f` extends to that of `g`. -/
theorem le_orderTop_mapRingHom_sub_iff_jet (φ : R →+* S)
    {f : R⸨X⸩} {p : R⟦X⟧} {a : ℤ} (h : ofPowerSeries ℤ R p = single a (1 : R) * f)
    {g : S⸨X⸩} {q : S⟦X⟧} (hg : ofPowerSeries ℤ S q = single a (1 : S) * g) (k : ℤ) :
    (k : WithTop ℤ) ≤ (mapRingHom φ f - g).orderTop ↔
      let N := (k + a).toNat
      PowerSeries.jetMap φ N (PowerSeries.jet R N p) = PowerSeries.jet S N q := by
  have he := congrArg (mapRingHom (Γ := ℤ) φ) h
  rw [map_mul, mapRingHom_single, map_one, mapRingHom_apply, map_ofPowerSeries] at he
  have hd : ofPowerSeries ℤ S (PowerSeries.map φ p - q) =
      single a (1 : S) * (mapRingHom φ f - g) := by
    rw [map_sub, he, hg, mul_sub]
  dsimp only
  rw [le_orderTop_iff_jet_eq_zero hd, map_sub, sub_eq_zero, PowerSeries.map_jet]

end TauCeti.LaurentSeries
