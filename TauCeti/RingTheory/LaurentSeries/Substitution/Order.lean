/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Orders under ramified Laurent-series substitutions

Substitution of `X^d u` into a Laurent series multiplies its order by `d` when `d` is positive
and `u` is a unit power series. Substitution multiplies the first nonzero coefficient by a unit,
so it stays nonzero even over a ring with zero divisors.
-/

public section

open scoped PowerSeries LaurentSeries
open HahnSeries PowerSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

/-- A Laurent-series homomorphism extending substitution of `X^d u`, with positive `d` and a
unit power series `u`, multiplies the integer order by `d`. -/
theorem order_map_of_subst_X_pow_mul (d : ℕ+) (u : R⟦X⟧ˣ) (σ : R⸨X⸩ →+* R⸨X⸩)
    (hσ : ∀ p : R⟦X⟧, σ p = ((p.subst ((X : R⟦X⟧) ^ (d : ℕ) * (u : R⟦X⟧)) : R⟦X⟧) : R⸨X⸩))
    (f : R⸨X⸩) : (σ f).order = (d : ℤ) * f.order := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  let ψ : R⟦X⟧ := (X : R⟦X⟧) ^ (d : ℕ) * (u : R⟦X⟧)
  have hψ : constantCoeff ψ = 0 := by simp [ψ, d.ne_zero]
  have hX : σ (X : R⟦X⟧) = (ψ : R⸨X⸩) := by
    rw [hσ, subst_X (.of_constantCoeff_zero' hψ)]
  let v := Units.map (ofPowerSeries ℤ R).toMonoidHom u
  have hmonomial (n : ℤ) : σ (single n 1) =
      single ((d : ℤ) * n) 1 * ((↑(u ^ n) : R⟦X⟧) : R⸨X⸩) := by
    have hx : σ (single 1 1) = single (d : ℤ) 1 * (v : R⸨X⸩) := by
      simpa only [v, ψ, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, single_pow, one_pow,
        nsmul_eq_mul, mul_one] using hX
    simpa only [v, ← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass] using map_single_of_subst_X_pow_mul σ.toMonoidHom (d : ℤ) v hx n
  let P : R⟦X⟧ := ↑(u ^ f.order) * f.powerSeriesPart.subst ψ
  have hP : constantCoeff P ≠ 0 := by
    dsimp only [P]
    rw [ne_eq, map_mul, constantCoeff_subst_of_constantCoeff_zero' hψ,
      Algebra.algebraMap_self_apply,
      ((u ^ f.order).isUnit.map constantCoeff).mul_right_eq_zero,
      ← coeff_zero_eq_constantCoeff_apply, _root_.LaurentSeries.powerSeriesPart_coeff]
    simpa using coeff_order_eq_zero.not.mpr hf
  have hP₀ : (P : R⸨X⸩) ≠ 0 := by
    refine (map_ne_zero_iff _ ofPowerSeries_injective).mpr fun h ↦ hP ?_
    rw [h, map_zero]
  calc
    (σ f).order = (single ((d : ℤ) * f.order) 1 * (P : R⸨X⸩)).order := by
      nth_rw 1 [← f.single_order_mul_powerSeriesPart]
      rw [map_mul, hmonomial, hσ, mul_assoc, ← PowerSeries.coe_mul]
    _ = _ := by
      rw [order_single_mul_of_isRegular isRegular_one hP₀, PowerSeries.order_coe,
        order_eq_zero_iff_constantCoeff_ne_zero.mpr hP]
      simp

end TauCeti.LaurentSeries
