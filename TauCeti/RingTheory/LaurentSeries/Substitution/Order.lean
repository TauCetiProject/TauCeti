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
unit power series `u`, multiplies the order by `d`, including the value `⊤` at zero. -/
theorem orderTop_map_of_subst_X_pow_mul (d : ℕ+) (u : R⟦X⟧ˣ) (σ : R⸨X⸩ →+* R⸨X⸩)
    (hσ : ∀ p : R⟦X⟧, σ p = ((p.subst ((X : R⟦X⟧) ^ (d : ℕ) * (u : R⟦X⟧)) : R⟦X⟧) : R⸨X⸩))
    (f : R⸨X⸩) : (σ f).orderTop = (d : ℕ) • f.orderTop := by
  rcases eq_or_ne f 0 with rfl | hf
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero d.ne_zero
    rw [map_zero, orderTop_zero, hm, succ_nsmul, WithTop.add_top]
  let ψ : R⟦X⟧ := (X : R⟦X⟧) ^ (d : ℕ) * (u : R⟦X⟧)
  have hψ : constantCoeff ψ = 0 := by simp [ψ, d.ne_zero]
  have hX : σ (X : R⟦X⟧) = (ψ : R⸨X⸩) := by
    rw [hσ, subst_X (.of_constantCoeff_zero' hψ)]
  let v := Units.map (ofPowerSeries ℤ R).toMonoidHom u
  have hmonomial (n : ℤ) : σ (single n 1) =
      single ((d : ℤ) * n) 1 * ((↑(u ^ n) : R⟦X⟧) : R⸨X⸩) := by
    have hx : σ (single 1 1) = single (d : ℤ) 1 * (v : R⸨X⸩) := by
      simpa [v, ψ, PowerSeries.coe_mul, ofPowerSeries_X_pow] using hX
    simpa [v, ← map_zpow] using map_single_of_subst_X_pow_mul σ.toMonoidHom (d : ℤ) v hx n
  let P : R⟦X⟧ := ↑(u ^ f.order) * f.powerSeriesPart.subst ψ
  have hpart : constantCoeff f.powerSeriesPart ≠ 0 := by
    simpa [← coeff_zero_eq_constantCoeff_apply, _root_.LaurentSeries.powerSeriesPart_coeff] using
      coeff_order_eq_zero.not.mpr hf
  have hP : constantCoeff P ≠ 0 := by
    simpa [P, constantCoeff_subst_of_constantCoeff_zero' hψ,
      ((u ^ f.order).isUnit.map constantCoeff).mul_right_eq_zero] using hpart
  have hP₀ : (P : R⸨X⸩) ≠ 0 := by
    refine (map_ne_zero_iff _ ofPowerSeries_injective).mpr fun h ↦ hP ?_
    rw [h, map_zero]
  let k := (d : ℤ) * f.order
  have hσf : σ f = single k 1 * (P : R⸨X⸩) := by
    nth_rw 1 [← f.single_order_mul_powerSeriesPart]
    rw [map_mul, hmonomial, hσ, mul_assoc, ← PowerSeries.coe_mul]
  have hPord : (P : R⸨X⸩).orderTop = 0 := by
    simp [PowerSeries.orderTop_coe, order_eq_zero_iff_constantCoeff_ne_zero.mpr hP]
  have hlead : (single k (1 : R)).leadingCoeff * (P : R⸨X⸩).leadingCoeff ≠ 0 := by
    simpa [leadingCoeff_of_single] using leadingCoeff_ne_zero.mpr hP₀
  have : Nontrivial R := nontrivial_of_ne _ _ hP
  calc
    (σ f).orderTop = (single k (1 : R)).orderTop + (P : R⸨X⸩).orderTop := by
      rw [hσf, orderTop_mul_of_ne_zero hlead]
    _ = (k : WithTop ℤ) := by rw [orderTop_single one_ne_zero, hPord, add_zero]
    _ = (d : ℕ) • f.orderTop := by
      rw [← order_eq_orderTop_of_ne_zero hf, ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- A Laurent-series homomorphism extending substitution of `X^d u`, with positive `d` and a
unit power series `u`, multiplies the integer order by `d`. -/
theorem order_map_of_subst_X_pow_mul (d : ℕ+) (u : R⟦X⟧ˣ) (σ : R⸨X⸩ →+* R⸨X⸩)
    (hσ : ∀ p : R⟦X⟧, σ p = ((p.subst ((X : R⟦X⟧) ^ (d : ℕ) * (u : R⟦X⟧)) : R⟦X⟧) : R⸨X⸩))
    (f : R⸨X⸩) : (σ f).order = (d : ℤ) * f.order := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have h := orderTop_map_of_subst_X_pow_mul d u σ hσ f
  rw [← order_eq_orderTop_of_ne_zero hf, ← WithTop.coe_nsmul, nsmul_eq_mul] at h
  have hσf : σ f ≠ 0 := orderTop_ne_top.mp (h ▸ WithTop.coe_ne_top)
  simpa only [← order_eq_orderTop_of_ne_zero hσf, WithTop.coe_eq_coe] using h

end TauCeti.LaurentSeries
