/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale

/-!
# Detecting power series after a change of parameter

A Laurent series has no negative powers precisely when its order is nonnegative. This condition
is preserved and reflected by rescaling the parameter by a unit, replacing it by a positive
power, and extending the coefficients along a map that preserves and reflects zero. The first
two operations also preserve the constant term, including for series with poles.
-/

public section

open HahnSeries LaurentSeries
open scoped PowerSeries LaurentSeries

namespace TauCeti.LaurentSeries

/-- The image of the power series consists of the Laurent series of nonnegative order.
The zero series is included because its `order` is zero. -/
theorem mem_range_ofPowerSeries_iff_zero_le_order {R : Type*} [Semiring R] {f : R⸨X⸩} :
    f ∈ Set.range (ofPowerSeries ℤ R) ↔ 0 ≤ f.order := by
  rw [mem_range_ofPowerSeries_iff, ← zero_le_orderTop_iff, le_orderTop_iff_forall]
  simp

/-- A coefficient map that reflects zero preserves and reflects the absence of poles. -/
theorem map_mem_range_ofPowerSeries_iff {R S F : Type*} [Semiring R] [Semiring S]
    [FunLike F R S] [ZeroHomClass F R S] {φ : F} (hφ : ∀ r, φ r = 0 → r = 0) (f : R⸨X⸩) :
    f.map φ ∈ Set.range (ofPowerSeries ℤ S) ↔ f ∈ Set.range (ofPowerSeries ℤ R) := by
  rw [mem_range_ofPowerSeries_iff_zero_le_order, order_map_eq f hφ,
    mem_range_ofPowerSeries_iff_zero_le_order]

variable {R : Type*} [CommSemiring R]

/-- A Laurent series has no pole exactly when its rescaling by a unit has no pole. -/
theorem rescale_mem_range_ofPowerSeries_iff (a : Rˣ) (f : R⸨X⸩) :
    rescale a f ∈ Set.range (ofPowerSeries ℤ R) ↔ f ∈ Set.range (ofPowerSeries ℤ R) := by
  simp only [mem_range_ofPowerSeries_iff_zero_le_order, order_rescale]

/-- A Laurent series has no pole exactly when its expansion under `X ↦ X^d` has no pole. -/
theorem expand_mem_range_ofPowerSeries_iff (d : ℕ+) (f : R⸨X⸩) :
    expand R d f ∈ Set.range (ofPowerSeries ℤ R) ↔ f ∈ Set.range (ofPowerSeries ℤ R) := by
  rw [mem_range_ofPowerSeries_iff_zero_le_order, order_expand,
    mem_range_ofPowerSeries_iff_zero_le_order]
  exact mul_nonneg_iff_of_pos_left (by exact_mod_cast d.pos)

end TauCeti.LaurentSeries

/-- Substituting a positive power for the Laurent parameter preserves the constant term. -/
@[simp]
theorem LaurentSeries.coeff_zero_expand {R : Type*} [CommSemiring R] (d : ℕ+) (f : R⸨X⸩) :
    (expand R d f).coeff 0 = f.coeff 0 := by
  simpa only [mul_zero] using coeff_expand_mul d f 0
