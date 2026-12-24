/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map

/-!
# Coefficient extension for Laurent series

With Mathlib's power-series coefficient algebra and the coefficientwise Hahn-series algebra,
the inclusions of power series into Laurent series commute with extension of the coefficient
ring. After coefficient extension the Laurent series are the localization at the image of the
powers of the original variable. The instances are activated locally for coefficient change.

## Main declarations

* `TauCeti.LaurentSeries.isScalarTower_powerSeries_baseChange`: the scalar tower
  `R⟦X⟧ → R⸨X⸩ → A⸨X⸩`.
* `TauCeti.LaurentSeries.isLocalization_algebraMapSubmonoid_powers_X`: `A⸨X⸩` is the localization
  of `A⟦X⟧` at the image of the powers of `X : R⟦X⟧`.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace TauCeti.LaurentSeries

noncomputable section

attribute [local instance] HahnSeries.coefficientAlgebra

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Extending the coefficients of Laurent series is compatible with the power-series action. -/
local instance isScalarTower_powerSeries_baseChange : IsScalarTower R⟦X⟧ R⸨X⸩ A⸨X⸩ :=
  IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro p
    simpa only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply'',
      algebraMap_coefficientAlgebra, RingHom.comp_apply, HahnSeries.mapRingHom_apply,
      Algebra.algebraMap_self_apply] using
      (HahnSeries.map_ofPowerSeries (Γ := ℤ) (algebraMap R A) p).symm)

/-- Laurent series over the extended coefficient ring are the localization at the image of the
powers of the original power-series variable. -/
local instance isLocalization_algebraMapSubmonoid_powers_X : IsLocalization
    (Algebra.algebraMapSubmonoid A⟦X⟧ (Submonoid.powers (PowerSeries.X : R⟦X⟧))) A⸨X⸩ := by
  rw [Algebra.algebraMapSubmonoid_powers, PowerSeries.algebraMap_apply'', PowerSeries.map_X]
  refine ⟨?_, fun z ↦ ?_, fun {x y} h ↦ ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    refine .of_mul_eq_one (single (-n : ℤ) 1) ?_
    simp [LaurentSeries.coe_algebraMap]
  · refine ⟨⟨PowerSeries.X ^ (z.order + z.order.natAbs).toNat * z.powerSeriesPart,
      _, z.order.natAbs, rfl⟩, ?_⟩
    rw [LaurentSeries.coe_algebraMap, map_mul, ofPowerSeries_X_pow, ofPowerSeries_X_pow,
      Int.toNat_of_nonneg (by lia), LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc,
      single_mul_single, mul_comm z, one_mul]
    congr 3
    lia
  · rw [ofPowerSeries_injective h]

end

end TauCeti.LaurentSeries
