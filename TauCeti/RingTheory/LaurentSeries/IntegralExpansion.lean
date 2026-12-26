/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoeffSubfield
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent series over a field with coefficients in the image of a ring

Let `f : A → L` be a homomorphism from a commutative ring to a field, for example `ℤ → L`. Inverses
of units of `A⟦X⟧` stay in the image of `A⟦X⟧` in `L⸨X⸩`. If a Laurent series over `L` has
coefficients in the image of `A` and agrees with the image of `a : A` at `X = 0`, then it is the
image of a power series over `A` with constant coefficient `a`.

## Main results

* `TauCeti.LaurentSeries.inv_coe_map_units`: inverses of units of `A⟦X⟧`.
* `TauCeti.LaurentSeries.exists_powerSeries_map_eq`: Laurent series with a given value at `X = 0`.
-/

public section

open scoped PowerSeries LaurentSeries

namespace TauCeti.LaurentSeries

variable {A L : Type*} [CommRing A] [Field L]

/-- The inverse in `L⸨X⸩` of the image of a unit of `A⟦X⟧` is the image of its inverse. -/
theorem inv_coe_map_units (f : A →+* L) (u : A⟦X⟧ˣ) :
    (((u : A⟦X⟧).map f : L⟦X⟧) : L⸨X⸩)⁻¹ = (((↑u⁻¹ : A⟦X⟧).map f : L⟦X⟧) : L⸨X⸩) :=
  (map_units_inv ((HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map f)) u).symm

/-- Let `F` be a Laurent series over a field with coefficients in the image of a ring `A`. If `F`
agrees with the image of `a` at `X = 0`, then `F` is the image of a power series over `A` with
constant coefficient `a`. -/
theorem exists_powerSeries_map_eq {f : A →+* L} {F : L⸨X⸩}
    (hF : F ∈ coeffSubring f.range) {a : A} (h : Valued.v (F - HahnSeries.C (f a)) < 1) :
    ∃ P : A⟦X⟧, PowerSeries.constantCoeff P = a ∧ (P.map f : L⸨X⸩) = F := by
  obtain ⟨g, hg⟩ := mem_range_ofPowerSeries_iff.2 (_root_.LaurentSeries.valuation_le_one_iff.1 h.le)
  have hg0 : PowerSeries.constantCoeff g = 0 := valuation_coe_lt_one_iff.1 (hg ▸ h)
  obtain rfl : ((PowerSeries.C (f a) + g : L⟦X⟧) : L⸨X⸩) = F := by
    rw [PowerSeries.coe_add, PowerSeries.coe_C]
    exact add_eq_of_eq_sub' hg
  choose c hc using coe_mem_coeffSubring.1 hF
  refine ⟨.mk fun n => if n = 0 then a else c n, by simp, congrArg _ (PowerSeries.ext fun n => ?_)⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hg0]
  · simp [hn, hc]

end TauCeti.LaurentSeries
