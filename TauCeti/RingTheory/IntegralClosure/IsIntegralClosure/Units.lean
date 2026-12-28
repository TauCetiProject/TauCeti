/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Units of an integral closure

Let `A` be the integral closure of a ring `R` in a commutative ring `K`. A unit `x` of `K` is the
image of a unit of `A` exactly when both `x` and `x⁻¹` are integral over `R`. For a number field
`K`, `A = 𝓞 K` and `R = ℤ`, the image of `Aˣ` is the group of global units. That image is
saturated in `Kˣ` (`IsIntegrallyClosedIn.exists_units_map_eq_of_zpow_eq`).

## Main results

* `IsIntegralClosure.mem_range_unitsMap_algebraMap_iff`: a unit `x` of `K` comes from a unit of
  `A` exactly when `x` and `x⁻¹` are integral over `R`.
-/

public section

namespace IsIntegralClosure

variable (R : Type*) {A K : Type*} [CommRing R] [CommRing A] [CommRing K] [Algebra R K]
  [Algebra A K] [IsIntegralClosure A R K]

/-- **The units of an integral closure inside `Kˣ`.** If `A` is the integral closure of `R` in
`K`, a unit `x` of `K` is the image of a unit of `A` if and only if both `x` and `x⁻¹` are
integral over `R`. -/
theorem mem_range_unitsMap_algebraMap_iff {x : Kˣ} :
    x ∈ (Units.map (algebraMap A K : A →* K)).range ↔
      IsIntegral R (x : K) ∧ IsIntegral R ((x⁻¹ : Kˣ) : K) := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [← map_inv, Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass]
    exact ⟨isIntegral_iff.mpr ⟨_, rfl⟩, isIntegral_iff.mpr ⟨_, rfl⟩⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Units.mkOfMulEqOne (mk' A _ hx) (mk' A _ hx') (algebraMap_injective A R K ?_), ?_⟩
    · rw [map_mul, algebraMap_mk', algebraMap_mk', Units.mul_inv, map_one]
    · rw [Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mkOfMulEqOne,
        algebraMap_mk']

end IsIntegralClosure
