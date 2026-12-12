/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.LaurentSeries.RatFunc

/-!
# One-parameter specialization of rationalized units

In the Goncharov–Rudenko presentations of the polylogarithmic Lie coalgebra, weight one is the
rationalized unit group `U(F) = ℚ ⊗ Fˣ`, and the cobrackets land in tensor products of symbol
groups with `U(F)`. The one-parameter specialization `t → 0` acts on symbols by the table of
`TauCeti.RawPolylogSymbols.specialization`, and on units by sending a unit `x = tᵃ u` of `F(t)`,
with `u` regular and nonzero at `t = 0`, to `u(0)`. This file defines the latter map
`U(F(t)) → U(F)`, the companion of the symbol specialization in the unit factor.

The unit specialization depends on the chosen parameter `t`, not only on the place `t = 0`: the
parameter itself is sent to `0` (`TauCeti.RawPolylogSymbols.unitSpecialization_tmul_X`), while
the unit `c t` is sent to the vector of `c`
(`TauCeti.RawPolylogSymbols.unitSpecialization_tmul_of_eq_C_mul_X_zpow`).

## Main definitions

* `TauCeti.RawPolylogSymbols.unitSpecialization`: the `ℚ`-linear map
  `ℚ ⊗ F(t)ˣ → ℚ ⊗ Fˣ`, `1 ⊗ x ↦ 1 ⊗ x(0)` for the leading coefficient `x(0)` of `x` at `t = 0`
  (`RatFunc.leadingCoeffAtZero`).

## Main results

* `TauCeti.RawPolylogSymbols.unitSpecialization_tmul`: the value on a pure tensor.
* `TauCeti.RawPolylogSymbols.unitSpecialization_comp_baseChange_C`: the unit specialization is a
  retraction of the map induced by the inclusion of constants `F → F(t)`.
* `TauCeti.RawPolylogSymbols.unitSpecialization_tmul_of_eq_C_mul_X_zpow`: on a monomial `c tⁿ`
  the value is the vector of `c`, whatever `n` is.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2, item 1, (26).
-/

public section

noncomputable section

namespace TauCeti.RawPolylogSymbols

open _root_.RatFunc TensorProduct

variable {F : Type*} [Field F]

/-- The **one-parameter specialization of rationalized units** `U(F(t)) → U(F)`: the `ℚ`-linear
map `ℚ ⊗ F(t)ˣ → ℚ ⊗ Fˣ` sending `q ⊗ x` to `q ⊗ x(0)`, where `x(0)` is the leading coefficient
at `t = 0` of the unit `x`, that is, `u(0)` in `x = tᵃ u` with `u` regular and nonzero at `0`. It
is the base change to `ℚ` of the leading-coefficient homomorphism `F(t)ˣ → Fˣ`, and the companion
of the symbol specialization `TauCeti.RawPolylogSymbols.specialization` in the unit factor. -/
def unitSpecialization : ℚ ⊗[ℤ] Additive (RatFunc F)ˣ →ₗ[ℚ] ℚ ⊗[ℤ] Additive Fˣ :=
  LinearMap.baseChange ℚ
    (MonoidHom.toAdditive (Units.map (leadingCoeffAtZero (K := F)).toMonoidHom)).toIntLinearMap

/-- The definition of the unit specialization, as the base change to `ℚ` of the
leading-coefficient homomorphism on units. -/
theorem unitSpecialization_def :
    unitSpecialization (F := F) = LinearMap.baseChange ℚ
      (MonoidHom.toAdditive (Units.map (leadingCoeffAtZero (K := F)).toMonoidHom)).toIntLinearMap :=
  (rfl)

/-- The unit specialization on a pure tensor `q ⊗ x`: the leading coefficient at `t = 0` of `x`,
tensored with `q`. -/
@[simp]
theorem unitSpecialization_tmul (q : ℚ) (x : (RatFunc F)ˣ) :
    unitSpecialization (q ⊗ₜ[ℤ] Additive.ofMul x) =
      q ⊗ₜ[ℤ] Additive.ofMul (Units.map (leadingCoeffAtZero (K := F)).toMonoidHom x) :=
  (rfl)

/-- The unit specialization fixes the vectors of constant units: it is a retraction of the map
`U(F) → U(F(t))` induced by the inclusion of constants. -/
theorem unitSpecialization_comp_baseChange_C :
    unitSpecialization.comp
        (LinearMap.baseChange ℚ (MonoidHom.toAdditive
          (Units.map ((C : F →+* RatFunc F) : F →* RatFunc F))).toIntLinearMap) =
      LinearMap.id := by
  rw [unitSpecialization_def, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_id]
  congr 1
  ext x
  simp

@[simp]
theorem unitSpecialization_baseChange_C (u : ℚ ⊗[ℤ] Additive Fˣ) :
    unitSpecialization (LinearMap.baseChange ℚ (MonoidHom.toAdditive
        (Units.map ((C : F →+* RatFunc F) : F →* RatFunc F))).toIntLinearMap u) = u :=
  LinearMap.congr_fun unitSpecialization_comp_baseChange_C u

/-- On a monomial unit `c tⁿ` the unit specialization is the vector of `c`, for every exponent
`n`. -/
theorem unitSpecialization_tmul_of_eq_C_mul_X_zpow (q : ℚ) {x : (RatFunc F)ˣ} {c : Fˣ} {n : ℤ}
    (hx : (x : RatFunc F) = C (c : F) * X ^ n) :
    unitSpecialization (q ⊗ₜ[ℤ] Additive.ofMul x) = q ⊗ₜ[ℤ] Additive.ofMul c := by
  rw [unitSpecialization_tmul, units_map_leadingCoeffAtZero_of_eq_C_mul_X_zpow hx]

/-- The unit specialization kills the parameter: the vector of `t` goes to `0`. -/
theorem unitSpecialization_tmul_X (q : ℚ) :
    unitSpecialization (q ⊗ₜ[ℤ] Additive.ofMul
      (Units.mk0 (X : RatFunc F) RatFunc.X_ne_zero)) = 0 := by
  rw [unitSpecialization_tmul_of_eq_C_mul_X_zpow q (c := 1) (n := 1) (by simp), ofMul_one,
    tmul_zero]

end TauCeti.RawPolylogSymbols
