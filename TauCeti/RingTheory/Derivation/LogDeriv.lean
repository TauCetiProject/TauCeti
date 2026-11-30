/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic

/-!
# The logarithmic derivative of units

For a derivation `D : A → M` of a commutative algebra into an `A`-module, the logarithmic
derivative `u ↦ u⁻¹ • D u` of a unit is additive in `u`: the Leibniz rule says exactly that
`(u v)⁻¹ • D (u v) = u⁻¹ • D u + v⁻¹ • D v`. This file packages it as an additive map
`Derivation.logDeriv D : Additive Aˣ →+ M` out of the multiplicative group of units. Applied to the
universal derivation into the Kähler differentials it is `u ↦ du / u`, the differential `dlog u`
of algebraic geometry.

If two units satisfy `a + b = 1` then `D b = -D a`, so their logarithmic derivatives are
proportional: `logDeriv b = -(b⁻¹ a) • logDeriv a`. In an exterior algebra this makes the product
`dlog a ∧ dlog b` vanish, which is the Steinberg relation for the differential symbol of Milnor
K-theory.

## Main definitions

* `Derivation.logDeriv D`: the additive map `u ↦ u⁻¹ • D u` on the units of `A`.

## Main results

* `Derivation.logDeriv_apply`: the value `u⁻¹ • D u`.
* `Derivation.val_smul_logDeriv`: `u • logDeriv u = D u`.
* `Derivation.logDeriv_eq_zero_iff`: `logDeriv u = 0` exactly when `D u = 0`.
* `Derivation.logDeriv_of_add_eq_one`: `logDeriv b = -(b⁻¹ a) • logDeriv a` when `a + b = 1`.
-/

public section

namespace Derivation

section CommSemiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
  [Module A M] [Module R M] (D : Derivation R A M)

/-- The **logarithmic derivative** `u ↦ u⁻¹ • D u` of a derivation, as an additive map out of the
multiplicative group of units. -/
noncomputable def logDeriv : Additive Aˣ →+ M where
  toFun u := (↑u.toMul⁻¹ : A) • D u.toMul
  map_zero' := by simp
  map_add' u v := by
    simp only [toMul_add, mul_inv_rev, Units.val_mul, leibniz, smul_add, smul_smul]
    rw [add_comm]
    congr 2
    · rw [mul_right_comm, Units.inv_mul, one_mul]
    · rw [mul_assoc, Units.inv_mul, mul_one]

@[simp]
theorem logDeriv_apply (u : Aˣ) : D.logDeriv (.ofMul u) = (↑u⁻¹ : A) • D u :=
  (rfl)

/-- Multiplying the logarithmic derivative of `u` by `u` recovers `D u`. -/
theorem val_smul_logDeriv (u : Aˣ) : (u : A) • D.logDeriv (.ofMul u) = D u := by
  simp [smul_smul]

/-- The logarithmic derivative of a unit `u` vanishes exactly when `D u` does. -/
theorem logDeriv_eq_zero_iff (u : Aˣ) : D.logDeriv (.ofMul u) = 0 ↔ D u = 0 := by
  rw [logDeriv_apply, ← Units.smul_def, smul_eq_zero_iff_eq]

end CommSemiring

section CommRing

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M]
  [Module A M] [Module R M] (D : Derivation R A M)

/-- If `a + b = 1`, the logarithmic derivatives of `a` and `b` are proportional:
`logDeriv b = -(b⁻¹ a) • logDeriv a`, since `D b = -D a`. -/
theorem logDeriv_of_add_eq_one {a b : Aˣ} (h : (a : A) + b = 1) :
    D.logDeriv (.ofMul b) = -((↑b⁻¹ : A) * a) • D.logDeriv (.ofMul a) := by
  have hb : (b : A) = 1 - a := eq_sub_of_add_eq' h
  simp [smul_smul, mul_assoc, hb, D.map_sub, D.map_one_eq_zero]

end CommRing

end Derivation
