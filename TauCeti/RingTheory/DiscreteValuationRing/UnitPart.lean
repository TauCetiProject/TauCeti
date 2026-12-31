/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The unit part of an element of a discrete valuation ring

Fix a uniformizer `π` of a discrete valuation ring `A`. Every nonzero `x : A` is uniquely of the
form `x = u * π ^ n` with `u` a unit and `n : ℕ`
(`IsDiscreteValuationRing.eq_unit_mul_pow_irreducible`,
`IsDiscreteValuationRing.unit_mul_pow_congr_unit`), and then `n` is the additive valuation of `x`.
This file names the unit `u` as a function of `x`, the *unit part* of `x` with respect to `π`. It
is multiplicative on nonzero elements.

## Main definitions

* `TauCeti.IsDiscreteValuationRing.unitPart hπ x`: the unit `u` with `x = u * π ^ v(x)`, and `1`
  for `x = 0`.

## Main results

* `TauCeti.IsDiscreteValuationRing.unitPart_mul_pow_addVal`: `x = unitPart hπ x * π ^ v(x)` for
  `x ≠ 0`.
* `TauCeti.IsDiscreteValuationRing.unitPart_unit_mul_pow`: the unit part of `u * π ^ n` is `u`;
  in particular units are their own unit parts and powers of `π` have unit part `1`.
* `TauCeti.IsDiscreteValuationRing.unitPart_mul`: the unit part is multiplicative on nonzero
  elements.
* `TauCeti.IsDiscreteValuationRing.toNat_addVal_mul`: the additive valuation, as a natural
  number, is additive on nonzero elements.
-/

public section

noncomputable section

open _root_.IsDiscreteValuationRing

namespace TauCeti.IsDiscreteValuationRing

variable {A : Type*} [CommRing A] [IsDomain A] [_root_.IsDiscreteValuationRing A] {π : A}

open scoped Classical in
/-- The **unit part** of `x` with respect to a uniformizer `π`: the unit `u` such that
`x = u * π ^ n` for some `n`, unique when `x ≠ 0`; it is `1` for `x = 0`. -/
def unitPart (hπ : Irreducible π) (x : A) : Aˣ :=
  if hx : x = 0 then 1 else (eq_unit_mul_pow_irreducible hx hπ).choose_spec.choose

@[simp]
theorem unitPart_zero (hπ : Irreducible π) : unitPart hπ 0 = 1 := by
  simp [unitPart]

@[simp]
theorem unitPart_unit_mul_pow (hπ : Irreducible π) (u : Aˣ) (n : ℕ) :
    unitPart hπ (u * π ^ n) = u := by
  have hx : (u : A) * π ^ n ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero n hπ.ne_zero)
  have h := (eq_unit_mul_pow_irreducible hx hπ).choose_spec.choose_spec
  simp only [unitPart, hx, ↓reduceDIte, unit_mul_pow_congr_unit hπ _ _ _ _ h.symm]

@[simp]
theorem unitPart_coe_unit (hπ : Irreducible π) (u : Aˣ) : unitPart hπ u = u := by
  simpa using unitPart_unit_mul_pow hπ u 0

@[simp]
theorem unitPart_one (hπ : Irreducible π) : unitPart hπ (1 : A) = 1 := by
  simpa using unitPart_coe_unit hπ 1

@[simp]
theorem unitPart_pow_self (hπ : Irreducible π) (n : ℕ) : unitPart hπ (π ^ n) = 1 := by
  simpa using unitPart_unit_mul_pow hπ 1 n

@[simp]
theorem unitPart_self (hπ : Irreducible π) : unitPart hπ π = 1 := by
  simpa using unitPart_pow_self hπ 1

/-- The additive valuation, as a natural number, is additive on nonzero elements. -/
theorem toNat_addVal_mul {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    (addVal A (a * b)).toNat = (addVal A a).toNat + (addVal A b).toNat := by
  rw [addVal_mul, ENat.toNat_add (addVal_eq_top_iff.not.mpr ha) (addVal_eq_top_iff.not.mpr hb)]

/-- A nonzero element is its unit part times the power of the uniformizer given by its additive
valuation. -/
theorem unitPart_mul_pow_addVal (hπ : Irreducible π) {x : A} (hx : x ≠ 0) :
    (unitPart hπ x : A) * π ^ (addVal A x).toNat = x := by
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hπ
  rw [unitPart_unit_mul_pow, addVal_def' u hπ n, ENat.toNat_natCast]

/-- The unit part is multiplicative on nonzero elements. -/
theorem unitPart_mul (hπ : Irreducible π) {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitPart hπ (x * y) = unitPart hπ x * unitPart hπ y := by
  obtain ⟨m, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hπ
  obtain ⟨n, v, rfl⟩ := eq_unit_mul_pow_irreducible hy hπ
  rw [show (u : A) * π ^ m * (v * π ^ n) = ↑(u * v) * π ^ (m + n) by push_cast; ring,
    unitPart_unit_mul_pow, unitPart_unit_mul_pow, unitPart_unit_mul_pow]

end TauCeti.IsDiscreteValuationRing
