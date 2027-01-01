/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Data.Nat.Cast.Prime

/-!
# Residue-field cardinality factors

Basic nonzero and finiteness lemmas in `ℝ≥0∞` for the residue-field scaling factors `1 - q⁻¹` and
`q ^ (-n) · (1 - q⁻¹)`, where `q = Nat.card 𝓀[K]` is the cardinality of a finite residue field.
The file also defines `q` as a unit of an algebra over a field of characteristic zero.

## Main definitions

* `TauCeti.residueCardUnit`: the cardinality `q` as a unit of an algebra over a field of
  characteristic zero.

## Main results

* `TauCeti.natCard_residueField_ne_zero`: `(Nat.card 𝓀[K] : R) ≠ 0` in any characteristic-zero
  semiring or `ℝ≥0∞`.
* `TauCeti.natCard_residueField_cpow_ne_zero`: `(Nat.card 𝓀[K] : ℂ) ^ s ≠ 0`.
* `TauCeti.one_sub_inv_natCard_residueField_ne_zero`,
  `TauCeti.one_sub_one_div_natCard_residueField_ne_zero`: `1 - q⁻¹ ≠ 0` and `1 - 1 / q ≠ 0`.
* `TauCeti.one_sub_inv_natCard_residueField_eq_ofReal`: `1 - q⁻¹` in `ℝ≥0∞` is the image of the
  real number `1 - q⁻¹`.
* `TauCeti.natCard_residueField_pow_mul_one_div_eq_one`: `q ^ k * (1 / q ^ k) = 1` in `ℝ≥0∞`.
* `TauCeti.one_div_natCard_residueField_pow_mul_one_sub_ne_zero`: `q ^ (-n) · (1 - q⁻¹) ≠ 0`.
* `TauCeti.one_div_natCard_residueField_pow_mul_one_sub_ne_top`: `q ^ (-n) · (1 - q⁻¹) ≠ ∞`.
* `TauCeti.coe_residueCardUnit_zpow`: the integer powers of `TauCeti.residueCardUnit` are images of
  the powers of `q` in any field that acts.
* `TauCeti.isUnit_residueCardUnit_pow_sub_one`: `q ^ m - 1` is a unit for `m > 0`, in an algebra
  over a field of characteristic zero.
-/

public section

open ValuativeRel
open scoped ENNReal

namespace TauCeti

/-- The cardinality of a finite residue field is nonzero in any characteristic-zero semiring or
`ℝ≥0∞`. -/
theorem natCard_residueField_ne_zero (K : Type*) [Field K] [ValuativeRel K] [Finite 𝓀[K]]
    {R : Type*} [AddMonoidWithOne R] [CharZero R] : (Nat.card 𝓀[K] : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- The complex powers of the cardinality of a finite residue field are nonzero. -/
theorem natCard_residueField_cpow_ne_zero (K : Type*) [Field K] [ValuativeRel K] [Finite 𝓀[K]]
    (s : ℂ) : (Nat.card 𝓀[K] : ℂ) ^ s ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (.inl (natCard_residueField_ne_zero K))

/-- The local convergence factor `1 - q⁻¹` is nonzero when the residue field is finite, since its
residue field has `q > 1` elements. -/
theorem one_sub_inv_natCard_residueField_ne_zero (K : Type*) [Field K] [ValuativeRel K]
    [Finite 𝓀[K]] : 1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≠ 0 :=
  (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 (by exact_mod_cast Finite.one_lt_card))).ne'

/-- The factor `1 - q⁻¹` in `ℝ≥0∞` is the extended nonnegative real of the real number
`1 - q⁻¹`. -/
theorem one_sub_inv_natCard_residueField_eq_ofReal {K : Type*} [Field K] [ValuativeRel K]
    [Finite 𝓀[K]] :
    1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) := by
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.card_pos), ENNReal.ofReal_natCast]

/-- The local convergence factor `1 - 1 / q` is nonzero in `ℝ≥0∞` when the residue field is
finite. -/
theorem one_sub_one_div_natCard_residueField_ne_zero (K : Type*) [Field K] [ValuativeRel K]
    [Finite 𝓀[K]] : 1 - 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := by
  simpa [one_div] using one_sub_inv_natCard_residueField_ne_zero K

/-- Multiplying `q ^ k` by `1 / q ^ k` in `ℝ≥0∞` equals `1` when the residue field is finite. -/
theorem natCard_residueField_pow_mul_one_div_eq_one (K : Type*) [Field K] [ValuativeRel K]
    [Finite 𝓀[K]] (k : ℕ) :
    (Nat.card 𝓀[K] : ℝ≥0∞) ^ k * (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ k) = 1 := by
  rw [one_div, ENNReal.mul_inv_cancel (pow_ne_zero _ (natCard_residueField_ne_zero K))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]

variable {K : Type*} [Field K] [ValuativeRel K] [Finite 𝓀[K]]

/-- The scaling factor `q ^ (-n) · (1 - q⁻¹)` is nonzero when the residue field is finite. -/
theorem one_div_natCard_residueField_pow_mul_one_sub_ne_zero {n : ℕ} :
    1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ n * (1 - 1 / (Nat.card 𝓀[K] : ℝ≥0∞)) ≠ 0 :=
  mul_ne_zero
    (ENNReal.div_pos one_ne_zero (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))).ne'
    (one_sub_one_div_natCard_residueField_ne_zero K)

/-- The scaling factor `q ^ (-n) · (1 - q⁻¹)` is finite when the residue field is finite. -/
theorem one_div_natCard_residueField_pow_mul_one_sub_ne_top {n : ℕ} :
    1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ n * (1 - 1 / (Nat.card 𝓀[K] : ℝ≥0∞)) ≠ ∞ := by
  have hq : (1 : ℝ≥0∞) ≤ Nat.card 𝓀[K] := by exact_mod_cast Nat.card_pos
  refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    (ENNReal.sub_ne_top ENNReal.one_ne_top)
  rw [one_div]
  exact ENNReal.inv_le_one.2 (one_le_pow₀ hq)

section ResidueCardUnit

variable (K) (k : Type*) [Field k] [CharZero k] (Λ : Type*) [CommRing Λ] [Algebra k Λ]

/-- The order of the residue field of `K`, as a unit of an algebra `Λ` over a field `k` of
characteristic zero. -/
noncomputable def residueCardUnit : Λˣ :=
  Units.map (algebraMap k Λ) (Units.mk0 (Nat.card 𝓀[K] : k) (natCard_residueField_ne_zero K))

@[simp]
theorem coe_residueCardUnit : (residueCardUnit K k Λ : Λ) = Nat.card 𝓀[K] := by
  simp [residueCardUnit]

/-- The powers of the unit given by the order of the residue field are the images of the powers in
each field `F` over which `Λ` is an algebra. -/
theorem coe_residueCardUnit_zpow (F : Type*) [Field F] [Algebra F Λ] (n : ℤ) :
    ((residueCardUnit K k Λ ^ n : Λˣ) : Λ) = algebraMap F Λ ((Nat.card 𝓀[K] : F) ^ n) := by
  nontriviality Λ
  -- The field `F` has characteristic zero, as `Λ` contains `k`.
  have : CharZero Λ := ((algebraMap k Λ).charZero_iff (algebraMap k Λ).injective).mp inferInstance
  have : CharZero F := ((algebraMap F Λ).charZero_iff (algebraMap F Λ).injective).mpr this
  have h : residueCardUnit K k Λ = Units.map (algebraMap F Λ)
      (Units.mk0 (Nat.card 𝓀[K] : F) (natCard_residueField_ne_zero K)) := by
    ext
    simp
  rw [h, ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    MonoidHom.coe_ofClass]

variable {Λ} in
/-- The unit given by the order of the residue field is compatible with algebra homomorphisms. -/
@[simp]
theorem map_residueCardUnit {Λ' : Type*} [CommRing Λ'] [Algebra k Λ'] (f : Λ →ₐ[k] Λ') :
    Units.map (f : Λ →* Λ') (residueCardUnit K k Λ) = residueCardUnit K k Λ' := by
  ext
  simp

/-- If `m > 0` and `q` is the order of the residue field, then `q ^ m - 1` is a unit in every
algebra over a field of characteristic zero. -/
theorem isUnit_residueCardUnit_pow_sub_one {m : ℕ} (hm : 0 < m) :
    IsUnit ((residueCardUnit K k Λ : Λ) ^ m - 1) := by
  simpa using (isUnit_one_sub_natCast_pow (R := Λ) (Finite.one_lt_card (α := 𝓀[K])) hm.ne'
    fun _ hp _ ↦ isUnit_natCast_of_ne_zero k hp.ne_zero).neg

end ResidueCardUnit

end TauCeti
