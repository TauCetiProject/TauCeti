/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
import Mathlib.SetTheory.Cardinal.Finite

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
* `TauCeti.one_sub_inv_natCard_residueField_ne_zero`,
  `TauCeti.one_sub_one_div_natCard_residueField_ne_zero`: `1 - q⁻¹ ≠ 0` and `1 - 1 / q ≠ 0`.
* `TauCeti.natCard_residueField_pow_mul_one_div_eq_one`: `q ^ k * (1 / q ^ k) = 1` in `ℝ≥0∞`.
* `TauCeti.one_div_natCard_residueField_pow_mul_one_sub_ne_zero`: `q ^ (-n) · (1 - q⁻¹) ≠ 0`.
* `TauCeti.one_div_natCard_residueField_pow_mul_one_sub_ne_top`: `q ^ (-n) · (1 - q⁻¹) ≠ ∞`.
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

/-- The local convergence factor `1 - q⁻¹` is nonzero when the residue field is finite, since its
residue field has `q > 1` elements. -/
theorem one_sub_inv_natCard_residueField_ne_zero (K : Type*) [Field K] [ValuativeRel K]
    [Finite 𝓀[K]] : 1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≠ 0 :=
  (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 (by exact_mod_cast Finite.one_lt_card))).ne'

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
  have h : (Nat.card 𝓀[K] : k) ^ m - 1 ≠ 0 := by
    rw [sub_ne_zero, ← Nat.cast_pow, Nat.cast_ne_one]
    exact (Nat.one_lt_pow hm.ne' Finite.one_lt_card).ne'
  have hu := (IsUnit.mk0 _ h).map (algebraMap k Λ)
  rwa [map_sub, map_pow, map_natCast, map_one, ← coe_residueCardUnit K k Λ] at hu

end ResidueCardUnit

end TauCeti
