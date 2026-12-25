/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Normalized characters of a discrete valuation ring

Let `O` be a discrete valuation ring with a uniformizer `ϖ`. Every nonzero `x ∈ O` is uniquely
`u ϖ ^ e` with `u` a unit and `e = ord x`, so a character `ν₀ : Oˣ →* M` of the units extends
uniquely to a multiplicative map `ν : O →*₀ M` with `ν ϖ = 1`:

`ν (u ϖ ^ e) = ν₀ u`,    `ν 0 = 0`

(`IsDiscreteValuationRing.normalizedChar`). This is the normalized convention for the
determinant part of a weight in the theory of automorphic forms: for `O = 𝒪_v` it is the
determinant character `ν(ϖ_vᵉ u) = ν₀(u)` of an analytic weight `(n, ν₀)`, and the normalized
determinant `x ↦ ν_alg(ϖ_v^{-ord x} x)` of an algebraic weight.

An arbitrary character `χ` of the multiplicative monoid of `O` differs from the normalized
character of its restriction to the units by the factor `χ(ϖ) ^ ord x`
(`IsDiscreteValuationRing.map_eq_pow_mul_normalizedChar`). In particular the normalized
characters `ν` for `ϖ` and `ν'` for `v ϖ`, with `v` a unit, satisfy `ν x = ν₀(v) ^ ord x · ν' x`
(`IsDiscreteValuationRing.normalizedChar_eq_pow_mul_normalizedChar`).

## Main definitions

* `IsDiscreteValuationRing.normalizedChar hϖ ν₀`: the extension of `ν₀ : Oˣ →* M` to `O` sending
  the uniformizer `ϖ` to `1`.

## Main results

* `IsDiscreteValuationRing.normalizedChar_unit_mul_pow`: `ν (u ϖ ^ e) = ν₀ u`.
* `IsDiscreteValuationRing.eq_normalizedChar_iff`: the normalized character is the unique
  multiplicative extension of `ν₀` with `ν ϖ = 1`.
* `IsDiscreteValuationRing.isUnit_normalizedChar`: `ν x` is a unit for `x ≠ 0`.
* `IsDiscreteValuationRing.comp_normalizedChar`: normalization commutes with composition with a
  homomorphism `M →*₀ N`.
* `IsDiscreteValuationRing.map_eq_pow_mul_normalizedChar`: `χ x = χ(ϖ) ^ ord x · ν(x)` for the
  normalized character `ν` of the restriction of `χ` to the units.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, LMS Lecture Note
  Ser. 320 (2007), 59–120, §§9–10.
-/

public section

namespace IsDiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

section MonoidWithZero

variable {M : Type*} [MonoidWithZero M]

open scoped Classical in
/-- The value of `ν₀` at the unit part of a nonzero `x = u ϖ ^ e`, and `0` at `0`. -/
private noncomputable def unitPartChar (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M) (x : O) : M :=
  if hx : x = 0 then 0 else ν₀ (eq_unit_mul_pow_irreducible hx hϖ).choose_spec.choose

private theorem unitPartChar_unit_mul_pow (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M) (u : Oˣ) (e : ℕ) :
    unitPartChar hϖ ν₀ (u * ϖ ^ e) = ν₀ u := by
  have hx : (u : O) * ϖ ^ e ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero e hϖ.ne_zero)
  have h := (eq_unit_mul_pow_irreducible hx hϖ).choose_spec.choose_spec
  simp only [unitPartChar, hx, ↓reduceDIte, unit_mul_pow_congr_unit hϖ _ _ _ _ h.symm]

private theorem unitPartChar_mul (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M) (x y : O) :
    unitPartChar hϖ ν₀ (x * y) = unitPartChar hϖ ν₀ x * unitPartChar hϖ ν₀ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [unitPartChar]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [unitPartChar]
  obtain ⟨e, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  obtain ⟨e', v, rfl⟩ := eq_unit_mul_pow_irreducible hy hϖ
  rw [show (u : O) * ϖ ^ e * (v * ϖ ^ e') = ↑(u * v) * ϖ ^ (e + e') by push_cast; ring,
    unitPartChar_unit_mul_pow, unitPartChar_unit_mul_pow, unitPartChar_unit_mul_pow, map_mul]

/-- The **normalized character** of a discrete valuation ring with uniformizer `ϖ`: the extension
of a character `ν₀ : Oˣ →* M` of the units to the multiplicative map `O →*₀ M` with
`ν (u ϖ ^ e) = ν₀ u` and `ν 0 = 0`. It is the unique such extension sending `ϖ` to `1`
(`IsDiscreteValuationRing.eq_normalizedChar_iff`). -/
noncomputable def normalizedChar (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M) : O →*₀ M where
  toFun := unitPartChar hϖ ν₀
  map_zero' := by simp [unitPartChar]
  map_one' := by
    simpa using unitPartChar_unit_mul_pow hϖ ν₀ 1 0
  map_mul' := unitPartChar_mul hϖ ν₀

variable (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M)

/-- **The defining property of the normalized character**: `ν (u ϖ ^ e) = ν₀ u`. -/
theorem normalizedChar_unit_mul_pow (u : Oˣ) (e : ℕ) :
    normalizedChar hϖ ν₀ (u * ϖ ^ e) = ν₀ u :=
  unitPartChar_unit_mul_pow hϖ ν₀ u e

/-- The normalized character extends `ν₀`. -/
@[simp]
theorem normalizedChar_units (u : Oˣ) : normalizedChar hϖ ν₀ u = ν₀ u := by
  simpa using normalizedChar_unit_mul_pow hϖ ν₀ u 0

/-- The normalized character sends the uniformizer to `1`. -/
@[simp]
theorem normalizedChar_uniformizer : normalizedChar hϖ ν₀ ϖ = 1 := by
  simpa using normalizedChar_unit_mul_pow hϖ ν₀ 1 1

include hϖ in
/-- A multiplicative map out of a discrete valuation ring is determined by its values on the units
and at a uniformizer. -/
theorem monoidWithZeroHom_ext {f g : O →*₀ M} (hfg : f ϖ = g ϖ) (hu : ∀ u : Oˣ, f u = g u) :
    f = g := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨e, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  rw [map_mul, map_mul, map_pow, map_pow, hfg, hu]

/-- **The universal property of the normalized character**: it is the unique multiplicative map
`O →*₀ M` that extends `ν₀` and sends the uniformizer `ϖ` to `1`. -/
theorem eq_normalizedChar_iff {f : O →*₀ M} :
    f = normalizedChar hϖ ν₀ ↔ f ϖ = 1 ∧ ∀ u : Oˣ, f u = ν₀ u := by
  refine ⟨?_, fun h ↦ monoidWithZeroHom_ext hϖ ?_ fun u ↦ ?_⟩
  · rintro rfl
    exact ⟨normalizedChar_uniformizer hϖ ν₀, normalizedChar_units hϖ ν₀⟩
  · rw [h.1, normalizedChar_uniformizer]
  · rw [h.2, normalizedChar_units]

/-- The normalized character of the trivial character is `1` away from `0`. -/
theorem normalizedChar_one_apply {x : O} (hx : x ≠ 0) : normalizedChar hϖ (1 : Oˣ →* M) x = 1 := by
  obtain ⟨e, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  rw [normalizedChar_unit_mul_pow, one_apply]

/-- The normalized character takes unit values away from `0`. -/
theorem isUnit_normalizedChar {x : O} (hx : x ≠ 0) : IsUnit (normalizedChar hϖ ν₀ x) := by
  obtain ⟨e, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  rw [normalizedChar_unit_mul_pow]
  exact (Group.isUnit u).map ν₀

/-- Composing a normalized character with a homomorphism `f : M →*₀ N` gives the normalized
character of the composite of `ν₀` with `f`. -/
theorem comp_normalizedChar {N : Type*} [MonoidWithZero N] (f : M →*₀ N) :
    f.comp (normalizedChar hϖ ν₀) = normalizedChar hϖ ((f : M →* N).comp ν₀) :=
  (eq_normalizedChar_iff hϖ _).mpr ⟨by simp, fun u ↦ by simp⟩

end MonoidWithZero

section CommMonoidWithZero

variable {M : Type*} [CommMonoidWithZero M] (hϖ : Irreducible ϖ)

/-- **Comparison with an arbitrary character.** A character `χ` of the multiplicative monoid of
`O` is `χ(ϖ) ^ ord x` times the normalized character of its restriction to the units, at every `x`
of finite valuation `ord x = e`, that is at every `x ≠ 0`. -/
theorem map_eq_pow_mul_normalizedChar (χ : O →* M) {x : O} {e : ℕ} (hx : addVal O x = e) :
    χ x = χ ϖ ^ e * normalizedChar hϖ (χ.comp (Units.coeHom O)) x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨e', u, rfl⟩ := eq_unit_mul_pow_irreducible hx0 hϖ
  obtain rfl : e' = e := by
    rw [addVal_def' u hϖ] at hx
    exact_mod_cast hx
  rw [normalizedChar_unit_mul_pow, map_mul, map_pow, MonoidHom.comp_apply, Units.coeHom_apply,
    mul_comm]

/-- **Change of uniformizer.** The normalized characters of `ν₀` for the uniformizers `ϖ` and
`v ϖ`, with `v` a unit, differ at `x` by the factor `ν₀(v) ^ ord x`. -/
theorem normalizedChar_eq_pow_mul_normalizedChar (ν₀ : Oˣ →* M) (v : Oˣ) {x : O} {e : ℕ}
    (hx : addVal O x = e) :
    normalizedChar hϖ ν₀ x =
      ν₀ v ^ e * normalizedChar ((irreducible_units_mul v).mpr hϖ) ν₀ x := by
  have hν : (normalizedChar hϖ ν₀ : O →* M).comp (Units.coeHom O) = ν₀ :=
    MonoidHom.ext fun u ↦ normalizedChar_units hϖ ν₀ u
  have h := map_eq_pow_mul_normalizedChar ((irreducible_units_mul v).mpr hϖ)
    (normalizedChar hϖ ν₀ : O →* M) hx
  rw [hν] at h
  simpa using h

end CommMonoidWithZero

end IsDiscreteValuationRing
