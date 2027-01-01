/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.Algebra.Algebra.NatCast
public import TauCeti.RingTheory.PowerSeries.Exp.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The characteristic power series of the Todd, Â and L genera

Over a `ℚ`-algebra `A`, the three classical multiplicative characteristic classes are built from
their characteristic power series

* `Td(X) = X / (1 - e^{-X})`, for the Todd class of a complex vector bundle;
* `Â(X) = (X / 2) / sinh (X / 2)`, for the Â class of an oriented real vector bundle;
* `L(X) = X / tanh X`, for Hirzebruch's L class of an oriented real vector bundle.

Each denominator is `X` times a unit of `A⟦X⟧`, so each quotient is a well-defined power series
with constant coefficient `1`. This file constructs the series and proves the displayed quotients
in the only form that makes sense in `A⟦X⟧`: multiplying the series by its denominator gives its
numerator. Conversely these identities characterize the series, since `X` is a non-zero-divisor.

The Todd series is Mathlib's exponential generating function `bernoulli'PowerSeries A` of the
Bernoulli numbers `bernoulli' n` (with `bernoulli' 1 = 1 / 2`), whose defining identity is
`bernoulli'PowerSeries_mul_exp_sub_one`. The Â and L series are defined here by rescaling
Mathlib's `bernoulliPowerSeries A`, the generating function `X / (e^X - 1)` of the Bernoulli
numbers `bernoulli n`. With `2 sinh (X / 2) = e^{X/2} - e^{-X/2}` and
`tanh X = (e^X - e^{-X}) / (e^X + e^{-X})`, the identities

`X / (e^{X/2} - e^{-X/2}) = 2 · (X/2) / (e^{X/2} - 1) - X / (e^X - 1)`,
`X (e^X + e^{-X}) / (e^X - e^{-X}) = 2X / (e^{2X} - 1) + X`

express them through Bernoulli numbers:
`Â(X) = ∑ (2 / 2ⁿ - 1) Bₙ Xⁿ / n!` and `L(X) = ∑_{n ≠ 1} 2ⁿ Bₙ Xⁿ / n!`.
Both series are even, and `Td(X) = e^{X/2} Â(X)`.

The low-order coefficients are computed explicitly: the Todd series is
`1 + X/2 + X²/12 + 0·X³ - X⁴/720 + …`, the Â series is `1 - X²/24 + 7X⁴/5760 + …` and the L
series is `1 + X²/3 - X⁴/45 + 2X⁶/945 + …`. The Todd series is applied to the Chern roots. The
even series Â and L are applied to one degree-two root `xⱼ` for each oriented real 2-plane, and the
products are expressed in the elementary symmetric polynomials `pᵢ` of the `xⱼ²`. These are the
coefficients behind the classical expansions `Td = 1 + c₁/2 + (c₁² + c₂)/12 + …`,
`Â = 1 - p₁/24 + …` and `L = 1 + p₁/3 + …`.

The formal logarithm of the Â series is `log Â(X) = -∑_{n ≥ 2} Bₙ Xⁿ / (n · n!)`, read off from
its logarithmic derivative `1 / X - coth (X / 2) / 2`. Its even coefficients `-B₂ₖ / (2k (2k)!)`
are the constant terms of the logarithm of the characteristic series of the Witten genus.

## Main definitions

* `TauCeti.aHatSeries A`: the series `(X / 2) / sinh (X / 2)`.
* `TauCeti.hirzebruchLSeries A`: the series `X / tanh X`.

## Main results

* `TauCeti.rescale_neg_one_bernoulliPowerSeries`, `TauCeti.X_mul_derivative_bernoulliPowerSeries`:
  the Bernoulli series `B(X) = X / (e^X - 1)` satisfies `B(-X) = B(X) e^X` and
  `X B'(X) = B(X) - B(X)² e^X`.
* `TauCeti.map_bernoulliPowerSeries`: `B` commutes with ring homomorphisms between `ℚ`-algebras.
* `TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg`: `Td(X) · (1 - e^{-X}) = X`.
* `TauCeti.aHatSeries_mul_sub`, `TauCeti.rescale_two_aHatSeries_mul_sub`:
  `Â(X) · (e^{X/2} - e^{-X/2}) = X` and `Â(2X) · (e^X - e^{-X}) = 2X`.
* `TauCeti.hirzebruchLSeries_mul_sub`: `L(X) · (e^X - e^{-X}) = X (e^X + e^{-X})`.
* `TauCeti.eq_aHatSeries_iff`, `TauCeti.eq_hirzebruchLSeries_iff`,
  `TauCeti.eq_bernoulli'PowerSeries_iff`: these identities characterize the series.
* `TauCeti.coeff_aHatSeries`, `TauCeti.coeff_hirzebruchLSeries`: the coefficients in terms
  of Bernoulli numbers.
* `TauCeti.rescale_neg_one_aHatSeries`, `TauCeti.rescale_neg_one_hirzebruchLSeries`: the Â
  and L series are even.
* `TauCeti.bernoulli'PowerSeries_eq_rescale_exp_mul_aHatSeries`,
  `TauCeti.bernoulliPowerSeries_mul_rescale_exp_eq_aHatSeries`,
  `TauCeti.rescale_two_bernoulliPowerSeries_mul_exp`: `Td(X) = e^{X/2} Â(X)`,
  `B(X) e^{X/2} = Â(X)` and `B(2X) e^X = Â(2X)`.
* `TauCeti.map_aHatSeries`, `TauCeti.map_hirzebruchLSeries`: `Â` and `L` commute with ring
  homomorphisms between `ℚ`-algebras.
* `TauCeti.logOf_aHatSeries`, `TauCeti.coeff_logOf_aHatSeries`:
  `log Â(X) = -∑_{n ≥ 2} Bₙ Xⁿ / (n · n!)`; its odd coefficients vanish
  (`TauCeti.coeff_logOf_aHatSeries_of_odd`), and `TauCeti.coeff_two_logOf_aHatSeries` and
  `TauCeti.coeff_four_logOf_aHatSeries` give the `X²`- and `X⁴`-coefficients `-1/24` and
  `1/2880`.
* `TauCeti.X_mul_derivative_hirzebruchLSeries`: the logarithmic derivative of the L series,
  `X L'(X) = L(X) (1 + L(2X) - 2 L(X))`.

## References

* F. Hirzebruch, *Topological Methods in Algebraic Geometry*, Springer (1966), §1.
* F. Hirzebruch, T. Berger, R. Jung, *Manifolds and Modular Forms*, Aspects of Mathematics E20,
  Vieweg (1992), Chapter 1.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §19 and Appendix B.
-/

public section

open Nat PowerSeries

namespace TauCeti

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-! ### The Todd series -/

/-- The coefficients of the Todd series `bernoulli'PowerSeries A` are the Bernoulli numbers
`bernoulli' n` divided by `n!`. -/
theorem coeff_bernoulli'PowerSeries (n : ℕ) :
    coeff n (bernoulli'PowerSeries A) = algebraMap ℚ A (bernoulli' n / n !) :=
  coeff_mk _ _

/-- The Todd series has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_bernoulli'PowerSeries : constantCoeff (bernoulli'PowerSeries A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_bernoulli'PowerSeries]
  simp

/-- **The Todd series** `Td(X) = X / (1 - e^{-X})` is Mathlib's generating function
`bernoulli'PowerSeries A` of the Bernoulli numbers `bernoulli' n`: its product with
`1 - e^{-X}` is `X`. -/
theorem bernoulli'PowerSeries_mul_one_sub_exp_neg :
    bernoulli'PowerSeries A * (1 - rescale (-1) (exp A)) = X := by
  have hTd := bernoulli'PowerSeries_mul_exp_sub_one A
  have hexp := rescale_exp_mul_rescale_neg_exp (1 : A)
  rw [rescale_one, RingHom.id_apply] at hexp
  linear_combination rescale (-1) (exp A) * hTd - (bernoulli'PowerSeries A - X) * hexp

/-- The identity `Td(X) · (1 - e^{-X}) = X` characterizes the Todd series. -/
theorem eq_bernoulli'PowerSeries_iff {f : A⟦X⟧} :
    f = bernoulli'PowerSeries A ↔ f * (1 - rescale (-1) (exp A)) = X :=
  ⟨fun h ↦ h ▸ bernoulli'PowerSeries_mul_one_sub_exp_neg A,
    fun h ↦ mul_X_cancel <| by
      linear_combination bernoulli'PowerSeries A * h -
        f * bernoulli'PowerSeries_mul_one_sub_exp_neg A⟩

/-- `Td(X) = 1 + X/2 + …`. -/
@[simp]
theorem coeff_one_bernoulli'PowerSeries :
    coeff 1 (bernoulli'PowerSeries A) = algebraMap ℚ A (1 / 2) := by
  simp [coeff_bernoulli'PowerSeries, bernoulli'_one]

/-- `Td(X) = 1 + X/2 + X²/12 + …`. -/
@[simp]
theorem coeff_two_bernoulli'PowerSeries :
    coeff 2 (bernoulli'PowerSeries A) = algebraMap ℚ A (1 / 12) := by
  rw [coeff_bernoulli'PowerSeries, bernoulli'_two]
  norm_num [Nat.factorial]

/-- The cubic coefficient of the Todd series vanishes. -/
@[simp]
theorem coeff_three_bernoulli'PowerSeries : coeff 3 (bernoulli'PowerSeries A) = 0 := by
  simp [coeff_bernoulli'PowerSeries, bernoulli'_three]

/-- `Td(X) = 1 + X/2 + X²/12 - X⁴/720 + …`. -/
@[simp]
theorem coeff_four_bernoulli'PowerSeries :
    coeff 4 (bernoulli'PowerSeries A) = algebraMap ℚ A (-1 / 720) := by
  rw [coeff_bernoulli'PowerSeries, bernoulli'_four]
  norm_num [Nat.factorial]

/-! ### The Bernoulli series -/

/-- The coefficients of `bernoulliPowerSeries A` are the Bernoulli numbers `bernoulli n` divided by
`n!`. -/
theorem coeff_bernoulliPowerSeries (n : ℕ) :
    coeff n (bernoulliPowerSeries A) = algebraMap ℚ A (bernoulli n / n !) :=
  coeff_mk _ _

/-- The Bernoulli series `X / (e^X - 1)` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_bernoulliPowerSeries : constantCoeff (bernoulliPowerSeries A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_bernoulliPowerSeries]
  simp

/- The theorems map_bernoulliPowerSeries and X_mul_derivative_bernoulliPowerSeries are adapted
from B. Braams, lean-COMB, COMB/Bernoulli/HigherOrder.lean
(https://github.com/bjbraams/lean-COMB). -/

/-- The Bernoulli series commutes with ring homomorphisms between `ℚ`-algebras. -/
@[simp]
theorem map_bernoulliPowerSeries {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) :
    map f (bernoulliPowerSeries A) = bernoulliPowerSeries B := by
  ext n
  rw [coeff_map, coeff_bernoulliPowerSeries, coeff_bernoulliPowerSeries,
    RingHom.map_rat_algebraMap]

/-- The reflection of the Bernoulli series `B(X) = X / (e^X - 1)`: `B(-X) = B(X) e^X`. -/
theorem rescale_neg_one_bernoulliPowerSeries :
    rescale (-1) (bernoulliPowerSeries A) = bernoulliPowerSeries A * exp A := by
  have hB := bernoulliPowerSeries_mul_exp_sub_one A
  have hneg := congrArg (rescale (-1 : A)) hB
  rw [map_mul, map_sub, map_one, rescale_neg_one_X] at hneg
  have hexp := rescale_exp_mul_rescale_neg_exp (1 : A)
  rw [rescale_one, RingHom.id_apply] at hexp
  refine mul_X_cancel ?_
  linear_combination -rescale (-1) (bernoulliPowerSeries A) * hB -
    bernoulliPowerSeries A * exp A * hneg +
    rescale (-1) (bernoulliPowerSeries A) * bernoulliPowerSeries A * hexp

/-- The differential equation of the Bernoulli series `B(X) = X / (e^X - 1)`:
`X B'(X) = B(X) - B(X)² e^X`. -/
theorem X_mul_derivative_bernoulliPowerSeries :
    X * d⁄dX (bernoulliPowerSeries A) =
      bernoulliPowerSeries A - bernoulliPowerSeries A ^ 2 * exp A := by
  have hB := bernoulliPowerSeries_mul_exp_sub_one A
  have hD := congrArg (fun f : A⟦X⟧ ↦ d⁄dX f) hB
  simp only [Derivation.leibniz, map_sub, derivative_exp, Derivation.map_one_eq_zero, sub_zero,
    derivative_X, smul_eq_mul] at hD
  refine mul_X_cancel ?_
  linear_combination X * bernoulliPowerSeries A * hD - X * d⁄dX (bernoulliPowerSeries A) * hB

/-! ### The Â series -/

/-- **The Â series** `(X / 2) / sinh (X / 2) = X / (e^{X/2} - e^{-X/2})`, the characteristic
power series of the Â class of an oriented real vector bundle. It is defined as
`2 B(X / 2) - B(X)`, where `B(X) = X / (e^X - 1)` is `bernoulliPowerSeries A`;
`TauCeti.aHatSeries_mul_sub` proves that it is the displayed quotient. -/
noncomputable def aHatSeries : A⟦X⟧ :=
  2 * rescale (algebraMap ℚ A 2⁻¹) (bernoulliPowerSeries A) - bernoulliPowerSeries A

/-- The coefficients of the Â series: `Â(X) = ∑ (2 / 2ⁿ - 1) Bₙ Xⁿ / n!`. -/
theorem coeff_aHatSeries (n : ℕ) :
    coeff n (aHatSeries A) = algebraMap ℚ A ((2 / 2 ^ n - 1) * bernoulli n / n !) := by
  rw [aHatSeries, map_sub, ← map_ofNat C 2, coeff_C_mul, coeff_rescale]
  simp only [bernoulliPowerSeries, coeff_mk]
  rw [← map_ofNat (algebraMap ℚ A) 2, ← map_pow, ← map_mul, ← map_mul, ← map_sub]
  congr 1
  rw [inv_pow]
  field_simp

/-- The Â series has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_aHatSeries : constantCoeff (aHatSeries A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_aHatSeries]
  norm_num

/-- **The Â series is `(X / 2) / sinh (X / 2)`**: its product with
`2 sinh (X / 2) = e^{X/2} - e^{-X/2}` is `X`. -/
theorem aHatSeries_mul_sub :
    aHatSeries A * (rescale (algebraMap ℚ A 2⁻¹) (exp A) -
      rescale (-algebraMap ℚ A 2⁻¹) (exp A)) = X := by
  set c := algebraMap ℚ A 2⁻¹
  set h := rescale c (exp A)
  set k := rescale (-c) (exp A)
  set B := bernoulliPowerSeries A
  set B₂ := rescale c B
  -- `2 · (1 / 2) = 1`, in `A` and through the constant embedding in `A⟦X⟧`.
  have h2 : 2 * c = 1 := ofNat_mul_algebraMap_inv two_ne_zero
  have h2C : (2 : A⟦X⟧) * C c = 1 := by
    simpa only [PowerSeries.algebraMap_apply] using
      ofNat_mul_algebraMap_inv (K := ℚ) (A := A⟦X⟧) (n := 2) two_ne_zero
  have hk : h * k = 1 := rescale_exp_mul_rescale_neg_exp c
  have hh : h * h = exp A := by
    rw [rescale_exp_mul_self, h2, rescale_one, RingHom.id_apply]
  have hB : B * (exp A - 1) = X := bernoulliPowerSeries_mul_exp_sub_one A
  -- `B(X/2) (e^{X/2} - 1) = X / 2`.
  have hB₂ : B₂ * (h - 1) = C c * X := by
    simpa [B₂, h, rescale_X] using congrArg (rescale c) hB
  -- Multiply by the unit `e^{X/2}`: the factor becomes `e^X - 1 = (e^{X/2} - 1)(e^{X/2} + 1)`.
  refine (IsUnit.of_mul_eq_one k hk).mul_left_cancel ?_
  rw [aHatSeries]
  linear_combination (2 * B₂ - B - 2 * B₂) * hh - (2 * B₂ - B) * hk - hB +
    2 * (h + 1) * hB₂ + (h + 1) * X * h2C

/-- The identity `Â(X) · (e^{X/2} - e^{-X/2}) = X` characterizes the Â series. -/
theorem eq_aHatSeries_iff {f : A⟦X⟧} :
    f = aHatSeries A ↔ f * (rescale (algebraMap ℚ A 2⁻¹) (exp A) -
      rescale (-algebraMap ℚ A 2⁻¹) (exp A)) = X :=
  ⟨fun h ↦ h ▸ aHatSeries_mul_sub A, fun h ↦ mul_X_cancel <| by
    linear_combination aHatSeries A * h - f * aHatSeries_mul_sub A⟩

/-- **The Â series is even**: `Â(-X) = Â(X)`. -/
@[simp]
theorem rescale_neg_one_aHatSeries : rescale (-1) (aHatSeries A) = aHatSeries A := by
  rw [eq_aHatSeries_iff]
  have h := congrArg (rescale (-1)) (aHatSeries_mul_sub A)
  simp only [map_mul, map_sub, rescale_rescale, rescale_neg_one_X, mul_neg_one, neg_neg] at h
  linear_combination -h

/-- The odd coefficients of the Â series vanish. -/
@[simp]
theorem coeff_aHatSeries_of_odd {n : ℕ} (hn : Odd n) : coeff n (aHatSeries A) = 0 := by
  rw [coeff_aHatSeries]
  obtain rfl | hlt : n = 1 ∨ 1 < n := by have := hn.pos; omega
  · simp
  · simp [bernoulli_eq_zero_of_odd hn hlt]

/-- `Â(X) = 1 - X²/24 + …`. -/
@[simp]
theorem coeff_two_aHatSeries : coeff 2 (aHatSeries A) = algebraMap ℚ A (-1 / 24) := by
  rw [coeff_aHatSeries, bernoulli_two]
  norm_num [Nat.factorial]

/-- `Â(X) = 1 - X²/24 + 7X⁴/5760 + …`. -/
@[simp]
theorem coeff_four_aHatSeries : coeff 4 (aHatSeries A) = algebraMap ℚ A (7 / 5760) := by
  rw [coeff_aHatSeries, bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num [Nat.factorial]

/-- **The Todd series is `e^{X/2}` times the Â series**: `Td(X) = e^{X/2} Â(X)`. -/
theorem bernoulli'PowerSeries_eq_rescale_exp_mul_aHatSeries :
    bernoulli'PowerSeries A = rescale (algebraMap ℚ A 2⁻¹) (exp A) * aHatSeries A := by
  set c := algebraMap ℚ A 2⁻¹
  rw [eq_comm, eq_bernoulli'PowerSeries_iff]
  have h2 : 2 * c = 1 := ofNat_mul_algebraMap_inv two_ne_zero
  have hk := rescale_exp_mul_rescale_neg_exp c
  have hkk : rescale (-c) (exp A) * rescale (-c) (exp A) = rescale (-1) (exp A) := by
    rw [rescale_exp_mul_self, mul_neg, h2]
  linear_combination aHatSeries_mul_sub A - aHatSeries A * rescale (-c) (exp A) * hk +
    rescale c (exp A) * aHatSeries A * hkk

/-- **The Bernoulli series times `e^{X/2}` is the Â series**: `B(X) e^{X/2} = Â(X)`. -/
theorem bernoulliPowerSeries_mul_rescale_exp_eq_aHatSeries :
    bernoulliPowerSeries A * rescale (algebraMap ℚ A 2⁻¹) (exp A) = aHatSeries A := by
  set c := algebraMap ℚ A 2⁻¹
  rw [eq_aHatSeries_iff]
  have h2 : 2 * c = 1 := ofNat_mul_algebraMap_inv two_ne_zero
  have hk := rescale_exp_mul_rescale_neg_exp c
  have hh : rescale c (exp A) * rescale c (exp A) = exp A := by
    rw [rescale_exp_mul_self, h2, rescale_one, RingHom.id_apply]
  linear_combination bernoulliPowerSeries_mul_exp_sub_one A +
    bernoulliPowerSeries A * hh - bernoulliPowerSeries A * hk

/-- **Rescaling `B(X) e^{X/2} = Â(X)` by `2`**: `B(2X) e^X = Â(2X)`. -/
theorem rescale_two_bernoulliPowerSeries_mul_exp :
    rescale 2 (bernoulliPowerSeries A) * exp A = rescale 2 (aHatSeries A) := by
  have h := congrArg (rescale (2 : A)) (bernoulliPowerSeries_mul_rescale_exp_eq_aHatSeries A)
  have h2 : algebraMap ℚ A 2⁻¹ * 2 = 1 := algebraMap_inv_mul_ofNat two_ne_zero
  simpa [map_mul, rescale_rescale, h2] using h

/-- **The rescaled Â series is `X / sinh X`**: `Â(2X) · (e^X - e^{-X}) = 2X`. -/
theorem rescale_two_aHatSeries_mul_sub :
    rescale 2 (aHatSeries A) * (exp A - rescale (-1) (exp A)) = 2 * X := by
  have h := congrArg (rescale (2 : A)) (aHatSeries_mul_sub A)
  have h2 : algebraMap ℚ A 2⁻¹ * 2 = 1 := algebraMap_inv_mul_ofNat two_ne_zero
  have hn2 : -algebraMap ℚ A 2⁻¹ * 2 = -1 := by linear_combination -h2
  simpa [map_mul, map_sub, rescale_rescale, rescale_X, map_ofNat, h2, hn2] using h

/-- The Â series commutes with ring homomorphisms between `ℚ`-algebras. -/
@[simp]
theorem map_aHatSeries {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (aHatSeries R) = aHatSeries S := by
  ext n
  simp [coeff_aHatSeries]

/-- **The logarithm of the Â series**:
`log ((X / 2) / sinh (X / 2)) = -∑_{n ≥ 2} Bₙ Xⁿ / (n · n!)`. Only even `n` contribute, since
the odd Bernoulli numbers beyond `B₁` vanish; the coefficient of `X²` is `-1/24`. -/
theorem logOf_aHatSeries :
    logOf (aHatSeries A) =
      mk fun n ↦ if n = 1 then 0 else algebraMap ℚ A (-bernoulli n / (n * n !)) := by
  set s : ℕ → A := fun n ↦ if n = 1 then 0 else algebraMap ℚ A (-bernoulli n / n !) with hs
  have hmk : (mk fun n ↦ if n = 1 then 0 else algebraMap ℚ A (-bernoulli n / (n * n !))) =
      mk fun n ↦ (n : ℚ)⁻¹ • s n := by
    ext n
    simp only [coeff_mk, hs]
    split_ifs
    · simp
    · rw [Algebra.smul_def, ← map_mul]
      congr 1
      field_simp
  -- The claim is that `T = ∑ sₙ₊₁ Xⁿ` is the logarithmic derivative `Â' / Â`.
  rw [hmk, logOf_eq_mk_iff (constantCoeff_aHatSeries A)]
  set c := algebraMap ℚ A 2⁻¹
  set h := rescale c (exp A)
  set k := rescale (-c) (exp A)
  set Â := aHatSeries A
  set T : A⟦X⟧ := mk fun n ↦ s (n + 1)
  have h2C : (2 : A⟦X⟧) * C c = 1 := by
    simpa only [PowerSeries.algebraMap_apply] using
      ofNat_mul_algebraMap_inv (K := ℚ) (A := A⟦X⟧) (n := 2) two_ne_zero
  have hhk : h * k = 1 := rescale_exp_mul_rescale_neg_exp c
  -- `Â (e^{X/2} - e^{-X/2}) = X`, and its derivative
  have hA : Â * (h - k) = X := aHatSeries_mul_sub A
  have hB : bernoulliPowerSeries A * h = Â := bernoulliPowerSeries_mul_rescale_exp_eq_aHatSeries A
  have hd : d⁄dX Â * (h - k) + Â * (C c * h + C c * k) = 1 := by
    have := congrArg (d⁄dX) hA
    rw [Derivation.leibniz, map_sub, derivative_rescale, derivative_rescale, derivative_exp,
      derivative_X, smul_eq_mul, smul_eq_mul, map_neg] at this
    linear_combination this
  -- `X T = 1 - B - X / 2`, where `B = X / (e^X - 1) = Â e^{-X/2}` is the Bernoulli series
  have hXT : X * T = 1 - Â * k - C c * X := by
    have hXT' : X * T = 1 - bernoulliPowerSeries A - C c * X := by
      ext (_ | _ | n)
      · rw [coeff_zero_eq_constantCoeff_apply]
        simp [bernoulliPowerSeries]
      · simp [T, hs, c, bernoulliPowerSeries]
      · simp [T, hs, bernoulliPowerSeries, coeff_succ_X_mul, neg_div]
    linear_combination hXT' + bernoulliPowerSeries A * hhk - k * hB
  -- Hence `(T Â - Â') X² = 0`, and `X` is not a zero divisor.
  have key : (T * Â - d⁄dX Â) * X * X = 0 := by
    linear_combination (Â * X) * hXT + (d⁄dX Â * X + C c * X * Â) * hA - (X * Â) * hd +
      (Â ^ 2 * k * X) * h2C
  exact sub_eq_zero.1 (mul_X_cancel (mul_X_cancel (by simpa using key)))

/-- The coefficients of the logarithm of the Â series: for `n ≠ 1`, the coefficient of `Xⁿ` in
`log Â(X)` is `-Bₙ / (n · n!)`. -/
theorem coeff_logOf_aHatSeries {n : ℕ} (hn : n ≠ 1) :
    coeff n (logOf (aHatSeries A)) = algebraMap ℚ A (-bernoulli n / (n * n !)) := by
  simp [logOf_aHatSeries, hn]

/-- The odd coefficients of the logarithm of the Â series vanish. -/
@[simp]
theorem coeff_logOf_aHatSeries_of_odd {n : ℕ} (hn : Odd n) :
    coeff n (logOf (aHatSeries A)) = 0 := by
  obtain rfl | hlt : n = 1 ∨ 1 < n := by have := hn.pos; omega
  · simp [logOf_aHatSeries]
  · simp [coeff_logOf_aHatSeries A hlt.ne', bernoulli_eq_zero_of_odd hn hlt]

/-- The `X²`-coefficient of `log Â(X)` is `-1/24`; numerically, this is `2 G₂(0) / 2!`. -/
@[simp]
theorem coeff_two_logOf_aHatSeries :
    coeff 2 (logOf (aHatSeries A)) = algebraMap ℚ A (-1 / 24) := by
  rw [coeff_logOf_aHatSeries A (by decide), bernoulli_two]
  norm_num [Nat.factorial]

/-- The `X⁴`-coefficient of `log Â(X)` is `1/2880`; numerically, this is `2 G₄(0) / 4!`. -/
@[simp]
theorem coeff_four_logOf_aHatSeries :
    coeff 4 (logOf (aHatSeries A)) = algebraMap ℚ A (1 / 2880) := by
  rw [coeff_logOf_aHatSeries A (by decide), bernoulli_four]
  norm_num [Nat.factorial]

/-! ### The L series -/

/-- **Hirzebruch's L series** `X / tanh X = X (e^X + e^{-X}) / (e^X - e^{-X})`, the characteristic
power series of the L class of an oriented real vector bundle. It is defined as `B(2X) + X`,
where `B(X) = X / (e^X - 1)` is `bernoulliPowerSeries A`;
`TauCeti.hirzebruchLSeries_mul_sub` proves that it is the displayed quotient. -/
noncomputable def hirzebruchLSeries : A⟦X⟧ :=
  rescale 2 (bernoulliPowerSeries A) + X

/-- The coefficients of the L series away from degree one: `L(X) = ∑_{n ≠ 1} 2ⁿ Bₙ Xⁿ / n!`. -/
theorem coeff_hirzebruchLSeries {n : ℕ} (hn : n ≠ 1) :
    coeff n (hirzebruchLSeries A) = algebraMap ℚ A (2 ^ n * bernoulli n / n !) := by
  simp [hirzebruchLSeries, bernoulliPowerSeries, coeff_rescale, coeff_X, hn, mul_div_assoc,
    map_ofNat]

/-- The L series has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_hirzebruchLSeries : constantCoeff (hirzebruchLSeries A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hirzebruchLSeries A zero_ne_one]
  simp

/-- **The L series is `X / tanh X`**: its product with `e^X - e^{-X}` is `X (e^X + e^{-X})`. -/
theorem hirzebruchLSeries_mul_sub :
    hirzebruchLSeries A * (exp A - rescale (-1) (exp A)) =
      X * (exp A + rescale (-1) (exp A)) := by
  set e := exp A
  set k := rescale (-1) e
  set B := bernoulliPowerSeries A
  have hk : e * k = 1 := by
    simpa [e, k] using rescale_exp_mul_rescale_neg_exp (1 : A)
  have hee : rescale 2 e = e * e := by
    simpa [e] using (rescale_exp_mul_self (1 : A)).symm
  -- `B(2X) (e^{2X} - 1) = 2X`.
  have hB₂ : rescale 2 B * (rescale 2 e - 1) = 2 * X := by
    simpa [B, e, rescale_X, map_ofNat] using
      congrArg (rescale (2 : A)) (bernoulliPowerSeries_mul_exp_sub_one A)
  -- Multiply by the unit `e^X`: the factor becomes `e^{2X} - 1`.
  refine (IsUnit.of_mul_eq_one k hk).mul_left_cancel ?_
  rw [hirzebruchLSeries]
  rw [hee] at hB₂
  linear_combination hB₂ - (rescale 2 B + 2 * X) * hk

/-- The identity `L(X) · (e^X - e^{-X}) = X (e^X + e^{-X})` characterizes the L series. -/
theorem eq_hirzebruchLSeries_iff {f : A⟦X⟧} :
    f = hirzebruchLSeries A ↔
      f * (exp A - rescale (-1) (exp A)) = X * (exp A + rescale (-1) (exp A)) := by
  refine ⟨fun h ↦ h ▸ hirzebruchLSeries_mul_sub A, fun h ↦ ?_⟩
  -- `e^X + e^{-X}` has constant coefficient `2`, hence is a unit.
  have hu : IsUnit (exp A + rescale (-1) (exp A)) := by
    simpa using isUnit_rescale_exp_add_rescale_neg_exp (1 : A)
  refine mul_X_cancel (hu.mul_right_cancel ?_)
  linear_combination hirzebruchLSeries A * h - f * hirzebruchLSeries_mul_sub A

/-- **The L series is even**: `L(-X) = L(X)`. -/
@[simp]
theorem rescale_neg_one_hirzebruchLSeries :
    rescale (-1) (hirzebruchLSeries A) = hirzebruchLSeries A := by
  rw [eq_hirzebruchLSeries_iff]
  have h := congrArg (rescale (-1)) (hirzebruchLSeries_mul_sub A)
  simp only [map_mul, map_sub, map_add, rescale_rescale, rescale_neg_one_X, mul_neg_one,
    neg_neg, rescale_one, RingHom.id_apply] at h
  linear_combination -h

/-- The odd coefficients of the L series vanish. -/
@[simp]
theorem coeff_hirzebruchLSeries_of_odd {n : ℕ} (hn : Odd n) :
    coeff n (hirzebruchLSeries A) = 0 := by
  obtain rfl | hlt : n = 1 ∨ 1 < n := by have := hn.pos; omega
  · rw [hirzebruchLSeries, map_add, coeff_rescale, coeff_one_X, pow_one, bernoulliPowerSeries,
      coeff_mk, ← map_ofNat (algebraMap ℚ A) 2, ← map_mul, ← map_one (algebraMap ℚ A),
      ← map_add, bernoulli_one]
    norm_num
  · simp [coeff_hirzebruchLSeries A hlt.ne', bernoulli_eq_zero_of_odd hn hlt]

/-- `L(X) = 1 + X²/3 + …`. -/
@[simp]
theorem coeff_two_hirzebruchLSeries :
    coeff 2 (hirzebruchLSeries A) = algebraMap ℚ A (1 / 3) := by
  rw [coeff_hirzebruchLSeries A (by decide), bernoulli_two]
  norm_num [Nat.factorial]

/-- `L(X) = 1 + X²/3 - X⁴/45 + …`. -/
@[simp]
theorem coeff_four_hirzebruchLSeries :
    coeff 4 (hirzebruchLSeries A) = algebraMap ℚ A (-1 / 45) := by
  rw [coeff_hirzebruchLSeries A (by decide), bernoulli_eq_bernoulli'_of_ne_one (by decide),
    bernoulli'_four]
  norm_num [Nat.factorial]

/-- `L(X) = 1 + X²/3 - X⁴/45 + 2X⁶/945 + …`. -/
@[simp]
theorem coeff_six_hirzebruchLSeries :
    coeff 6 (hirzebruchLSeries A) = algebraMap ℚ A (2 / 945) := by
  have h : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_eq_zero_of_odd (n := 5) (by decide)]
  rw [coeff_hirzebruchLSeries A (by decide), h]
  norm_num [Nat.factorial]

/-- **The logarithmic derivative of the L series**: `X L'(X) = L(X) (1 + L(2X) - 2 L(X))`. As
functions, `x (log (x / tanh x))' = 1 - 2x / sinh 2x`, and `2x / tanh 2x - x / tanh x = x tanh x`.
Applied to the series `P` with `P(X²) = L(X)`, this computes the coefficient of the top Pontryagin
class in each L polynomial. -/
theorem X_mul_derivative_hirzebruchLSeries :
    X * d⁄dX (hirzebruchLSeries A) =
      hirzebruchLSeries A * (1 + rescale 2 (hirzebruchLSeries A) - 2 * hirzebruchLSeries A) := by
  set L := hirzebruchLSeries A
  set e := exp A
  set k := rescale (-1) e
  have h₁ : L * (e - k) = X * (e + k) := hirzebruchLSeries_mul_sub A
  have he : d⁄dX e = e := derivative_exp A
  have hk : d⁄dX k = -k := by
    simp [k, he, derivative_rescale]
  -- Differentiating `L (e - k) = X (e + k)`, with `e' = e` and `k' = -k`.
  have hd : X * d⁄dX L * (e - k) + X * L * (e + k) = X * (e + k) + X * X * (e - k) := by
    have h := congrArg (fun f ↦ X * d⁄dX f) h₁
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, map_add, he, hk, derivative_X] at h
    linear_combination h
  -- The doubled argument: `L(2X) (e² - k²) = 2X (e² + k²)`.
  have hee : rescale 2 e = e * e := by
    simpa [e] using (rescale_exp_mul_self (1 : A)).symm
  have hkk : rescale 2 k = k * k := by
    simp only [k, e, rescale_rescale, rescale_exp_mul_self]
    norm_num
  have h₂ : rescale 2 L * (e * e - k * k) = 2 * X * (e * e + k * k) := by
    simpa [rescale_X, hee, hkk, map_ofNat] using congrArg (rescale (2 : A)) h₁
  set D := X * d⁄dX L - L * (1 + rescale 2 L - 2 * L)
  have key : D * (e - k) ^ 2 * (e + k) = 0 := by
    linear_combination (e - k) * (e + k) * hd - L * (e - k) * h₂ +
      (-(e - k) * (e + k) + 2 * (e + k) * (L * (e - k) + X * (e + k)) - X * (e + k) ^ 2 -
        2 * X * (e * e + k * k)) * h₁
  -- Multiplying by `L²` turns `(e - k)²` into `X² (e + k)²`.
  have key' : D * (e + k) ^ 3 * X * X = 0 := by
    linear_combination L ^ 2 * key - D * (e + k) * (X * (e + k) + L * (e - k)) * h₁
  have hu : IsUnit ((e + k) ^ 3) := by
    simpa using (isUnit_rescale_exp_add_rescale_neg_exp (1 : A)).pow 3
  have hX : D * (e + k) ^ 3 = 0 :=
    mul_X_cancel (mul_X_cancel (by simpa only [zero_mul] using key'))
  exact sub_eq_zero.1 (hu.mul_left_eq_zero.1 hX)

/-- Hirzebruch's L series commutes with ring homomorphisms between `ℚ`-algebras. -/
@[simp]
theorem map_hirzebruchLSeries {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (hirzebruchLSeries R) = hirzebruchLSeries S := by
  ext n
  by_cases hn : n = 1
  · subst hn
    simp [coeff_hirzebruchLSeries_of_odd _ odd_one]
  · simp [coeff_hirzebruchLSeries _ hn]

end TauCeti
