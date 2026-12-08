/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.LogDeriv
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Primitive

/-!
# Logarithmic derivatives of Laurent series

The logarithmic derivative `u ↦ u⁻¹ u'` of the units of `R⸨X⸩`
(`Derivation.logDeriv` of `TauCeti.laurentSeriesDerivation R`) is the map `dlog` that sends a
loop of the multiplicative group to the change it causes in a rank-one connection `d + f dX` on
the punctured formal disc under gauge transformation. This file computes its image.

Over an integral domain `R` every unit of `R⸨X⸩` is `Xⁿ v` with `n` its order and `v` a unit
power series (`TauCeti.LaurentSeries.exists_eq_unitX_zpow_mul`), so
`dlog (Xⁿ v) = n X⁻¹ + v⁻¹ v'`. Hence the logarithmic derivative of a unit has no
coefficients below `X⁻¹`, and its residue, the coefficient of `X⁻¹`, is the order of the unit.
Over a `ℚ`-algebra conversely every power series `g` is `v⁻¹ v'` for `v = exp (∫ g dX)`, so
every Laurent series without coefficients below `X⁻¹` and with integral residue is a
logarithmic derivative. Over an integral domain that is a `ℚ`-algebra, for instance a field of
characteristic zero, these are exactly the logarithmic derivatives of units
(`TauCeti.LaurentSeries.mem_range_logDeriv_iff`). So the rank-one connections `d + f dX`
up to gauge equivalence are classified by the coefficients of `f` below `X⁻¹` (the irregular
part) and the residue of `f` modulo `ℤ`.

Neither hypothesis can be dropped. Over `ZMod p` the residue of `X ^ (p - 1)` vanishes but it is
not a logarithmic derivative: it would be `v⁻¹ v'` for a unit power series `v`, and the
coefficients of `X ^ (p - 1)` in `v' = X ^ (p - 1) v` are `p` times a coefficient of `v`, that is
`0`, on the left and the unit `v(0)` on the right. Over a nonreduced ring, the unit `1 + ε X⁻¹`
with `ε² = 0` has the logarithmic derivative `-ε X⁻²`
(`TauCeti.LaurentSeries.logDeriv_one_add_single_neg_one`), which has a coefficient below `X⁻¹`.

## Main results

* `TauCeti.LaurentSeries.logDeriv_unitX_zpow`: `dlog Xⁿ = n X⁻¹`.
* `TauCeti.LaurentSeries.logDeriv_map_ofPowerSeries`: the logarithmic derivative of a unit power
  series is the power series `v⁻¹ v'`.
* `TauCeti.LaurentSeries.exists_eq_unitX_zpow_mul`: over an integral domain, every unit is `Xⁿ v`
  with `n` its order and `v` a unit power series.
* `TauCeti.LaurentSeries.coeff_logDeriv_of_lt_neg_one` and
  `TauCeti.LaurentSeries.coeff_neg_one_logDeriv`: over an integral domain, the logarithmic
  derivative of a unit has no coefficients below `X⁻¹`, and its residue is the order of the unit.
* `TauCeti.LaurentSeries.exists_logDeriv_eq`: over a `ℚ`-algebra, a Laurent series without
  coefficients below `X⁻¹` and with integral residue is a logarithmic derivative.
* `TauCeti.LaurentSeries.mem_range_logDeriv_iff`: over an integral domain that is a `ℚ`-algebra,
  the logarithmic derivatives of units are exactly these Laurent series.
* `TauCeti.LaurentSeries.logDeriv_one_add_single_neg_one`: over a nonreduced ring the
  description fails.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.6, for the gauge classes of connections on the punctured disc.
-/

public section

open HahnSeries PowerSeries
open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

/-- **The logarithmic derivative of `Xⁿ`** is `n X⁻¹`. -/
theorem logDeriv_unitX_zpow (n : ℤ) :
    (laurentSeriesDerivation R).logDeriv (.ofMul (unitX ^ n)) = single (-1) (n : R) := by
  have h : (laurentSeriesDerivation R).logDeriv (.ofMul unitX) = single (-1) 1 := by
    rw [Derivation.logDeriv_apply, laurentSeriesDerivation_apply, val_unitX, val_inv_unitX,
      ← ofPowerSeries_X, ← coe_derivative, derivative_X, (ofPowerSeries ℤ R).map_one, smul_eq_mul,
      mul_one]
  rw [ofMul_zpow, map_zsmul, h]
  ext m
  rw [HahnSeries.coeff_smul, coeff_single, coeff_single]
  split_ifs <;> simp

/-- **The logarithmic derivative of a unit power series** `v` is the power series `v⁻¹ v'`. -/
theorem logDeriv_map_ofPowerSeries (v : R⟦X⟧ˣ) :
    (laurentSeriesDerivation R).logDeriv (.ofMul (Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) v)) =
      ofPowerSeries ℤ R (↑v⁻¹ * d⁄dX (v : R⟦X⟧)) := by
  rw [Derivation.logDeriv_apply, laurentSeriesDerivation_apply, ← map_inv, Units.coe_map,
    Units.coe_map]
  simp only [MonoidHom.coe_ofClass]
  rw [← coe_derivative, smul_eq_mul, map_mul]

/-- **Units of Laurent series over an integral domain** are the products `Xⁿ v` of a power of `X`,
the order `n` of the unit, and a unit power series `v`: the leading coefficient of a unit is a
unit. -/
theorem exists_eq_unitX_zpow_mul [IsDomain R] (u : R⸨X⸩ˣ) :
    ∃ v : R⟦X⟧ˣ, u = unitX ^ (u : R⸨X⸩).order * Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) v := by
  set x : R⸨X⸩ := ↑u
  have hv : IsUnit x.powerSeriesPart := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
      _root_.LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, ← leadingCoeff_eq,
      ← HahnSeries.isUnit_iff]
    exact u.isUnit
  refine ⟨hv.unit, Units.ext ?_⟩
  rw [Units.val_mul, val_unitX_zpow, Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec]
  exact (_root_.LaurentSeries.single_order_mul_powerSeriesPart x).symm

/-- Over an integral domain, the logarithmic derivative of a unit is `n X⁻¹ + v⁻¹ v'` for `n` the
order of the unit and a unit power series `v`. -/
private theorem exists_logDeriv_eq_single_add [IsDomain R] (u : R⸨X⸩ˣ) :
    ∃ v : R⟦X⟧ˣ, (laurentSeriesDerivation R).logDeriv (.ofMul u) =
      single (-1) ((u : R⸨X⸩).order : R) + ofPowerSeries ℤ R (↑v⁻¹ * d⁄dX (v : R⟦X⟧)) := by
  obtain ⟨v, hv⟩ := exists_eq_unitX_zpow_mul u
  refine ⟨v, ?_⟩
  conv_lhs => rw [hv]
  rw [ofMul_mul, map_add, logDeriv_unitX_zpow, logDeriv_map_ofPowerSeries]

/-- **The logarithmic derivative of a unit has at most a simple pole**: over an integral domain,
the coefficients of `u⁻¹ u'` below `X⁻¹` vanish. -/
theorem coeff_logDeriv_of_lt_neg_one [IsDomain R] (u : R⸨X⸩ˣ) {n : ℤ} (hn : n < -1) :
    ((laurentSeriesDerivation R).logDeriv (.ofMul u)).coeff n = 0 := by
  obtain ⟨v, hv⟩ := exists_logDeriv_eq_single_add u
  rw [hv, coeff_add, coeff_single_of_ne (by omega), _root_.PowerSeries.coeff_coe]
  simp [show n < 0 by omega]

/-- **The residue of `du / u` is the order of `u`**: over an integral domain, the coefficient of
`X⁻¹` in the logarithmic derivative of a unit is its order. -/
theorem coeff_neg_one_logDeriv [IsDomain R] (u : R⸨X⸩ˣ) :
    ((laurentSeriesDerivation R).logDeriv (.ofMul u)).coeff (-1) = ((u : R⸨X⸩).order : R) := by
  obtain ⟨v, hv⟩ := exists_logDeriv_eq_single_add u
  rw [hv, coeff_add, coeff_single_same, _root_.PowerSeries.coeff_coe]
  simp

/-- **Logarithmic derivatives over a `ℚ`-algebra**: a Laurent series without coefficients below
`X⁻¹` whose residue is an integer `m` is the logarithmic derivative of the unit
`Xᵐ exp (∫ g dX)`, where `g` is its power series part. -/
theorem exists_logDeriv_eq [Algebra ℚ R] {f : R⸨X⸩} (hf : ∀ n < -1, f.coeff n = 0) {m : ℤ}
    (hm : f.coeff (-1) = m) : ∃ u : R⸨X⸩ˣ, (laurentSeriesDerivation R).logDeriv (.ofMul u) = f := by
  -- Split `f` as `m X⁻¹ + g` with `g` a power series.
  set g : R⟦X⟧ := PowerSeries.mk fun k ↦ f.coeff k
  have hfg : f = single (-1) (m : R) + ofPowerSeries ℤ R g := by
    ext n
    rw [coeff_add, _root_.PowerSeries.coeff_coe, coeff_single]
    rcases lt_trichotomy n (-1) with hn | rfl | hn
    · simp [hn.ne, show n < 0 by omega, hf n hn]
    · simp [hm]
    · simp [hn.ne', show ¬n < 0 by omega, g, Int.natAbs_of_nonneg (show 0 ≤ n by omega)]
  -- The unit power series `v = exp (∫ g dX)` has `v⁻¹ v' = g`.
  set w : R⟦X⟧ := (exp R).subst (primitive g)
  have hw : constantCoeff w = 1 := constantCoeff_subst_exp (constantCoeff_primitive g)
  have hwg : d⁄dX w = g * w := by
    rw [← logDeriv_mul w hw, logDeriv_subst_exp (constantCoeff_primitive g), derivative_primitive]
  obtain ⟨v, hvw⟩ : ∃ v : R⟦X⟧ˣ, (v : R⟦X⟧) = w :=
    ⟨_, IsUnit.unit_spec (isUnit_iff_constantCoeff.mpr (hw ▸ isUnit_one))⟩
  have hv : ↑v⁻¹ * d⁄dX (v : R⟦X⟧) = g := by
    rw [hvw, hwg, ← hvw, mul_left_comm, Units.inv_mul, mul_one]
  refine ⟨unitX ^ m * Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) v, ?_⟩
  rw [ofMul_mul, map_add, logDeriv_unitX_zpow, logDeriv_map_ofPowerSeries, hv, ← hfg]

/-- **The logarithmic derivatives of Laurent series.** Over an integral domain that is a
`ℚ`-algebra, for instance a field of characteristic zero, a Laurent series `f` is the logarithmic
derivative `u⁻¹ u'` of a unit exactly when it has no coefficients below `X⁻¹` and its residue is
an integer. Hence two rank-one connections `d + f dX` and `d + f' dX` are gauge equivalent
exactly when `f` and `f'` have the same coefficients below `X⁻¹` and residues differing by an
integer. -/
theorem mem_range_logDeriv_iff [IsDomain R] [Algebra ℚ R] {f : R⸨X⸩} :
    f ∈ (laurentSeriesDerivation R).logDeriv.range ↔
      (∀ n < -1, f.coeff n = 0) ∧ ∃ m : ℤ, f.coeff (-1) = m := by
  refine ⟨?_, fun ⟨hf, m, hm⟩ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨fun n hn ↦ coeff_logDeriv_of_lt_neg_one u.toMul hn,
      _, coeff_neg_one_logDeriv u.toMul⟩
  · obtain ⟨u, hu⟩ := exists_logDeriv_eq hf hm
    exact ⟨.ofMul u, hu⟩

/-- **The description fails over nonreduced rings.** If `ε² = 0`, then `1 + ε X⁻¹` is a unit of
`R⸨X⸩`, with inverse `1 - ε X⁻¹`, whose logarithmic derivative is `-ε X⁻²`. For `ε ≠ 0` it has a
nonzero coefficient below `X⁻¹`. -/
theorem logDeriv_one_add_single_neg_one {ε : R} (hε : ε * ε = 0) :
    ∃ u : R⸨X⸩ˣ, (u : R⸨X⸩) = 1 + single (-1) ε ∧
      (laurentSeriesDerivation R).logDeriv (.ofMul u) = single (-2) (-ε) := by
  have hsq : (single (-1) ε : R⸨X⸩) * single (-1) ε = 0 := by
    rw [single_mul_single, hε, single_eq_zero]
  have hd : _root_.LaurentSeries.derivative R (1 + single (-1) ε : R⸨X⸩) = single (-2) (-ε) := by
    ext n
    rw [_root_.LaurentSeries.coeff_derivative, coeff_add, HahnSeries.coeff_one, coeff_single,
      coeff_single]
    rcases eq_or_ne n (-2) with rfl | h2
    · norm_num
    · rcases eq_or_ne n (-1) with rfl | h1
      · simp
      · simp [h2, show n + 1 ≠ 0 by omega, show n + 1 ≠ -1 by omega]
  refine ⟨⟨1 + single (-1) ε, 1 - single (-1) ε, by linear_combination -hsq,
    by linear_combination -hsq⟩, rfl, ?_⟩
  rw [Derivation.logDeriv_apply, laurentSeriesDerivation_apply, Units.inv_mk, Units.val_mk,
    Units.val_mk, hd, smul_eq_mul, sub_mul, one_mul, single_mul_single, mul_neg, hε, neg_zero,
    single_eq_zero, sub_zero]

end TauCeti.LaurentSeries
