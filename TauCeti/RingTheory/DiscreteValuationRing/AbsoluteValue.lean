/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# The normalized absolute value of a discrete valuation ring with finite residue field

Let `R` be a discrete valuation ring with fraction field `K` and finite residue field of `q`
elements. The normalized absolute value of `K` takes the value `q⁻¹` at a uniformizer `ϖ`. This file
defines it with values in `ℝ≥0∞`. For `k : ℕ`, the inverse of the absolute value of `ϖ ^ k` is the
index of `ϖ ^ k R` in `R`, which is `q ^ k`; for a valuation subring this is
`ValuationSubring.relIndex_leAddSubgroup_pow_of_irreducible`.

## Main definitions

* `TauCeti.IsDiscreteValuationRing.ennAbs`: the normalized absolute value of `K`, with values in
  `ℝ≥0∞`.

## Main results

* `TauCeti.IsDiscreteValuationRing.ennAbs_apply`: the absolute value is Mathlib's adic absolute
  value with base `q`.
* `TauCeti.IsDiscreteValuationRing.ennAbs_le_one_iff`,
  `TauCeti.IsDiscreteValuationRing.ennAbs_algebraMap_eq_one_iff`: its unit ball is `R`, and the
  elements of `R` of absolute value one are the units.
* `TauCeti.IsDiscreteValuationRing.ennAbs_add_le_max`: the ultrametric inequality.
* `TauCeti.IsDiscreteValuationRing.ennAbs_zpow_of_irreducible`,
  `TauCeti.IsDiscreteValuationRing.prod_ennAbs_zpow_of_irreducible`: the absolute value of a power
  of a uniformizer, and of a product of such powers.
-/

public section

open scoped ENNReal NNReal

open IsDedekindDomain IsLocalRing

namespace TauCeti.IsDiscreteValuationRing

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The normalized absolute value of the fraction field `K` of a discrete valuation ring `R` with
finite residue field of `q` elements, with values in `ℝ≥0∞`: a uniformizer has absolute value `q⁻¹`.
The values lie in `ℝ≥0∞` because it is used to compare sums there. -/
noncomputable def ennAbs : K →*₀ ℝ≥0∞ :=
  ENNReal.ofNNRealHom.toMonoidWithZeroHom.comp <|
    (WithZeroMulInt.toNNReal (e := Nat.card (ResidueField R))
      (Nat.cast_ne_zero.2 Nat.card_pos.ne')).comp
      ((IsDiscreteValuationRing.maximalIdeal R).valuation K).toMonoidWithZeroHom

variable {K}

/-- The absolute value is the `𝔪`-adic absolute value of Mathlib with base `q`, for the maximal
ideal `𝔪` of `R`. -/
theorem ennAbs_apply (x : K) :
    ennAbs R K x = (IsDiscreteValuationRing.maximalIdeal R).adicAbvDef
      (Nat.one_lt_cast.2 Finite.one_lt_card : 1 < (Nat.card (ResidueField R) : ℝ≥0)) x :=
  (rfl)

/-- The absolute value of an element is finite. -/
@[simp]
theorem ennAbs_ne_top (x : K) : ennAbs R K x ≠ ∞ := by
  rw [ennAbs_apply]
  exact ENNReal.coe_ne_top

/-- An element and its negative have the same absolute value. -/
@[simp]
theorem ennAbs_neg (x : K) : ennAbs R K (-x) = ennAbs R K x := by
  rw [ennAbs_apply, ennAbs_apply, HeightOneSpectrum.adicAbvDef, HeightOneSpectrum.adicAbvDef,
    Valuation.map_neg]

/-- The absolute value satisfies the ultrametric inequality. -/
theorem ennAbs_add_le_max (x y : K) :
    ennAbs R K (x + y) ≤ max (ennAbs R K x) (ennAbs R K y) := by
  simp only [ennAbs_apply, ← ENNReal.coe_max, ENNReal.coe_le_coe]
  exact HeightOneSpectrum.isNonarchimedean_adicAbvDef _ _ x y

variable {R}

/-- The discrete valuation ring `R` is the closed unit ball of the absolute value. -/
@[simp]
theorem ennAbs_le_one_iff {x : K} : ennAbs R K x ≤ 1 ↔ x ∈ (algebraMap R K).range := by
  have hv := integers_valuation_maximalIdeal (R := R) K
  have hq : 1 < (Nat.card (ResidueField R) : ℝ≥0) := Nat.one_lt_cast.2 Finite.one_lt_card
  rw [ennAbs_apply, HeightOneSpectrum.adicAbvDef, ENNReal.coe_le_one_iff,
    WithZeroMulInt.toNNReal_le_one_iff hq]
  exact ⟨fun h ↦ hv.exists_of_le_one h, fun ⟨r, hr⟩ ↦ hr ▸ hv.map_le_one r⟩

variable (K) in
/-- The absolute value of the `k`-th power of a uniformizer is `q ^ (-k)`. -/
theorem ennAbs_zpow_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (k : ℤ) :
    ennAbs R K (algebraMap R K ϖ ^ k) = (Nat.card (ResidueField R) : ℝ≥0∞) ^ (-k) := by
  rw [ennAbs_apply, HeightOneSpectrum.adicAbvDef, valuation_algebraMap_zpow_of_irreducible K hϖ k,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
    ENNReal.coe_zpow (Nat.cast_ne_zero.2 Nat.card_pos.ne'), ENNReal.coe_natCast]

variable (K) in
/-- The absolute values of a family of powers of a uniformizer multiply to a power of `q`. -/
theorem prod_ennAbs_zpow_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) {ι : Type*} (s : Finset ι)
    (a : ι → ℤ) :
    ∏ i ∈ s, ennAbs R K (algebraMap R K ϖ ^ a i) =
      (Nat.card (ResidueField R) : ℝ≥0∞) ^ (-∑ i ∈ s, a i) := by
  have h0 : IsUnit (algebraMap R K ϖ) := by simpa using hϖ.ne_zero
  rw [← map_prod, Finset.prod_zpow_eq_zpow_sum_of_isUnit s h0, ennAbs_zpow_of_irreducible K hϖ]

/-- The elements of `R` of absolute value one are its units. -/
@[simp]
theorem ennAbs_algebraMap_eq_one_iff {u : R} : ennAbs R K (algebraMap R K u) = 1 ↔ IsUnit u := by
  have hq : 1 < (Nat.card (ResidueField R) : ℝ≥0) := Nat.one_lt_cast.2 Finite.one_lt_card
  rw [ennAbs_apply, HeightOneSpectrum.adicAbvDef, ENNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ (ne_zero_of_lt hq) hq.ne',
    (integers_valuation_maximalIdeal K).isUnit_iff_valuation_eq_one]

/-- The units of `R` have absolute value one. -/
@[simp]
theorem ennAbs_algebraMap_units (u : Rˣ) : ennAbs R K (algebraMap R K u) = 1 :=
  ennAbs_algebraMap_eq_one_iff.2 u.isUnit

end TauCeti.IsDiscreteValuationRing
