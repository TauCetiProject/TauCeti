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

Let `O` be a valuation subring of a field `K` that is a discrete valuation ring with finite residue
field of `q` elements. The normalized absolute value of `K` takes the value `q⁻¹` at a uniformizer
`ϖ`. This file defines it with values in `ℝ≥0∞`. For `k : ℕ`, the inverse of the absolute value of
`ϖ ^ k` is the index of `ϖ ^ k O` in `O`, which is `q ^ k` by
`ValuationSubring.relIndex_leAddSubgroup_pow_of_irreducible`.

## Main definitions

* `ValuationSubring.ennAbs`: the normalized absolute value of `K`, with values in `ℝ≥0∞`.

## Main results

* `ValuationSubring.ennAbs_apply`: the absolute value is Mathlib's adic absolute value with
  base `q`.
* `ValuationSubring.ennAbs_le_one_iff`, `ValuationSubring.ennAbs_eq_one_iff`: its unit ball is `O`,
  and the elements of `O` of absolute value one are the units.
* `ValuationSubring.ennAbs_add_le_max`: the ultrametric inequality.
* `ValuationSubring.ennAbs_zpow_of_irreducible`, `ValuationSubring.prod_ennAbs_zpow_of_irreducible`:
  the absolute value of a power of a uniformizer, and of a product of such powers.
-/

public section

open scoped ENNReal NNReal

open IsDedekindDomain IsLocalRing

namespace ValuationSubring

variable {K : Type*} [Field K] (O : ValuationSubring K) [IsDiscreteValuationRing O]
  [Finite (ResidueField O)]

/-- The normalized absolute value of `K` for a valuation subring `O` that is a discrete valuation
ring with finite residue field of `q` elements, with values in `ℝ≥0∞`: a uniformizer has absolute
value `q⁻¹`. The values lie in `ℝ≥0∞` because it is used to compare sums there. -/
noncomputable def ennAbs : K →*₀ ℝ≥0∞ where
  toFun x := (IsDiscreteValuationRing.maximalIdeal O).adicAbvDef
    (Nat.one_lt_cast.2 Finite.one_lt_card : 1 < (Nat.card (ResidueField O) : ℝ≥0)) x
  map_zero' := by simp [HeightOneSpectrum.adicAbvDef]
  map_one' := by simp [HeightOneSpectrum.adicAbvDef]
  map_mul' _ _ := by simp [HeightOneSpectrum.adicAbvDef]

variable {O}

/-- The absolute value is the `𝔪`-adic absolute value of Mathlib with base `q`, for the maximal
ideal `𝔪` of `O`. -/
theorem ennAbs_apply (x : K) :
    O.ennAbs x = (IsDiscreteValuationRing.maximalIdeal O).adicAbvDef
      (Nat.one_lt_cast.2 Finite.one_lt_card : 1 < (Nat.card (ResidueField O) : ℝ≥0)) x :=
  (rfl)

/-- The absolute value of an element is finite. -/
@[simp]
theorem ennAbs_ne_top (x : K) : O.ennAbs x ≠ ∞ := by
  rw [ennAbs_apply]
  exact ENNReal.coe_ne_top

/-- An element and its negative have the same absolute value. -/
@[simp]
theorem ennAbs_neg (x : K) : O.ennAbs (-x) = O.ennAbs x := by
  rw [ennAbs_apply, ennAbs_apply, HeightOneSpectrum.adicAbvDef, HeightOneSpectrum.adicAbvDef,
    Valuation.map_neg]

/-- The absolute value satisfies the ultrametric inequality. -/
theorem ennAbs_add_le_max (x y : K) : O.ennAbs (x + y) ≤ max (O.ennAbs x) (O.ennAbs y) := by
  simp only [ennAbs_apply, ← ENNReal.coe_max, ENNReal.coe_le_coe]
  exact HeightOneSpectrum.isNonarchimedean_adicAbvDef _ _ x y

/-- The valuation ring `O` is the closed unit ball of the absolute value. -/
@[simp]
theorem ennAbs_le_one_iff {x : K} : O.ennAbs x ≤ 1 ↔ x ∈ O := by
  have hO := TauCeti.IsDiscreteValuationRing.integers_valuation_maximalIdeal (R := O) K
  have hq : 1 < (Nat.card (ResidueField O) : ℝ≥0) := Nat.one_lt_cast.2 Finite.one_lt_card
  rw [ennAbs_apply, HeightOneSpectrum.adicAbvDef, ENNReal.coe_le_one_iff]
  refine (WithZeroMulInt.toNNReal_le_one_iff hq).trans ?_
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [O.algebraMap_apply] using hO.map_le_one ⟨x, h⟩⟩
  obtain ⟨y, rfl⟩ := hO.exists_of_le_one h
  rw [O.algebraMap_apply]
  exact y.property

/-- The absolute value of the `k`-th power of a uniformizer is `q ^ (-k)`. -/
theorem ennAbs_zpow_of_irreducible {ϖ : O} (hϖ : Irreducible ϖ) (k : ℤ) :
    O.ennAbs ((ϖ : K) ^ k) = (Nat.card (ResidueField O) : ℝ≥0∞) ^ (-k) := by
  rw [ennAbs_apply, HeightOneSpectrum.adicAbvDef, ← O.algebraMap_apply,
    TauCeti.IsDiscreteValuationRing.valuation_algebraMap_zpow_of_irreducible K hϖ k,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
    ENNReal.coe_zpow (Nat.cast_ne_zero.2 Nat.card_pos.ne'), ENNReal.coe_natCast]

/-- The absolute values of a family of powers of a uniformizer multiply to a power of `q`. -/
theorem prod_ennAbs_zpow_of_irreducible {ϖ : O} (hϖ : Irreducible ϖ) {ι : Type*} (s : Finset ι)
    (a : ι → ℤ) :
    ∏ i ∈ s, O.ennAbs ((ϖ : K) ^ a i) =
      (Nat.card (ResidueField O) : ℝ≥0∞) ^ (-∑ i ∈ s, a i) := by
  have h0 : IsUnit (ϖ : K) := by simpa using hϖ.ne_zero
  rw [← map_prod, Finset.prod_zpow_eq_zpow_sum_of_isUnit s h0, ennAbs_zpow_of_irreducible hϖ]

/-- The elements of `O` of absolute value one are its units. -/
@[simp]
theorem ennAbs_eq_one_iff {u : O} : O.ennAbs (u : K) = 1 ↔ IsUnit u := by
  have hq : 1 < (Nat.card (ResidueField O) : ℝ≥0) := Nat.one_lt_cast.2 Finite.one_lt_card
  rw [ennAbs_apply, HeightOneSpectrum.adicAbvDef, ENNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ (ne_zero_of_lt hq) hq.ne', ← O.algebraMap_apply,
    (TauCeti.IsDiscreteValuationRing.integers_valuation_maximalIdeal
      K).isUnit_iff_valuation_eq_one]

/-- The units of `O` have absolute value one. -/
@[simp]
theorem ennAbs_coe_units (u : Oˣ) : O.ennAbs ((u : O) : K) = 1 :=
  ennAbs_eq_one_iff.2 u.isUnit

end ValuationSubring
