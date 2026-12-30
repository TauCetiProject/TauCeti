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
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The normalized absolute value of a discrete valuation ring with finite residue field

Let `O` be a valuation subring of a field `K` that is a discrete valuation ring with finite residue
field of `q` elements. The normalized absolute value of `K` takes the value `q⁻¹` at a uniformizer
`ϖ`. This file defines it with values in `ℝ≥0∞`. For `k : ℕ`, the inverse of the absolute value of
`ϖ ^ k` is the index of `ϖ ^ k O` in `O`. The formula for this index is proved here for any
valuation subring and any residue field.

## Main definitions

* `ValuationSubring.ennAbs`: the normalized absolute value of `K`, with values in `ℝ≥0∞`.

## Main results

* `ValuationSubring.relIndex_leAddSubgroup_pow`: the index of `ϖ ^ k O` in `O` is `q ^ k`.
* `ValuationSubring.ennAbs_apply`: the absolute value in terms of the normalized valuation.
* `ValuationSubring.ennAbs_zpow`, `ValuationSubring.prod_ennAbs_zpow`: the absolute value of a power
  of a uniformizer, and of a product of such powers.
-/

public section

open scoped ENNReal NNReal

open IsLocalRing

namespace ValuationSubring

/-- For an irreducible element `ϖ` of a valuation subring `O`, the index of `{z | v z ≤ v (ϖ ^ k)}`
in `O` is `q ^ k`, where `q = Nat.card (IsLocalRing.ResidueField O)`. -/
theorem relIndex_leAddSubgroup_pow {K : Type*} [Field K] (O : ValuationSubring K) {ϖ : O}
    (hϖ : Irreducible ϖ) (k : ℕ) :
    (O.valuation.leAddSubgroup (O.valuation ((ϖ : K) ^ k))).relIndex O.toSubring.toAddSubgroup =
      Nat.card (ResidueField O) ^ k := by
  have hlt : O.valuation (ϖ : K) < 1 := (O.valuation_lt_one_iff ϖ).1 hϖ.not_isUnit
  have hmax (x : K) (hx : O.valuation x < 1) : O.valuation x ≤ O.valuation ϖ := by
    lift x to O using (O.valuation_le_one_iff x).1 hx.le
    have hdvd : ϖ ∣ x := by
      obtain h | h := ValuationRing.dvd_total ϖ x
      · exact h
      · exact (hϖ.dvd_iff.1 h).elim (fun hu ↦ absurd hu ((O.valuation_lt_one_iff x).2 hx))
          fun ha ↦ ha.dvd
    obtain ⟨y, rfl⟩ := hdvd
    simpa using mul_le_of_le_one_right' (O.valuation_le_one y)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, O.relIndex_leAddSubgroup_mul (by simpa using pow_le_one hlt.le k) hlt.le
      (by simpa using hϖ.ne_zero), ih, O.relIndex_leAddSubgroup_eq_card_residueField hlt hmax,
      pow_succ]

variable {K : Type*} [Field K] (O : ValuationSubring K) [IsDiscreteValuationRing O]
  [Finite (ResidueField O)]

/-- The normalized absolute value of `K` for a valuation subring `O` that is a discrete valuation
ring with finite residue field of `q` elements, with values in `ℝ≥0∞`: a uniformizer has absolute
value `q⁻¹`. The values lie in `ℝ≥0∞` because it is used to compare sums there. -/
noncomputable def ennAbs : K →*₀ ℝ≥0∞ :=
  ENNReal.ofNNRealHom.toMonoidWithZeroHom.comp <|
    (WithZeroMulInt.toNNReal (e := Nat.card (ResidueField O))
      (Nat.cast_ne_zero.2 Nat.card_pos.ne')).comp
      ((IsDiscreteValuationRing.maximalIdeal O).valuation K : K →*₀ _)

variable {O}

/-- The absolute value of `x` is `q ^ n` if the normalized valuation of `x` is `exp n`, and zero if
`x = 0`. -/
theorem ennAbs_apply (x : K) :
    O.ennAbs x = (WithZeroMulInt.toNNReal (e := Nat.card (ResidueField O))
      (Nat.cast_ne_zero.2 Nat.card_pos.ne')
      ((IsDiscreteValuationRing.maximalIdeal O).valuation K x) : ℝ≥0) :=
  (rfl)

/-- The absolute value of an element is finite. -/
@[simp]
theorem ennAbs_ne_top (x : K) : O.ennAbs x ≠ ∞ := by
  rw [ennAbs_apply]
  exact ENNReal.coe_ne_top

/-- An element and its negative have the same absolute value. -/
@[simp]
theorem ennAbs_neg (x : K) : O.ennAbs (-x) = O.ennAbs x := by
  rw [ennAbs_apply, ennAbs_apply, Valuation.map_neg]

/-- The absolute value of the `k`-th power of a uniformizer is `q ^ (-k)`. -/
theorem ennAbs_zpow {ϖ : O} (hϖ : Irreducible ϖ) (k : ℤ) :
    O.ennAbs ((ϖ : K) ^ k) = (Nat.card (ResidueField O) : ℝ≥0∞) ^ (-k) := by
  rw [ennAbs_apply, ← O.algebraMap_apply,
    TauCeti.IsDiscreteValuationRing.valuation_algebraMap_zpow_of_irreducible K hϖ k,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
    ENNReal.coe_zpow (Nat.cast_ne_zero.2 Nat.card_pos.ne'), ENNReal.coe_natCast]

/-- The absolute values of a family of powers of a uniformizer multiply to a power of `q`. -/
theorem prod_ennAbs_zpow {ϖ : O} (hϖ : Irreducible ϖ) {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    ∏ i ∈ s, O.ennAbs ((ϖ : K) ^ a i) =
      (Nat.card (ResidueField O) : ℝ≥0∞) ^ (-∑ i ∈ s, a i) := by
  have h0 : IsUnit (ϖ : K) := by simpa using hϖ.ne_zero
  rw [← map_prod, Finset.prod_zpow_eq_zpow_sum_of_isUnit s h0, ennAbs_zpow hϖ]

/-- The units of `O` have absolute value one. -/
theorem ennAbs_eq_one_of_isUnit {u : O} (hu : IsUnit u) : O.ennAbs (u : K) = 1 := by
  rw [ennAbs_apply, ← O.algebraMap_apply,
    (TauCeti.IsDiscreteValuationRing.integers_valuation_maximalIdeal
      K).isUnit_iff_valuation_eq_one.1 hu, map_one, ENNReal.coe_one]

end ValuationSubring
