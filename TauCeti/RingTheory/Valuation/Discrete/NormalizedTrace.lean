/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Discrete.Trace
public import Mathlib.FieldTheory.NormalizedTrace
public import TauCeti.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Nat.PadicValNat

/-!
# Norm bounds for normalized traces

For a finite extension of a characteristic-zero complete discretely normed
ultrametric field, the different exponent and the ramification rounding loss
bound the normalized trace, taking into account the actual extension degree.

The norm bound is also expressed with a real exponent by normalizing the
discrete order using an element of norm strictly below one, especially the
residue characteristic p. This permits small summable losses in towers.
-/

open scoped NNReal
open IsLocalRing

public section

namespace TauCeti

variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [CharZero K]
  [(NormedField.valuation (K := K)).IsRankOneDiscrete]

local notation "v" => (NormedField.valuation (K := K))
local notation "w" => spectralValuation K L

noncomputable local instance : Module.Finite (v).valuationSubring (w).valuationSubring :=
  spectralValuation_valuationSubring_moduleFinite K L
local instance : Module.IsTorsionFree (v).valuationSubring (w).valuationSubring :=
  Valuation.isTorsionFree_valuationSubring v w

local notation "d" =>
  multiplicity (maximalIdeal (Valuation.valuationSubring (spectralValuation K L)))
    (differentIdeal (Valuation.valuationSubring (NormedField.valuation (K := K)))
      (Valuation.valuationSubring (spectralValuation K L)))
local notation "e" => Valuation.ramificationIdx (spectralValuation K L) K

/-- If the valuation of a scalar absorbs the loss in the normalized trace, multiplying by that
scalar makes the normalized trace nonexpanding. This uses the different and full rounding loss
and applies to any complete discretely normed ultrametric base of characteristic zero. -/
theorem spectralValuation_mul_normalizedTrace_le_of_different_loss (c : K)
    (h : (w).normalizedRealAddVal (algebraMap K L (Module.finrank K L : K)) + (e - 1 : ℕ) ≤
      (d : WithTop ℝ) + (w).normalizedRealAddVal (algebraMap K L c)) (x : L) :
    w (algebraMap K L (c * Algebra.normalizedTrace K L x)) ≤ w x := by
  have hD : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  have ht : Algebra.trace K L x = (Module.finrank K L : K) * Algebra.normalizedTrace K L x := by
    rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD), one_mul]
  have hv := spectral_normalizedRealAddVal_add_different_le_trace_add K L x
  rw [ht, map_mul, AddValuation.map_mul] at hv
  rw [← (w).normalizedRealAddVal_le_normalizedRealAddVal_iff, map_mul, AddValuation.map_mul]
  apply (WithTop.add_le_add_iff_right (z := (d : WithTop ℝ)) (by simp)).mp
  apply hv.trans
  have hh := add_le_add h (le_refl ((w).normalizedRealAddVal
    (algebraMap K L (Algebra.normalizedTrace K L x))))
  convert hh using 1 <;> ac_rfl

/-- The different and rounding loss bound the norm of the normalized trace via the inverse
norm of any nonzero scalar whose valuation absorbs that loss. -/
theorem norm_normalizedTrace_le_of_different_loss (c : K) (hc : c ≠ 0)
    (h : (w).normalizedRealAddVal (algebraMap K L (Module.finrank K L : K)) + (e - 1 : ℕ) ≤
      (d : WithTop ℝ) + (w).normalizedRealAddVal (algebraMap K L c)) (x : L) :
    ‖Algebra.normalizedTrace K L x‖ ≤ ‖c‖⁻¹ * spectralNorm K L x := by
  have hv := spectralValuation_mul_normalizedTrace_le_of_different_loss K L c h x
  rw [← NNReal.coe_le_coe, coe_spectralValuation, coe_spectralValuation,
    spectralNorm_extends, norm_mul] at hv
  rw [mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ (norm_pos_iff.mpr hc)).2 (by simpa only [mul_comm] using hv)

/-- The spectral norm of a nonzero element can be recovered from its discrete order relative
to any element of norm strictly between zero and one. -/
theorem spectralNorm_eq_rpow_order_ratio {b x : L}
    (hb : b ≠ 0) (hb1 : spectralNorm K L b < 1) (hx : x ≠ 0) :
    spectralNorm K L x = spectralNorm K L b ^
      ((Valuation.ord (w).discreteNormalization x : ℝ) /
        (Valuation.ord (w).discreteNormalization b : ℝ)) := by
  let r : ℝ := ((Valuation.IsRankOneDiscrete.generator w : ℝ≥0) : ℝ)
  let u := (w).discreteNormalization
  have hn (a : L) (ha : a ≠ 0) : spectralNorm K L a = r ^ (Valuation.ord u a : ℝ) := by
    have hv := ((w).ord_discreteNormalization_eq_iff ((w).ne_zero_iff.mpr ha)).mp rfl
    rw [Real.rpow_intCast, ← coe_spectralValuation]
    have hvR := congrArg (fun y : ℝ≥0 ↦ (y : ℝ)) hv
    simpa only [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, r, u] using hvR
  have hr : 0 ≤ r := NNReal.coe_nonneg _
  have hbv : w b < 1 := by
    rwa [← NNReal.coe_lt_coe, coe_spectralValuation, NNReal.coe_one]
  have hpos : 0 < Valuation.ord u b := by
    rw [← Valuation.ord_one u]
    exact (Valuation.ord_lt_ord_iff_valuation_gt u (by simp) (u.ne_zero_iff.mpr hb)).mpr
      (by rw [map_one]; exact (w).discreteNormalization_lt_one_iff.mpr hbv)
  rw [hn x hx, hn b hb, ← Real.rpow_mul hr]
  congr 1
  change (Valuation.ord u x : ℝ) = (Valuation.ord u b : ℝ) *
    ((Valuation.ord u x : ℝ) / (Valuation.ord u b : ℝ))
  field_simp [Int.cast_ne_zero.mpr hpos.ne']

/-- A real-valued loss bound in the normalization in which b has valuation one yields a
norm estimate for the normalized trace. The real exponent is useful for summable losses
across a tower of finite extensions. -/
theorem norm_normalizedTrace_le_rpow_of_different_loss {b : K} (hb : b ≠ 0) (hb1 : ‖b‖ < 1)
    (B : ℝ)
    (h : (Valuation.ord (w).discreteNormalization
        (algebraMap K L (Module.finrank K L : K)) : ℝ) + (e - 1 : ℕ) ≤
      (d : ℝ) + B * (Valuation.ord (w).discreteNormalization (algebraMap K L b) : ℝ))
    (x : L) : ‖Algebra.normalizedTrace K L x‖ ≤ ‖b‖ ^ (-B) * spectralNorm K L x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [spectralNorm_zero]
  rcases eq_or_ne (Algebra.normalizedTrace K L x) 0 with ht0 | ht0
  · rw [ht0, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (spectralNorm_nonneg x)
  let u := (w).discreteNormalization
  let z := algebraMap K L (Algebra.normalizedTrace K L x)
  let a := algebraMap K L b
  let D := algebraMap K L (Module.finrank K L : K)
  have hz : z ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ht0
  have ha : a ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hb
  have hD : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  have hD0 : D ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr (Nat.cast_ne_zero.mpr hD)
  have ht : Algebra.trace K L x = (Module.finrank K L : K) * Algebra.normalizedTrace K L x := by
    rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD), one_mul]
  have hv := spectral_normalizedRealAddVal_add_different_le_trace_add K L x
  rw [ht, map_mul, AddValuation.map_mul] at hv
  change (w).normalizedRealAddVal x + d ≤
    (w).normalizedRealAddVal D + (w).normalizedRealAddVal z + (e - 1 : ℕ) at hv
  rw [(w).normalizedRealAddVal_of_map_ne_zero ((w).ne_zero_iff.mpr hx),
    (w).normalizedRealAddVal_of_map_ne_zero ((w).ne_zero_iff.mpr hD0),
    (w).normalizedRealAddVal_of_map_ne_zero ((w).ne_zero_iff.mpr hz)] at hv
  have hvR : (Valuation.ord u x : ℝ) + d ≤
      (Valuation.ord u D : ℝ) + (Valuation.ord u z : ℝ) + (e - 1 : ℕ) := by
    exact_mod_cast hv
  have hanorm : spectralNorm K L a < 1 := by
    rwa [show a = algebraMap K L b from rfl, spectralNorm_extends]
  have hav : w a < 1 := by rwa [← NNReal.coe_lt_coe, coe_spectralValuation, NNReal.coe_one]
  have hapos : 0 < Valuation.ord u a := by
    rw [← Valuation.ord_one u]
    exact (Valuation.ord_lt_ord_iff_valuation_gt u (by simp) (u.ne_zero_iff.mpr ha)).mpr
      (by rw [map_one]; exact (w).discreteNormalization_lt_one_iff.mpr hav)
  have hp : (0 : ℝ) < Valuation.ord u a := by exact_mod_cast hapos
  change (Valuation.ord u D : ℝ) + (e - 1 : ℕ) ≤ d + B * (Valuation.ord u a : ℝ) at h
  have hle : (Valuation.ord u x : ℝ) - B * Valuation.ord u a ≤ Valuation.ord u z := by linarith
  have hdiv : (Valuation.ord u x : ℝ) / Valuation.ord u a - B ≤
      (Valuation.ord u z : ℝ) / Valuation.ord u a := by
    apply (le_div_iff₀ hp).mpr
    rwa [sub_mul, div_mul_cancel₀ _ hp.ne']
  rw [← spectralNorm_extends (K := K) (L := L) (Algebra.normalizedTrace K L x),
    ← spectralNorm_extends (K := K) (L := L) b]
  change spectralNorm K L z ≤ spectralNorm K L a ^ (-B) * spectralNorm K L x
  have hnormpos : 0 < spectralNorm K L a := by
    rw [show a = algebraMap K L b from rfl, spectralNorm_extends]
    exact norm_pos_iff.mpr hb
  rw [spectralNorm_eq_rpow_order_ratio K L ha hanorm hz,
    spectralNorm_eq_rpow_order_ratio K L ha hanorm hx,
    ← Real.rpow_add hnormpos]
  exact Real.rpow_le_rpow_of_exponent_ge hnormpos hanorm.le (by linarith)

/-- The order of a nonzero natural number in the spectral valuation is the order of p
times its p-adic divisibility exponent. -/
theorem spectralValuation_ord_natCast_eq_mul_padicValNat (p : ℕ) [Fact p.Prime]
    (hpK : ‖(p : K)‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    Valuation.ord (w).discreteNormalization (algebraMap K L (n : K)) =
      (padicValNat p n : ℤ) * Valuation.ord (w).discreteNormalization (algebraMap K L (p : K)) := by
  have he : w (algebraMap K L (n : K)) =
      w (algebraMap K L ((p : K) ^ padicValNat p n)) := by
    apply NNReal.eq
    rw [coe_spectralValuation, coe_spectralValuation, spectralNorm_extends, spectralNorm_extends,
      norm_pow, norm_natCast_eq_pow_multiplicity (Fact.out : p.Prime) hpK hn, Nat.padicValNat_def]
  rw [map_pow] at he
  have hw := (w).isEquiv_discreteNormalization.eq_iff.mpr he
  have ho : Valuation.ord (w).discreteNormalization (algebraMap K L (n : K)) =
      Valuation.ord (w).discreteNormalization ((algebraMap K L (p : K)) ^ padicValNat p n) := by
    rw [Valuation.ord_def, Valuation.ord_def, hw]
  rwa [Valuation.ord_pow] at ho

/-- The real loss estimate for the normalized trace, in p-normalization, expressed in terms
of the p-adic valuation of the extension degree. -/
theorem norm_normalizedTrace_le_rpow_of_padicValNat_loss (p : ℕ) [Fact p.Prime]
    (hpK : ‖(p : K)‖ < 1) (B : ℝ)
    (h : (padicValNat p (Module.finrank K L) : ℝ) *
        (Valuation.ord (w).discreteNormalization (algebraMap K L (p : K)) : ℝ) + (e - 1 : ℕ) ≤
      (d : ℝ) + B * (Valuation.ord (w).discreteNormalization (algebraMap K L (p : K)) : ℝ))
    (x : L) : ‖Algebra.normalizedTrace K L x‖ ≤ ‖(p : K)‖ ^ (-B) * spectralNorm K L x := by
  apply norm_normalizedTrace_le_rpow_of_different_loss K L
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hpK B _ x
  rw [spectralValuation_ord_natCast_eq_mul_padicValNat K L p hpK Module.finrank_pos.ne']
  exact_mod_cast h

end TauCeti
