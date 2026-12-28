/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Discrete.HasExtension
public import TauCeti.RingTheory.DedekindDomain.Different.FractionalTrace
public import TauCeti.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Valuation.FiniteExtension
public import TauCeti.RingTheory.Valuation.Discrete.FractionalIdeal

/-!
# Trace preimages for rank-one discrete valuations

The trace of a fractional power of the maximal ideal is characterized by the
normalized integer valuations on a finite separable extension. The different
exponent and ramification index give the exact rounded exponent, including
negative powers. The resulting valuation inequality applies without restricting
the residue field to be finite.

The additive estimate also holds for inseparable extensions because their trace is zero.

## Main results

* `Valuation.exists_trace_eq_iff_le_normalizedRealAddVal`: the exact valuation criterion for
  trace preimages in finite separable extensions.
* `Valuation.exists_trace_eq_one_le_normalizedRealAddVal`: a trace-one element with valuation
  at least the negative different exponent.
* `Valuation.normalizedRealAddVal_add_different_le_trace_add`: the additive trace bound with
  ramification rounding loss.

## References

* J.-P. Serre, *Local Fields*, Chapter III, §3, Proposition 7.
-/

open scoped nonZeroDivisors
open IsLocalRing FractionalIdeal

public section

namespace Valuation

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) [v.IsRankOneDiscrete]

section Trace

variable {L Δ : Type*} [Field L] [LinearOrderedCommGroupWithZero Δ]
  [Algebra K L] (w : Valuation L Δ) [v.HasExtension w]
  [Module.Finite v.valuationSubring w.valuationSubring]

local notation "d" => multiplicity (maximalIdeal w.valuationSubring)
  (differentIdeal v.valuationSubring w.valuationSubring)
local notation "e" => w.ramificationIdx K

/-- An element of the base has an exact trace preimage with an assigned lower valuation
bound if and only if its own valuation is at least the rounded trace-ideal exponent. -/
theorem exists_trace_eq_iff_le_normalizedRealAddVal [Algebra.IsSeparable K L] (m : ℤ) (y : K) :
    haveI : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
    haveI : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
    (∃ x : L, ((m : ℝ) : WithTop ℝ) ≤ w.normalizedRealAddVal x ∧
      Algebra.trace K L x = y) ↔
      (((((m + d) / e : ℤ) : ℝ) : WithTop ℝ)) ≤ v.normalizedRealAddVal y := by
  have : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
  have : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
  simp only [← mem_maximalIdeal_zpow_iff_le_normalizedRealAddVal]
  rw [← FractionalIdeal.mem_trace (A := v.valuationSubring),
    TauCeti.trace_maximalIdeal_zpow, ramificationIdx_eq_ideal_ramificationIdx v w]

/-- A trace-one element exists whose valuation is an integer at least the negative different
exponent, with the valuation normalized to give a uniformizer value one. -/
theorem exists_trace_eq_one_le_normalizedRealAddVal [Algebra.IsSeparable K L] :
    haveI : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
    haveI : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
    ∃ (x : L) (r : ℤ), Algebra.trace K L x = 1 ∧
      w.normalizedRealAddVal x = ((r : ℝ) : WithTop ℝ) ∧ -(d : ℤ) ≤ r := by
  have : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
  have : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
  obtain ⟨x, hx, htrace⟩ :=
    (exists_trace_eq_iff_le_normalizedRealAddVal v w (-(d : ℤ)) 1).mpr (by simp)
  have hxne : x ≠ 0 := by
    intro he
    rw [he, map_zero] at htrace
    exact zero_ne_one htrace
  obtain ⟨r, hr⟩ := w.exists_int_normalizedRealAddVal (w.ne_zero_iff.mpr hxne)
  rw [hr, WithTop.coe_le_coe] at hx
  exact ⟨x, r, htrace, hr, by exact_mod_cast hx⟩

/-- In the extension's integer normalization a trace gains at least the different exponent
with a rounding loss of at most the ramification index minus one. -/
theorem normalizedRealAddVal_add_different_le_trace_add (x : L) :
    haveI : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
    haveI : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
    w.normalizedRealAddVal x + d ≤
      w.normalizedRealAddVal (algebraMap K L (Algebra.trace K L x)) + (e - 1 : ℕ) := by
  have : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
  have : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
  rcases eq_or_ne (Algebra.trace K L x) 0 with ht | ht
  · simp [ht]
  have : Algebra.IsSeparable K L := by
    by_contra h
    exact ht (by simp [Algebra.trace_eq_zero_of_not_isSeparable h])
  have hx : x ≠ 0 := fun h ↦ ht (h ▸ map_zero _)
  obtain ⟨m, hm⟩ := w.exists_int_normalizedRealAddVal (w.ne_zero_iff.mpr hx)
  obtain ⟨n, hn⟩ := v.exists_int_normalizedRealAddVal (v.ne_zero_iff.mpr ht)
  have h := (exists_trace_eq_iff_le_normalizedRealAddVal v w m _).mp ⟨x, hm.ge, rfl⟩
  rw [hn, WithTop.coe_le_coe] at h
  have he : (0 : ℤ) < e := by exact_mod_cast HasExtension.ramificationIdx_pos v w
  have hdiv : (m + d) / e ≤ n := by exact_mod_cast h
  have hlt := (Int.ediv_lt_iff_lt_mul he).mp (Int.lt_add_one_iff.mpr hdiv)
  rw [hm, normalizedRealAddVal_algebraMap v w, hn]
  norm_cast
  rw [Nat.cast_sub (by omega : 1 ≤ e)]
  push_cast
  rw [nsmul_eq_mul]
  have hle : m + (d : ℤ) ≤ (n + 1) * (e : ℤ) - 1 := by omega
  rw [add_mul, one_mul] at hle
  have hleR : (m : ℝ) + d ≤ (n : ℝ) * e + e - 1 := by exact_mod_cast hle
  linarith

end Trace

end Valuation
