/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Real.Sqrt

/-!
# Stratification over margins

A margin bound at a fixed margin `ρ > 0` says that, outside an event of probability at most
`δ`, every member `i` of a class satisfies

  `F i ≤ L ρ i + c / ρ + √(log (1 / δ) / (2 n))`,

where `F i` is a risk, `L ρ i` an empirical margin loss, nondecreasing in `ρ`, and `c / ρ`, with
`c ≥ 0`, a
complexity term. Such a bound cannot be applied at a margin read off the sample, since the
exceptional event depends on `ρ`. This file proves the version uniform in the margin
(`TauCeti.measureReal_exists_margin_lt_le`): outside a single event of probability at most `δ`,
every member and every margin `ρ ∈ (0, r]` satisfy

  `F i ≤ L ρ i + 2 c / ρ + √(log (log₂ (2 r / ρ)) / n) + √(log (2 / δ) / (2 n))`.

The proof stratifies the margins along the grid `ρ_k = r / 2 ^ k`, `k ≥ 1`. The bound at `ρ_k`
with confidence `δ / (2 k²)` fails with probability at most `δ / (2 k²)`, and these add up to at
most `δ` because `∑ 1 / k² ≤ 2`. Outside the union of these events, a margin `ρ` with
`ρ_k < ρ ≤ ρ_(k-1)` inherits the bound at `ρ_k`: the empirical margin loss only grows from
`ρ_k` to `ρ`, `c / ρ_k ≤ 2 c / ρ`, and `k ≤ log₂ (2 r / ρ)`, so that
`√(log (2 k² / δ) / (2 n)) ≤ √(log (2 / δ) / (2 n)) + √(log k / n)`.

The events need not be measurable: `Measure.real` is the real-valued outer measure, and the union
bound holds for outer measures. The statement is abstract in the risk, the loss and the class, so
that it applies to any margin bound of the form above, for instance to the classes of kernel
classifiers of norm at most one.

## Main results

* `TauCeti.measureReal_exists_margin_lt_le`: the margin bound uniform over `ρ ∈ (0, r]`.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018: Thm. 5.9 (p. 96), whose proof stratifies the margins along `ρ_k = r / 2 ^ k`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The deterministic step of the stratification: at a margin `ρ > 0` with `2 ^ k ρ ≤ r`, the
complexity and deviation terms of the bound at the grid point `r / 2 ^ (k + 1)` with confidence
`δ / (2 (k + 1)²)` are at most those of the uniform bound at `ρ`. -/
private theorem div_add_sqrt_le_of_le {r ρ c δ : ℝ} {k n : ℕ} (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hle : 2 ^ k * ρ ≤ r) :
    c / (r / 2 ^ (k + 1)) + √(Real.log (1 / (δ / (2 * ((k : ℝ) + 1) ^ 2))) / (2 * n)) ≤
      2 * c / ρ + √(Real.log (Real.logb 2 (2 * r / ρ)) / n) +
        √(Real.log (2 / δ) / (2 * n)) := by
  have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  -- The complexity term: `ρ ≤ 2 (r / 2 ^ (k + 1))`.
  have h2 : ρ ≤ 2 * (r / 2 ^ (k + 1)) := by
    rw [pow_succ, ← div_div, mul_div_cancel₀ _ two_ne_zero, le_div_iff₀ (by positivity), mul_comm]
    exact hle
  have hcpl : c / (r / 2 ^ (k + 1)) ≤ 2 * c / ρ := by
    rw [← mul_div_mul_left c _ two_ne_zero]
    exact div_le_div_of_nonneg_left (by positivity) hρ h2
  -- The deviation term: `log (2 (k + 1)² / δ) = log (2 / δ) + 2 log (k + 1)`.
  have hlog : Real.log (1 / (δ / (2 * ((k : ℝ) + 1) ^ 2))) / (2 * n) =
      Real.log (2 / δ) / (2 * n) + Real.log ((k : ℝ) + 1) / n := by
    rw [one_div_div, show 2 * ((k : ℝ) + 1) ^ 2 / δ = 2 / δ * ((k : ℝ) + 1) ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, add_div]
    push_cast
    rw [mul_div_mul_left _ _ two_ne_zero]
  -- `k + 1 ≤ log₂ (2 r / ρ)`, since `2 ^ (k + 1) ≤ 2 r / ρ`.
  have hk : (k : ℝ) + 1 ≤ Real.logb 2 (2 * r / ρ) := by
    have h2k : 2 ^ (k + 1) * ρ ≤ 2 * r := by
      rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc]
      gcongr
    have hpos : 0 < 2 * r / ρ :=
      div_pos (by nlinarith [mul_pos (pow_pos (two_pos : (0 : ℝ) < 2) (k + 1)) hρ]) hρ
    rw [Real.le_logb_iff_rpow_le one_lt_two hpos,
      show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      le_div_iff₀ hρ]
    exact h2k
  have hdev : √(Real.log (1 / (δ / (2 * ((k : ℝ) + 1) ^ 2))) / (2 * n)) ≤
      √(Real.log (2 / δ) / (2 * n)) + √(Real.log (Real.logb 2 (2 * r / ρ)) / n) := by
    rw [hlog]
    refine (Real.sqrt_add_le_add_sqrt _ _).trans (add_le_add_right ?_ _)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Real.log_le_log hK hk) n.cast_nonneg)
  linarith

/-- The confidences `δ / (2 (k + 1)²)` of the grid points add up to at most `δ`. -/
private theorem tsum_ofReal_div_two_mul_sq_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑' k : ℕ, ENNReal.ofReal (δ / (2 * ((k : ℝ) + 1) ^ 2)) ≤ ENNReal.ofReal δ := by
  refine ENNReal.tsum_le_of_sum_range_le fun m ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ k ∈ Finset.range m, (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1)
    rw [← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_eq_sum_range] at h
    simpa [add_comm] using h
  calc ∑ k ∈ Finset.range m, δ / (2 * ((k : ℝ) + 1) ^ 2)
      = δ / 2 * ∑ k ∈ Finset.range m, (((k : ℝ) + 1) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp
    _ ≤ δ / 2 * 2 := by gcongr
    _ = δ := by ring

/-- **Margin bounds uniform in the margin.** Let `F i` and `L ρ i` be random quantities indexed
by the members `i` of a class, with `L ρ i` nondecreasing in the margin `ρ ∈ (0, r]`, let
`c ≥ 0`, and suppose that for every margin `ρ ∈ (0, r]` and confidence `δ' ∈ (0, 1)` the event
that some member has `L ρ i + c / ρ + √(log (1 / δ') / (2 n)) < F i` has probability at most
`δ'`. Then for every `δ > 0` the event that some member and some margin `ρ ∈ (0, r]` have
`L ρ i + 2 c / ρ + √(log (log₂ (2 r / ρ)) / n) + √(log (2 / δ) / (2 n)) < F i` has probability at
most `δ`. Probabilities are outer probabilities: no event needs to be measurable. -/
theorem measureReal_exists_margin_lt_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] {F : ι → Ω → ℝ} {L : ℝ → ι → Ω → ℝ} {r c : ℝ} {n : ℕ}
    (hL : ∀ i ω, MonotoneOn (fun ρ ↦ L ρ i ω) (Ioc 0 r)) (hc : 0 ≤ c)
    (hF : ∀ ρ ∈ Ioc 0 r, ∀ δ' ∈ Ioo (0 : ℝ) 1,
      μ.real {ω | ∃ i, L ρ i ω + c / ρ + √(Real.log (1 / δ') / (2 * n)) < F i ω} ≤ δ')
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ∃ i, ∃ ρ ∈ Ioc 0 r, L ρ i ω + 2 * c / ρ +
        √(Real.log (Real.logb 2 (2 * r / ρ)) / n) + √(Real.log (2 / δ) / (2 * n)) < F i ω} ≤
      δ := by
  rcases le_or_gt 1 δ with h1 | h1
  · exact measureReal_le_one.trans h1
  rcases le_or_gt r 0 with hr | hr
  · convert hδ.le
    simp [Ioc_eq_empty_of_le hr]
  -- The bad event at the grid point `r / 2 ^ (k + 1)` with confidence `δ / (2 (k + 1)²)`.
  set E : ℕ → Set Ω := fun k ↦ {ω | ∃ i, L (r / 2 ^ (k + 1)) i ω + c / (r / 2 ^ (k + 1)) +
    √(Real.log (1 / (δ / (2 * ((k : ℝ) + 1) ^ 2))) / (2 * n)) < F i ω}
  have hρk : ∀ k : ℕ, r / 2 ^ (k + 1) ∈ Ioc 0 r := fun k ↦
    ⟨by positivity, div_le_self hr.le (one_le_pow₀ (by norm_num))⟩
  have hsub : {ω | ∃ i, ∃ ρ ∈ Ioc 0 r, L ρ i ω + 2 * c / ρ +
      √(Real.log (Real.logb 2 (2 * r / ρ)) / n) + √(Real.log (2 / δ) / (2 * n)) < F i ω} ⊆
      ⋃ k, E k := by
    rintro ω ⟨i, ρ, ⟨hρ, hρr⟩, hlt⟩
    -- `ρ` lies between the grid points `r / 2 ^ (k + 1)` and `r / 2 ^ k`.
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hρ).2 hρr) (one_lt_two (α := ℝ))
    have hmono : L (r / 2 ^ (k + 1)) i ω ≤ L ρ i ω :=
      hL i ω (hρk k) ⟨hρ, hρr⟩ ((div_le_iff₀ (by positivity)).2 ((div_lt_iff₀' hρ).1 hk2).le)
    have hdet := div_add_sqrt_le_of_le (n := n) hc hρ hδ ((le_div_iff₀ hρ).1 hk1)
    exact mem_iUnion.2 ⟨k, i, by linarith⟩
  have hEk : ∀ k : ℕ, μ (E k) ≤ ENNReal.ofReal (δ / (2 * ((k : ℝ) + 1) ^ 2)) := by
    intro k
    have hK : (1 : ℝ) < 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith [k.cast_nonneg (α := ℝ)]
    have hδk : δ / (2 * ((k : ℝ) + 1) ^ 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_self hδ hK).trans h1⟩
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hF _ (hρk k) _ hδk)
  refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
  calc μ _ ≤ μ (⋃ k, E k) := measure_mono hsub
    _ ≤ ∑' k, μ (E k) := measure_iUnion_le E
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (δ / (2 * ((k : ℝ) + 1) ^ 2)) := tsum_le_tsum hEk
    _ ≤ ENNReal.ofReal δ := tsum_ofReal_div_two_mul_sq_le hδ.le

end TauCeti
