/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.NaturalCoefficients
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Evaluating quotients by a geometric denominator `1 - B`

If three power series satisfy `C * (1 - B) = A`, their coefficients obey the renewal recurrence
`cₙ = aₙ + ∑_{i + j = n} cᵢ bⱼ`. Consequently, for a radius `ρ ≥ 0` at which the coefficient
majorants `Aρ = ∑ ‖aₙ‖ ρⁿ` and `Bρ = ∑ ‖bₙ‖ ρⁿ` are finite with `Bρ < 1`, the renewal inequality
(`TauCeti.tsum_le_div_of_le_add_sum_antidiagonal`) shows that the majorant `Cρ = ∑ ‖cₙ‖ ρⁿ` is
finite as well, with the explicit bound `Cρ ≤ Aρ / (1 - Bρ)`. No condition on the constant
coefficient of `B` is needed. At every point `x` of the closed ball `‖x‖ ≤ ρ` of a complete normed
algebra with a bounded scalar action, the three series converge absolutely
(`PowerSeries.summable_norm_smul_pow_of_norm_le`), `C(x) (1 - B(x)) = A(x)`, and truncating `C(x)`
before degree `N` costs at most `Aρ / (1 - Bρ) * (‖x‖ / ρ) ^ N`; over a complete normed field,
`C(x) = A(x) / (1 - B(x))`.

These are the whole-series bounds that turn the formal identity `C * (1 - B) = A` into an identity
of convergent sums with a certified radius. When `A` and `B` have natural coefficients, the
majorants are the values at `ρ` themselves, so `∑ cₙ ρⁿ = A(ρ) / (1 - B(ρ))`; by
`PowerSeries.hasNaturalCoefficients_of_mul_one_sub_eq`, `C` then has natural coefficients too,
when the constant coefficient of `B` vanishes.

## Main results

* `PowerSeries.coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq`: the renewal recurrence.
* `PowerSeries.summable_norm_coeff_mul_pow_of_mul_one_sub_eq`,
  `PowerSeries.tsum_norm_coeff_mul_pow_le_of_mul_one_sub_eq`: `Cρ` is finite and at most
  `Aρ / (1 - Bρ)`.
* `PowerSeries.evalAt_mul_one_sub_evalAt_of_mul_one_sub_eq`: `C(x) (1 - B(x)) = A(x)` for
  `‖x‖ ≤ ρ`.
* `PowerSeries.norm_evalAt_sub_sum_range_le_of_mul_one_sub_eq`: the explicit tail bound.
* `PowerSeries.hasSum_coeff_mul_pow_of_mul_one_sub_eq`: over a complete normed field,
  `∑ cₙ xⁿ = A(x) / (1 - B(x))` for `‖x‖ ≤ ρ`.
* `PowerSeries.hasSum_coeff_mul_pow_of_hasNaturalCoefficients_of_mul_one_sub_eq`: for real `A`,
  `B` with natural coefficients and `C * (1 - B) = A`, `∑ cₙ ρⁿ = A(ρ) / (1 - B(ρ))`.
-/

public section

open Finset

namespace PowerSeries

/-- **Renewal recurrence.** If `C * (1 - B) = A`, then `cₙ = aₙ + ∑_{i + j = n} cᵢ bⱼ`. -/
theorem coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq {R : Type*} [Ring R] {A B C : R⟦X⟧}
    (hC : C * (1 - B) = A) (n : ℕ) :
    coeff n C = coeff n A + ∑ p ∈ antidiagonal n, coeff p.1 C * coeff p.2 B := by
  rw [← coeff_mul, ← map_add, ← hC, mul_sub, mul_one, sub_add_cancel]

section Majorant

variable {R : Type*} [SeminormedRing R] {A B C : R⟦X⟧} {ρ : ℝ}

/-- The weighted coefficient norms of `C` obey the renewal inequality driven by those of `A`
and `B`. -/
private theorem norm_coeff_mul_pow_le_of_mul_one_sub_eq (hC : C * (1 - B) = A) (hρ : 0 ≤ ρ)
    (n : ℕ) :
    ‖coeff n C‖ * ρ ^ n ≤ ‖coeff n A‖ * ρ ^ n +
      ∑ p ∈ antidiagonal n, (‖coeff p.1 C‖ * ρ ^ p.1) * (‖coeff p.2 B‖ * ρ ^ p.2) := by
  rw [coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq hC n, ← coeff_mul]
  exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hρ n)).trans
    (by rw [add_mul]; exact add_le_add le_rfl (norm_coeff_mul_mul_pow_le_sum_antidiagonal C B hρ n))

/-- **Certified radius for `A / (1 - B)`.** If `C * (1 - B) = A`, `ρ ≥ 0`, the weighted
coefficient norms `‖aₙ‖ ρⁿ` and `‖bₙ‖ ρⁿ` are summable and `∑ ‖bₙ‖ ρⁿ < 1`, then the weighted
coefficient norms `‖cₙ‖ ρⁿ` are summable. -/
theorem summable_norm_coeff_mul_pow_of_mul_one_sub_eq (hC : C * (1 - B) = A) (hρ : 0 ≤ ρ)
    (hA : Summable fun n ↦ ‖coeff n A‖ * ρ ^ n) (hB : Summable fun n ↦ ‖coeff n B‖ * ρ ^ n)
    (hlt : ∑' n, ‖coeff n B‖ * ρ ^ n < 1) :
    Summable fun n ↦ ‖coeff n C‖ * ρ ^ n :=
  TauCeti.summable_of_le_add_sum_antidiagonal (fun n ↦ by positivity) (fun n ↦ by positivity)
    hA hB hlt (norm_coeff_mul_pow_le_of_mul_one_sub_eq hC hρ)

/-- **Certified radius for `A / (1 - B)`.** If `C * (1 - B) = A`, `ρ ≥ 0`, the weighted
coefficient norms `‖bₙ‖ ρⁿ` are summable and `∑ ‖bₙ‖ ρⁿ < 1`, then
`∑ ‖cₙ‖ ρⁿ ≤ (∑ ‖aₙ‖ ρⁿ) / (1 - ∑ ‖bₙ‖ ρⁿ)`. When `∑ ‖aₙ‖ ρⁿ` diverges, so does `∑ ‖cₙ‖ ρⁿ`, and
both sides vanish. -/
theorem tsum_norm_coeff_mul_pow_le_of_mul_one_sub_eq (hC : C * (1 - B) = A) (hρ : 0 ≤ ρ)
    (hB : Summable fun n ↦ ‖coeff n B‖ * ρ ^ n) (hlt : ∑' n, ‖coeff n B‖ * ρ ^ n < 1) :
    ∑' n, ‖coeff n C‖ * ρ ^ n ≤
      (∑' n, ‖coeff n A‖ * ρ ^ n) / (1 - ∑' n, ‖coeff n B‖ * ρ ^ n) := by
  by_cases hA : Summable fun n ↦ ‖coeff n A‖ * ρ ^ n
  · exact TauCeti.tsum_le_div_of_le_add_sum_antidiagonal (fun n ↦ by positivity)
      (fun n ↦ by positivity) hA hB hlt (norm_coeff_mul_pow_le_of_mul_one_sub_eq hC hρ)
  -- Since `aₙ = cₙ - ∑_{i + j = n} cᵢ bⱼ`, a finite majorant for `C` would give one for `A`.
  have hCs : ¬Summable fun n ↦ ‖coeff n C‖ * ρ ^ n := fun hCs ↦ hA <| by
    have hnorm {F : R⟦X⟧} (hF : Summable fun n ↦ ‖coeff n F‖ * ρ ^ n) :
        Summable fun n ↦ ‖‖coeff n F‖ * ρ ^ n‖ := by
      simpa only [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖coeff _ F‖ * ρ ^ _)] using hF
    refine (hCs.add (summable_sum_mul_antidiagonal_of_summable_norm' (hnorm hCs) hCs (hnorm hB)
      hB)).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    rw [eq_sub_of_add_eq (coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq hC n).symm, ← coeff_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hρ n)).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl (norm_coeff_mul_mul_pow_le_sum_antidiagonal C B hρ n)
  rw [tsum_eq_zero_of_not_summable hCs, tsum_eq_zero_of_not_summable hA, zero_div]

end Majorant

section Evaluation

variable {R E : Type*} [SeminormedCommRing R] [NormedRing E] [Algebra R E] [IsBoundedSMul R E]
  [CompleteSpace E] {A B C : R⟦X⟧} {ρ : ℝ} {x : E}

/-- **Evaluation of `A / (1 - B)`.** In a complete normed algebra with a bounded scalar action,
if `C * (1 - B) = A`, the weighted coefficient norms `‖aₙ‖ ρⁿ` and `‖bₙ‖ ρⁿ` are summable and
`∑ ‖bₙ‖ ρⁿ < 1`, then `C(x) (1 - B(x)) = A(x)` at every `x` with `‖x‖ ≤ ρ`. -/
theorem evalAt_mul_one_sub_evalAt_of_mul_one_sub_eq (hC : C * (1 - B) = A)
    (hA : Summable fun n ↦ ‖coeff n A‖ * ρ ^ n) (hB : Summable fun n ↦ ‖coeff n B‖ * ρ ^ n)
    (hlt : ∑' n, ‖coeff n B‖ * ρ ^ n < 1) (hx : ‖x‖ ≤ ρ) :
    C.evalAt x * (1 - B.evalAt x) = A.evalAt x := by
  have hρ : 0 ≤ ρ := (norm_nonneg x).trans hx
  have hCx := summable_norm_smul_pow_of_norm_le
    (summable_norm_coeff_mul_pow_of_mul_one_sub_eq hC hρ hA hB hlt) hx
  have hBx := summable_norm_smul_pow_of_norm_le hB hx
  have h1x : Summable fun n ↦ ‖coeff n (1 : R⟦X⟧) • x ^ n‖ := by
    simpa only [Polynomial.coe_one] using summable_norm_coeff_coe_smul_pow (1 : Polynomial R) x
  have h1Bx : Summable fun n ↦ ‖coeff n (1 - B) • x ^ n‖ := by
    refine (h1x.add hBx).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [map_sub, sub_smul]
    exact norm_sub_le _ _
  have hnBx : Summable fun n ↦ ‖coeff n (-B) • x ^ n‖ := by simpa only [map_neg, neg_smul,
    norm_neg] using hBx
  rw [← hC, evalAt_mul_of_summable_norm hCx h1Bx, sub_eq_add_neg, sub_eq_add_neg,
    evalAt_add_of_summable_norm h1x hnBx, evalAt_neg, evalAt_one]

/-- **Tail bound for `A / (1 - B)`.** In a complete normed algebra with a bounded scalar action
and `‖1‖ = 1`, if `C * (1 - B) = A`, the weighted coefficient norms `‖aₙ‖ ρⁿ` and `‖bₙ‖ ρⁿ` are
summable and `∑ ‖bₙ‖ ρⁿ < 1`, then at every `x` with `‖x‖ ≤ ρ`, truncating `C(x)` before degree
`N` costs at most `(∑ ‖aₙ‖ ρⁿ) / (1 - ∑ ‖bₙ‖ ρⁿ) * (‖x‖ / ρ) ^ N`. -/
theorem norm_evalAt_sub_sum_range_le_of_mul_one_sub_eq [NormOneClass E] (hC : C * (1 - B) = A)
    (hA : Summable fun n ↦ ‖coeff n A‖ * ρ ^ n) (hB : Summable fun n ↦ ‖coeff n B‖ * ρ ^ n)
    (hlt : ∑' n, ‖coeff n B‖ * ρ ^ n < 1) (hx : ‖x‖ ≤ ρ) (N : ℕ) :
    ‖C.evalAt x - ∑ n ∈ range N, coeff n C • x ^ n‖ ≤
      (∑' n, ‖coeff n A‖ * ρ ^ n) / (1 - ∑' n, ‖coeff n B‖ * ρ ^ n) * (‖x‖ / ρ) ^ N := by
  have hρ : 0 ≤ ρ := (norm_nonneg x).trans hx
  exact (norm_evalAt_sub_sum_range_le
    (summable_norm_coeff_mul_pow_of_mul_one_sub_eq hC hρ hA hB hlt) hx N).trans
    (mul_le_mul_of_nonneg_right (tsum_norm_coeff_mul_pow_le_of_mul_one_sub_eq hC hρ hB hlt)
      (pow_nonneg (div_nonneg (norm_nonneg x) hρ) N))

end Evaluation

section Field

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {A B C : 𝕜⟦X⟧} {ρ : ℝ} {x : 𝕜}

/-- **Evaluation of `A / (1 - B)` on a closed disc.** Over a complete normed field, if
`C * (1 - B) = A`, the weighted coefficient norms `‖aₙ‖ ρⁿ` and `‖bₙ‖ ρⁿ` are summable and
`∑ ‖bₙ‖ ρⁿ < 1`, then `∑ cₙ xⁿ` converges to `A(x) / (1 - B(x))` at every `x` with
`‖x‖ ≤ ρ`. -/
theorem hasSum_coeff_mul_pow_of_mul_one_sub_eq (hC : C * (1 - B) = A)
    (hA : Summable fun n ↦ ‖coeff n A‖ * ρ ^ n) (hB : Summable fun n ↦ ‖coeff n B‖ * ρ ^ n)
    (hlt : ∑' n, ‖coeff n B‖ * ρ ^ n < 1) (hx : ‖x‖ ≤ ρ) :
    HasSum (fun n ↦ coeff n C * x ^ n) (A.evalAt x / (1 - B.evalAt x)) := by
  have hρ : 0 ≤ ρ := (norm_nonneg x).trans hx
  have hBx : ‖B.evalAt x‖ < 1 := by
    have := norm_evalAt_sub_sum_range_le hB hx 0
    rw [sum_range_zero, sub_zero, pow_zero, mul_one] at this
    exact this.trans_lt hlt
  have hne : 1 - B.evalAt x ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hBx
  have hCx : Summable fun n ↦ ‖coeff n C • x ^ n‖ := summable_norm_smul_pow_of_norm_le
    (summable_norm_coeff_mul_pow_of_mul_one_sub_eq hC hρ hA hB hlt) hx
  rw [← evalAt_mul_one_sub_evalAt_of_mul_one_sub_eq hC hA hB hlt hx, mul_div_cancel_right₀ _ hne]
  simpa only [smul_eq_mul] using hasSum_evalAt_of_summable_norm hCx

end Field

/-- **Positive quotients have a certified radius.** Let `A` and `B` be real power series with
natural coefficients and `C * (1 - B) = A`. If `ρ ≥ 0`, `∑ aₙ ρⁿ` and `∑ bₙ ρⁿ` converge and
`B(ρ) < 1`, then `∑ cₙ ρⁿ` converges to `A(ρ) / (1 - B(ρ))`. -/
theorem hasSum_coeff_mul_pow_of_hasNaturalCoefficients_of_mul_one_sub_eq {A B C : ℝ⟦X⟧}
    (hAn : HasNaturalCoefficients A) (hBn : HasNaturalCoefficients B) (hC : C * (1 - B) = A)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : Summable fun n ↦ coeff n A * ρ ^ n)
    (hB : Summable fun n ↦ coeff n B * ρ ^ n) (hlt : B.evalAt ρ < 1) :
    HasSum (fun n ↦ coeff n C * ρ ^ n) (A.evalAt ρ / (1 - B.evalAt ρ)) := by
  have hnorm {F : ℝ⟦X⟧} (hF : HasNaturalCoefficients F) (n : ℕ) :
      ‖coeff n F‖ * ρ ^ n = coeff n F * ρ ^ n := by
    obtain ⟨m, hm⟩ := (hasNaturalCoefficients_iff_coeff F).1 hF n
    rw [hm, Real.norm_natCast]
  have hev : B.evalAt ρ = ∑' n, ‖coeff n B‖ * ρ ^ n := by
    simp only [evalAt_def, smul_eq_mul, hnorm hBn]
  exact hasSum_coeff_mul_pow_of_mul_one_sub_eq hC (by simpa only [hnorm hAn] using hA)
    (by simpa only [hnorm hBn] using hB) (hev ▸ hlt) (by rw [Real.norm_of_nonneg hρ])

end PowerSeries
