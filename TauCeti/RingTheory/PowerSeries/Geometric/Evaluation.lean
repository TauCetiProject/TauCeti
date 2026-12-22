/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Convergence

/-!
# Evaluating quotients by a geometric denominator `1 - B`

If three power series satisfy `C * (1 - B) = A`, their coefficients obey the renewal recurrence
`cₙ = aₙ + ∑_{i + j = n} cᵢ bⱼ`. Consequently, for a radius `ρ ≥ 0` at which the coefficient
majorants `Aρ = ∑ ‖aₙ‖ ρⁿ` and `Bρ = ∑ ‖bₙ‖ ρⁿ` are finite with `Bρ < 1`, the majorant
`Cρ = ∑ ‖cₙ‖ ρⁿ` is finite as well, with the explicit bound `Cρ ≤ Aρ / (1 - Bρ)`. No condition on
the constant coefficient of `B` is needed. At every point `x` of the closed ball `‖x‖ ≤ ρ` of a
complete normed algebra with a bounded scalar action, the three series converge absolutely
(`PowerSeries.summable_norm_smul_pow_of_norm_le`) and `C(x) (1 - B(x)) = A(x)`; over a complete
normed field, `C(x) = A(x) / (1 - B(x))`, and truncating `C(x)` before degree `N` costs at most
`Aρ / (1 - Bρ) * (‖x‖ / ρ) ^ N`.

These are the whole-series bounds that turn the formal identity `C * (1 - B) = A` into an identity
of convergent sums with a certified radius. When `A` and `B` have natural coefficients, the
majorants are the values at `ρ` themselves, so `∑ cₙ ρⁿ = Aρ / (1 - Bρ)`; by
`PowerSeries.hasNaturalCoefficients_of_mul_one_sub_eq`, `C` then has natural coefficients too,
when the constant coefficient of `B` vanishes.

## Main results

* `TauCeti.summable_of_le_add_sum_antidiagonal`, `TauCeti.tsum_le_div_of_le_add_sum_antidiagonal`:
  a nonnegative sequence `v` with `vₙ ≤ uₙ + ∑_{i + j = n} vᵢ wⱼ` for summable `u` and
  nonnegative summable `w` with `∑ w < 1` is summable, with `∑ v ≤ ∑ u / (1 - ∑ w)`.
* `PowerSeries.coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq`: the renewal recurrence.
* `PowerSeries.summable_norm_coeff_mul_pow_of_mul_one_sub_eq`,
  `PowerSeries.tsum_norm_coeff_mul_pow_le_of_mul_one_sub_eq`: `Cρ` is finite and at most
  `Aρ / (1 - Bρ)`.
* `PowerSeries.evalAt_mul_one_sub_evalAt_of_mul_one_sub_eq`: `C(x) (1 - B(x)) = A(x)` for
  `‖x‖ ≤ ρ`.
* `PowerSeries.hasSum_coeff_mul_pow_of_mul_one_sub_eq`: over a complete normed field,
  `∑ cₙ xⁿ = A(x) / (1 - B(x))` for `‖x‖ ≤ ρ`.
* `PowerSeries.norm_evalAt_sub_sum_range_le_of_mul_one_sub_eq`: the explicit tail bound.
* `PowerSeries.hasSum_intCast_coeff_mul_pow_of_mul_one_sub_eq`: for `A`, `B` over `ℕ` and
  `C * (1 - B) = A` over `ℤ`, `∑ cₙ ρⁿ = Aρ / (1 - Bρ)` in `ℝ`.
-/

public section

open Finset

namespace TauCeti

/-- The partial sums of a sequence obeying the renewal inequality satisfy
`(1 - ∑ w) ∑_{n < N} vₙ ≤ ∑_{n < N} uₙ`. -/
private theorem one_sub_tsum_mul_sum_range_le {u v w : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hw : ∀ n, 0 ≤ w n) (hws : Summable w)
    (h : ∀ n, v n ≤ u n + ∑ p ∈ antidiagonal n, v p.1 * w p.2) (N : ℕ) :
    (1 - ∑' n, w n) * ∑ n ∈ range N, v n ≤ ∑ n ∈ range N, u n := by
  have hconv : ∑ n ∈ range N, ∑ p ∈ antidiagonal n, v p.1 * w p.2 ≤
      (∑' n, w n) * ∑ n ∈ range N, v n := by
    rw [sum_congr rfl fun n _ ↦ Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ v i * w j) n]
    simp only [Nat.succ_eq_add_one]
    rw [sum_range_diag_flip N (fun i j ↦ v i * w j), mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hws.sum_le_tsum _ fun j _ ↦ hw j) (hv i)
  have := sum_le_sum fun n (_ : n ∈ range N) ↦ h n
  rw [sum_add_distrib] at this
  linarith

/-- **Renewal inequality.** If `v ≥ 0` satisfies `vₙ ≤ uₙ + ∑_{i + j = n} vᵢ wⱼ`, where `u` is
summable and `w ≥ 0` is summable with `∑ w < 1`, then `v` is summable. -/
theorem summable_of_le_add_sum_antidiagonal {u v w : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hw : ∀ n, 0 ≤ w n) (hus : Summable u) (hws : Summable w) (hlt : ∑' n, w n < 1)
    (h : ∀ n, v n ≤ u n + ∑ p ∈ antidiagonal n, v p.1 * w p.2) : Summable v := by
  refine summable_of_sum_range_le hv (c := (∑' n, |u n|) / (1 - ∑' n, w n)) fun N ↦ ?_
  rw [le_div_iff₀' (sub_pos.2 hlt)]
  refine (one_sub_tsum_mul_sum_range_le hv hw hws h N).trans ?_
  exact (sum_le_sum fun n _ ↦ le_abs_self (u n)).trans
    (hus.abs.sum_le_tsum _ fun n _ ↦ abs_nonneg (u n))

/-- **Renewal inequality.** If `v ≥ 0` satisfies `vₙ ≤ uₙ + ∑_{i + j = n} vᵢ wⱼ`, where `u` is
summable and `w ≥ 0` is summable with `∑ w < 1`, then `∑ v ≤ ∑ u / (1 - ∑ w)`. -/
theorem tsum_le_div_of_le_add_sum_antidiagonal {u v w : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (hw : ∀ n, 0 ≤ w n) (hus : Summable u) (hws : Summable w) (hlt : ∑' n, w n < 1)
    (h : ∀ n, v n ≤ u n + ∑ p ∈ antidiagonal n, v p.1 * w p.2) :
    ∑' n, v n ≤ (∑' n, u n) / (1 - ∑' n, w n) := by
  have hpos : 0 < 1 - ∑' n, w n := sub_pos.2 hlt
  refine le_of_tendsto_of_tendsto'
    (summable_of_le_add_sum_antidiagonal hv hw hus hws hlt h).hasSum.tendsto_sum_nat
    (hus.hasSum.tendsto_sum_nat.div_const _) fun N ↦ ?_
  rw [le_div_iff₀' hpos]
  exact one_sub_tsum_mul_sum_range_le hv hw hws h N

end TauCeti

namespace PowerSeries

/-- **Renewal recurrence.** If `C * (1 - B) = A`, then `cₙ = aₙ + ∑_{i + j = n} cᵢ bⱼ`. -/
theorem coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq {R : Type*} [Ring R] {A B C : R⟦X⟧}
    (hC : C * (1 - B) = A) (n : ℕ) :
    coeff n C = coeff n A + ∑ p ∈ antidiagonal n, coeff p.1 C * coeff p.2 B := by
  rw [← coeff_mul, ← map_add, ← hC, mul_sub, mul_one, sub_add_cancel]

section Majorant

variable {R : Type*} [SeminormedRing R] {A B C : R⟦X⟧} {ρ : ℝ}

/-- The weighted norm of a Cauchy-product coefficient is at most the Cauchy product of the
weighted coefficient norms. -/
private theorem norm_sum_antidiagonal_mul_pow_le (F G : R⟦X⟧) (hρ : 0 ≤ ρ) (n : ℕ) :
    ‖∑ p ∈ antidiagonal n, coeff p.1 F * coeff p.2 G‖ * ρ ^ n ≤
      ∑ p ∈ antidiagonal n, (‖coeff p.1 F‖ * ρ ^ p.1) * (‖coeff p.2 G‖ * ρ ^ p.2) := by
  refine (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum fun p _ ↦ norm_mul_le _ _)) (pow_nonneg hρ n)).trans_eq ?_
  rw [sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← mem_antidiagonal.1 hp, pow_add]
  ring

/-- The weighted coefficient norms of `C` obey the renewal inequality driven by those of `A`
and `B`. -/
private theorem norm_coeff_mul_pow_le_of_mul_one_sub_eq (hC : C * (1 - B) = A) (hρ : 0 ≤ ρ)
    (n : ℕ) :
    ‖coeff n C‖ * ρ ^ n ≤ ‖coeff n A‖ * ρ ^ n +
      ∑ p ∈ antidiagonal n, (‖coeff p.1 C‖ * ρ ^ p.1) * (‖coeff p.2 B‖ * ρ ^ p.2) := by
  rw [coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq hC n]
  exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hρ n)).trans
    (by rw [add_mul]; exact add_le_add le_rfl (norm_sum_antidiagonal_mul_pow_le C B hρ n))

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
    rw [eq_sub_of_add_eq (coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq hC n).symm]
    exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hρ n)).trans
      (by rw [add_mul]; exact add_le_add le_rfl (norm_sum_antidiagonal_mul_pow_le C B hρ n))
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

/-- **Tail bound for `A / (1 - B)`.** Under the hypotheses of
`PowerSeries.hasSum_coeff_mul_pow_of_mul_one_sub_eq`, truncating `C(x)` before degree `N` costs at
most `(∑ ‖aₙ‖ ρⁿ) / (1 - ∑ ‖bₙ‖ ρⁿ) * (‖x‖ / ρ) ^ N`. -/
theorem norm_evalAt_sub_sum_range_le_of_mul_one_sub_eq (hC : C * (1 - B) = A)
    (hA : Summable fun n ↦ ‖coeff n A‖ * ρ ^ n) (hB : Summable fun n ↦ ‖coeff n B‖ * ρ ^ n)
    (hlt : ∑' n, ‖coeff n B‖ * ρ ^ n < 1) (hx : ‖x‖ ≤ ρ) (N : ℕ) :
    ‖C.evalAt x - ∑ n ∈ range N, coeff n C * x ^ n‖ ≤
      (∑' n, ‖coeff n A‖ * ρ ^ n) / (1 - ∑' n, ‖coeff n B‖ * ρ ^ n) * (‖x‖ / ρ) ^ N := by
  have hρ : 0 ≤ ρ := (norm_nonneg x).trans hx
  simpa only [smul_eq_mul] using (norm_evalAt_sub_sum_range_le
    (summable_norm_coeff_mul_pow_of_mul_one_sub_eq hC hρ hA hB hlt) hx N).trans
    (mul_le_mul_of_nonneg_right (tsum_norm_coeff_mul_pow_le_of_mul_one_sub_eq hC hρ hB hlt)
      (pow_nonneg (div_nonneg (norm_nonneg x) hρ) N))

end Field

/-- **Positive quotients have a certified radius.** Let `A` and `B` have natural coefficients
and let `C` be an integer series with `C * (1 - B) = A`. If `ρ ≥ 0`, `∑ aₙ ρⁿ` and `∑ bₙ ρⁿ`
converge and `∑ bₙ ρⁿ < 1`, then `∑ cₙ ρⁿ` converges to `(∑ aₙ ρⁿ) / (1 - ∑ bₙ ρⁿ)`. -/
theorem hasSum_intCast_coeff_mul_pow_of_mul_one_sub_eq {A B : ℕ⟦X⟧} {C : ℤ⟦X⟧}
    (hC : C * (1 - B.map (Nat.castRingHom ℤ)) = A.map (Nat.castRingHom ℤ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : Summable fun n ↦ ((coeff n A : ℕ) : ℝ) * ρ ^ n)
    (hB : Summable fun n ↦ ((coeff n B : ℕ) : ℝ) * ρ ^ n)
    (hlt : ∑' n, ((coeff n B : ℕ) : ℝ) * ρ ^ n < 1) :
    HasSum (fun n ↦ ((coeff n C : ℤ) : ℝ) * ρ ^ n)
      ((∑' n, ((coeff n A : ℕ) : ℝ) * ρ ^ n) / (1 - ∑' n, ((coeff n B : ℕ) : ℝ) * ρ ^ n)) := by
  have hCℝ : C.map (Int.castRingHom ℝ) * (1 - B.map (Nat.castRingHom ℝ)) =
      A.map (Nat.castRingHom ℝ) := by
    have hmap (F : ℕ⟦X⟧) :
        (F.map (Nat.castRingHom ℤ)).map (Int.castRingHom ℝ) = F.map (Nat.castRingHom ℝ) := by
      ext n
      simp
    simpa only [map_mul, map_sub, map_one, hmap] using congrArg (map (Int.castRingHom ℝ)) hC
  have hev (F : ℕ⟦X⟧) :
      (F.map (Nat.castRingHom ℝ)).evalAt ρ = ∑' n, ((coeff n F : ℕ) : ℝ) * ρ ^ n := by
    simp only [evalAt_def, coeff_map, eq_natCast, smul_eq_mul]
  have hnorm (F : ℕ⟦X⟧) (n : ℕ) :
      ‖coeff n (F.map (Nat.castRingHom ℝ))‖ * ρ ^ n = ((coeff n F : ℕ) : ℝ) * ρ ^ n := by
    simp only [coeff_map, eq_natCast, RCLike.norm_natCast]
  have := hasSum_coeff_mul_pow_of_mul_one_sub_eq hCℝ (ρ := ρ) (x := ρ)
    (by simpa only [hnorm] using hA) (by simpa only [hnorm] using hB)
    (by simpa only [hnorm] using hlt) (by rw [Real.norm_of_nonneg hρ])
  simpa only [coeff_map, eq_intCast, hev] using this

end PowerSeries
