/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Algebra.CharZero.IntCast
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Ring.Parity

/-!
# The weights of the complementary series of `SU(1,1)`

For real `τ` and an integer `n`, the weight `w(n) = Γ(τ - n + 1) / Γ(-τ - n)` is the weight of the
invariant Hermitian form `Σₙ w(n) conj(a n) b n` on the circle model of the complementary series
of `SU(1,1)` with `-1 < τ < 0`, where `a n` and `b n` are the Fourier coefficients of the two
functions (Vilenkin–Klimyk, §6.4.6). For `τ` not an integer all Gamma
values in it are finite and nonzero; then the weights are even in `n` and satisfy the recursion
`w(n + 1) / w(n) = (n + 1 + τ) / (n - τ)`, so that, with `ν = -(2τ + 1)`,
`w(j) / w(0) = ∏_{k=1}^{j} (2k - 1 - ν) / (2k - 1 + ν)`. For `-1 < τ < 0` they are positive, and at
`τ = -1/2` they all equal `1`.

## Main definitions

* `TauCeti.complementaryWeight τ n`: the weight `Γ(τ - n + 1) / Γ(-τ - n)`.

## Main results

* `TauCeti.complementaryWeight_neg`: `w(-n) = w(n)` for `τ` not an integer.
* `TauCeti.complementaryWeight_add_one`: `w(n + 1) = (n + 1 + τ) / (n - τ) · w(n)` for every
  real `τ`.
* `TauCeti.sin_pi_mul_add_one_ne_zero`: `sin (π (τ + 1)) ≠ 0` for `τ` not an integer.
* `TauCeti.Gamma_mul_Gamma_eq_complementaryWeight`: `Γ(τ - k + 1) Γ(τ + k + 1)` in terms of
  `w(k)`, for `τ` not an integer.
* `TauCeti.complementaryWeight_neg_one_half`: `w(n) = 1` at `τ = -1/2`.
* `TauCeti.complementaryWeight_pos`: for `-1 < τ < 0` the weights are positive and even, and all
  equal `1` at `τ = -1/2`.
* `TauCeti.complementaryWeight_div_complementaryWeight_zero`: `w(j) / w(0)` as a product, for
  `τ` not an integer; `TauCeti.complementaryWeight_ratio` is its case `-1 < τ < 0`.

## Implementation notes

Evenness is the reflection formula `Γ(s) Γ(1 - s) = π / sin(πs)` at `s = τ - n + 1` and at
`s = -τ - n`, whose sines agree since the two points add up to the odd integer `1 - 2n`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.4.6 (5)–(11), pp. 308–309.
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, §5-18, (5.168)–(5.170).

`TauCeti.Gamma_mul_Gamma_eq_complementaryWeight` is adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/SU11/MatrixElements.lean`
(`boostMatrixElement_complementary_weight`).
-/

public section

noncomputable section

open Real

namespace TauCeti

/-- The weight `Γ(τ - n + 1) / Γ(-τ - n)` of the invariant form of the complementary series of
`SU(1,1)`, meaningful for `-1 < τ < 0`. For integer `τ`, one or both arguments of `Γ` may be
poles, depending on `n`. -/
def complementaryWeight (τ : ℝ) (n : ℤ) : ℝ :=
  Gamma (τ - n + 1) / Gamma (-τ - n)

/-- The complementary-series weight, unfolded. -/
theorem complementaryWeight_def (τ : ℝ) (n : ℤ) :
    complementaryWeight τ n = Gamma (τ - n + 1) / Gamma (-τ - n) :=
  (rfl)

/-- For `τ` not an integer, every complementary-series weight is nonzero. -/
theorem complementaryWeight_ne_zero {τ : ℝ} (hτ : ∀ m : ℤ, τ ≠ m) (n : ℤ) :
    complementaryWeight τ n ≠ 0 := by
  rw [complementaryWeight_def]
  exact div_ne_zero
    (Gamma_ne_zero fun m h ↦ hτ (n - m - 1) (by push_cast; linarith))
    (Gamma_ne_zero fun m h ↦ hτ (m - n) (by push_cast; linarith))

/-- **Evenness.** For `τ` not an integer, `w(-n) = w(n)`. -/
@[simp] theorem complementaryWeight_neg {τ : ℝ} (hτ : ∀ m : ℤ, τ ≠ m) (n : ℤ) :
    complementaryWeight τ (-n) = complementaryWeight τ n := by
  -- `Γ(a) Γ(1 - a) = Γ(b) Γ(1 - b)` for `a = τ - n + 1`, `b = -τ - n`, since `a + b = 1 - 2n`
  have hsin : sin (π * (-τ - n)) = sin (π * (τ - n + 1)) := by
    rw [← sin_pi_sub (π * (τ - n + 1)), ← sin_sub_int_mul_two_pi (π - π * (τ - n + 1)) n]
    ring_nf
  have key : Gamma (τ - n + 1) * Gamma (1 - (τ - n + 1)) =
      Gamma (-τ - n) * Gamma (1 - (-τ - n)) := by
    rw [Gamma_mul_Gamma_one_sub, Gamma_mul_Gamma_one_sub, hsin]
  have hA := complementaryWeight_ne_zero hτ (-n)
  have hB := complementaryWeight_ne_zero hτ n
  rw [complementaryWeight_def, div_ne_zero_iff] at hA hB
  rw [complementaryWeight_def, complementaryWeight_def, div_eq_div_iff hA.2 hB.2]
  -- the reflected arguments `1 - a`, `1 - b` are the Gamma arguments of `w(-n)`
  rw [show 1 - (τ - n + 1) = -τ - ((-n : ℤ) : ℝ) by push_cast; ring,
    show 1 - (-τ - n) = τ - ((-n : ℤ) : ℝ) + 1 by push_cast; ring] at key
  linear_combination -key

/-- **The recursion of the weights.** `w(n + 1) = (n + 1 + τ) / (n - τ) · w(n)` for every real
`τ`; when `τ = n` or `τ = -n - 1` both sides are `0` (a pole of `Γ` in the numerator of `w(n + 1)`,
or in its denominator). -/
theorem complementaryWeight_add_one (τ : ℝ) (n : ℤ) :
    complementaryWeight τ (n + 1) = (n + 1 + τ) / (n - τ) * complementaryWeight τ n := by
  -- write the Gamma arguments of `w(n + 1)` as `τ - n` and `-τ - n - 1`, the arguments that the
  -- recurrence `Γ(x + 1) = x Γ(x)` relates to those of `w(n)`
  rw [complementaryWeight_def, complementaryWeight_def,
    show τ - ((n + 1 : ℤ) : ℝ) + 1 = τ - n by push_cast; ring,
    show -τ - ((n + 1 : ℤ) : ℝ) = -τ - n - 1 by push_cast; ring]
  -- in the two exceptional cases a Gamma argument is `0` and the rational factor vanishes too
  rcases eq_or_ne (τ - n) 0 with h₁ | h₁
  · rw [h₁, Gamma_zero, zero_div, show (n : ℝ) - τ = 0 by linarith, div_zero, zero_mul]
  rcases eq_or_ne (-τ - n - 1) 0 with h₂ | h₂
  · rw [h₂, Gamma_zero, div_zero, show (n : ℝ) + 1 + τ = 0 by linarith, zero_div, zero_mul]
  have h₃ : (n : ℝ) - τ ≠ 0 := fun h ↦ h₁ (by linarith)
  have hA : Gamma (τ - n + 1) = (τ - n) * Gamma (τ - n) := Gamma_add_one h₁
  have hB : Gamma (-τ - n) = (-τ - n - 1) * Gamma (-τ - n - 1) := by
    rw [← Gamma_add_one h₂, sub_add_cancel]
  -- both sides are `Γ(τ - n) / Γ(-τ - n - 1)` after cancelling `(n - τ) (-τ - n - 1) ≠ 0`
  rw [hA, hB, div_mul_div_comm,
    show ((n : ℝ) + 1 + τ) * ((τ - n) * Gamma (τ - n)) =
      ((n - τ) * (-τ - n - 1)) * Gamma (τ - n) by ring,
    show ((n : ℝ) - τ) * ((-τ - n - 1) * Gamma (-τ - n - 1)) =
      ((n - τ) * (-τ - n - 1)) * Gamma (-τ - n - 1) by ring,
    mul_div_mul_left _ _ (mul_ne_zero h₃ h₂)]

/-- For `τ` not an integer, `sin (π (τ + 1))` is nonzero. -/
theorem sin_pi_mul_add_one_ne_zero {τ : ℝ} (hτ : ∀ m : ℤ, τ ≠ m) : sin (π * (τ + 1)) ≠ 0 :=
  sin_ne_zero_iff.2 fun j hj ↦ hτ (j - 1) (by
    have := mul_right_cancel₀ pi_ne_zero (hj.trans (mul_comm _ _))
    push_cast
    linarith)

/-- **The Gamma factors of the reflection `τ ↦ -τ - 1`** in terms of the weights:
`Γ(τ - k + 1) Γ(τ + k + 1) = (-1)ᵏ w(k) π / sin (π (τ + 1))` for `τ` not an integer. -/
theorem Gamma_mul_Gamma_eq_complementaryWeight {τ : ℝ} (hτ : ∀ m : ℤ, τ ≠ m) (k : ℤ) :
    Gamma (τ - k + 1) * Gamma (τ + k + 1) =
      (-1) ^ k * complementaryWeight τ k * (π / sin (π * (τ + 1))) := by
  have hw := complementaryWeight_ne_zero hτ k
  rw [complementaryWeight_def, div_ne_zero_iff] at hw
  obtain ⟨-, hw⟩ := hw
  have hsin := sin_pi_mul_add_one_ne_zero hτ
  -- the reflection formula of `Γ` at `τ + k + 1`, whose sine is `(-1)ᵏ sin (π (τ + 1))`
  have h := Gamma_mul_Gamma_one_sub (τ + k + 1)
  rw [show 1 - (τ + k + 1) = -τ - k by ring, show π * (τ + k + 1) = π * (τ + 1) + k * π by ring,
    sin_add_int_mul_pi] at h
  rw [complementaryWeight_def]
  field_simp at h ⊢
  linear_combination (-1) ^ k * Gamma (τ - k + 1) * h -
    Gamma (τ - k + 1) * Gamma (τ + k + 1) * Gamma (-τ - k) * sin (π * (τ + 1)) *
      neg_one_zpow_mul_neg_one_zpow (β := ℝ) k

/-- At `τ = -1/2` all weights equal `1`. -/
@[simp] theorem complementaryWeight_neg_one_half (n : ℤ) :
    complementaryWeight (-1 / 2) n = 1 := by
  -- at `τ = -1/2` the two Gamma arguments coincide
  rw [complementaryWeight_def, show (-1 / 2 : ℝ) - n + 1 = -(-1 / 2) - n by ring]
  refine div_self (Gamma_ne_zero fun m h ↦ ?_)
  exact intCast_add_one_half_ne_intCast (K := ℝ) (-n) (-(m : ℤ)) (by push_cast; linarith)

/-- **Complementary weights.** For `-1 < τ < 0` the weights `w(n)` are positive and even in `n`;
at `τ = -1/2` they all equal `1`. -/
theorem complementaryWeight_pos (τ : ℝ) (hτ : τ ∈ Set.Ioo (-1) 0) (n : ℤ) :
    0 < complementaryWeight τ n ∧ complementaryWeight τ (-n) = complementaryWeight τ n ∧
      complementaryWeight (-1 / 2) n = 1 := by
  have hnot := ne_intCast_of_mem_Ioo_neg_one_zero hτ
  -- at `-m`, `m ∈ ℕ`, both Gamma arguments `τ + m + 1` and `m - τ` are positive
  have key (m : ℕ) : 0 < complementaryWeight τ (-m) := by
    rw [complementaryWeight_def]
    push_cast
    exact div_pos (Gamma_pos_of_pos (by linarith [hτ.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
      (Gamma_pos_of_pos (by linarith [hτ.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  refine ⟨?_, complementaryWeight_neg hnot n, complementaryWeight_neg_one_half n⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [← complementaryWeight_neg hnot]
    exact key m
  · exact key m

/-- **The ratio to the weight at `0`.** For `τ` not an integer,
`w(j) / w(0) = ∏_{k=1}^{j} (k + τ) / (k - 1 - τ)`. -/
theorem complementaryWeight_div_complementaryWeight_zero {τ : ℝ} (hτ : ∀ m : ℤ, τ ≠ m)
    (j : ℕ) : complementaryWeight τ j / complementaryWeight τ 0 =
      ∏ k ∈ Finset.Icc 1 j, ((k : ℝ) + τ) / (k - 1 - τ) := by
  induction j with
  | zero => simp [complementaryWeight_ne_zero hτ]
  | succ j ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih, Nat.cast_succ, complementaryWeight_add_one]
    push_cast
    ring

/-- **The ratio in terms of `ν`.** For `-1 < τ < 0`, with `ν = -(2τ + 1)`,
`w(j) / w(0) = ∏_{k=1}^{j} (2k - 1 - ν) / (2k - 1 + ν)`. -/
theorem complementaryWeight_ratio (τ : ℝ) (hτ : τ ∈ Set.Ioo (-1) 0) (j : ℕ) :
    let ν := -(2 * τ + 1)
    complementaryWeight τ j / complementaryWeight τ 0 =
      ∏ k ∈ Finset.Icc 1 j, (2 * (k : ℝ) - 1 - ν) / (2 * (k : ℝ) - 1 + ν) := by
  have hnot := ne_intCast_of_mem_Ioo_neg_one_zero hτ
  dsimp only
  rw [complementaryWeight_div_complementaryWeight_zero hnot]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  -- factor `2` out of numerator and denominator and cancel it
  rw [show 2 * (k : ℝ) - 1 - -(2 * τ + 1) = 2 * (k + τ) by ring,
    show 2 * (k : ℝ) - 1 + -(2 * τ + 1) = 2 * (k - 1 - τ) by ring, mul_div_mul_left _ _ two_ne_zero]

end TauCeti
