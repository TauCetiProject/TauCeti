/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Finite sums against the ladder weights of `SU(2)`

The raising and lowering operators of the spin-`n/2` representation act on the coefficients of a
vector in the standard basis `e_0, …, e_n` with the weights `√((p + 1)(n - p))`. This file collects
the finite-sum identities for these weights that the Clebsch–Gordan and recoupling theory uses on
coefficient vectors indexed by boxes of natural numbers. The summation identities hold for all
functions, with the weights vanishing at the ends of the range in place of boundary terms.

## Main results

* `TauCeti.SU2.sum_mul_sqrt_mul_succ`: summation by parts for one ladder step on `[0, n]`.
* `TauCeti.SU2.sum_mul_lowering_eq_sum_raising_mul`: on a box of three spins, lowering is adjoint
  to raising; `TauCeti.SU2.mul_sum_mul_eq_of_raising_of_lowering`: its consequence for vectors that
  raising and lowering send to multiples of other vectors, `α ⟪G', F'⟫ = β ⟪F, G⟫` when
  `J₊ F = α F'` and `J₋ G' = β G`.
* `TauCeti.SU2.eq_and_eq_of_succ_mul_sub_eq`: the factor `(j + m + 1)(j - m)` of `J₋ J₊`
  determines the spin `j` at a given weight `m`.
* `TauCeti.SU2.sum_mul_sqrt_mul_succ_pred`: summation by parts for the diagonal step
  `(q, r) ↦ (q + 1, r - 1)` of `2 J₁·J₂` on a box of two spins.
* `TauCeti.SU2.mul_eq_mul_of_ladder`, `TauCeti.SU2.sum_mul_mul_eq_of_ladder`: two solutions of the
  two-term relation `J₊ Y = 0` on a line of constant weight are proportional, so a solution is
  determined by its component along a normalized one; `TauCeti.SU2.eq_zero_of_ladder`: a zero
  propagates along a solution.

The same highest-weight uniqueness argument (a zero propagates, solutions are proportional, the
factor is an overlap) appears in lean-DLMF of B. J. Braams (<https://github.com/bjbraams/lean-DLMF>,
Apache-2.0), commit `a8ab17c`, file `DLMF/WignerSymbols/ThreeJLadder.lean`.

-/

public section

namespace TauCeti.SU2

open Finset

/-! ### Summation by parts -/

/-- Summation by parts for one ladder step on `[0, n]`. -/
theorem sum_mul_sqrt_mul_succ (n : ℕ) (F G : ℕ → ℝ) :
    ∑ p ∈ range (n + 1), F p * (Real.sqrt (((p + 1) * (n - p) : ℕ) : ℝ) * G (p + 1)) =
      ∑ p ∈ range (n + 1), Real.sqrt ((p * (n + 1 - p) : ℕ) : ℝ) * F (p - 1) * G p := by
  rw [sum_range_succ, sum_range_succ']
  simp only [Nat.sub_self, mul_zero, Nat.cast_zero, Real.sqrt_zero, zero_mul, add_zero,
    Nat.add_sub_add_right, Nat.add_sub_cancel]
  exact sum_congr rfl fun p _ ↦ by ring

/-- Lowering on a three-spin box is adjoint to raising: `⟪F, J₋ G⟫ = ⟪J₊ F, G⟫`. -/
theorem sum_mul_lowering_eq_sum_raising_mul (a b c : ℕ) (F G : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        F p q r * (Real.sqrt (((p + 1) * (a - p) : ℕ) : ℝ) * G (p + 1) q r +
          Real.sqrt (((q + 1) * (b - q) : ℕ) : ℝ) * G p (q + 1) r +
          Real.sqrt (((r + 1) * (c - r) : ℕ) : ℝ) * G p q (r + 1)) =
      ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        (Real.sqrt ((p * (a + 1 - p) : ℕ) : ℝ) * F (p - 1) q r +
          Real.sqrt ((q * (b + 1 - q) : ℕ) : ℝ) * F p (q - 1) r +
          Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) * F p q (r - 1)) * G p q r := by
  simp only [mul_add (R := ℝ), add_mul (R := ℝ), sum_add_distrib]
  congr 1
  · congr 1
    · conv_lhs => rw [← sum_comm_cycle]
      conv_rhs => rw [← sum_comm_cycle]
      exact sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦
        sum_mul_sqrt_mul_succ a (fun p ↦ F p q r) (fun p ↦ G p q r)
    · refine sum_congr rfl fun p _ ↦ ?_
      conv_lhs => rw [sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun r _ ↦
        sum_mul_sqrt_mul_succ b (fun q ↦ F p q r) (fun q ↦ G p q r)
  · exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦
      sum_mul_sqrt_mul_succ c (fun r ↦ F p q r) (fun r ↦ G p q r)

/-- **Raising and lowering relations under the adjointness** on a box of three spins: if raising
`F` gives `α F'` and lowering `G'` gives `β G`, then `α ⟪G', F'⟫ = β ⟪F, G⟫`. -/
theorem mul_sum_mul_eq_of_raising_of_lowering {a b c : ℕ} {F F' G G' : ℕ → ℕ → ℕ → ℝ}
    {α β : ℝ}
    (hF : ∀ p q r, Real.sqrt ((p * (a + 1 - p) : ℕ) : ℝ) * F (p - 1) q r +
      Real.sqrt ((q * (b + 1 - q) : ℕ) : ℝ) * F p (q - 1) r +
      Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) * F p q (r - 1) = α * F' p q r)
    (hG : ∀ p q r, Real.sqrt (((p + 1) * (a - p) : ℕ) : ℝ) * G' (p + 1) q r +
      Real.sqrt (((q + 1) * (b - q) : ℕ) : ℝ) * G' p (q + 1) r +
      Real.sqrt (((r + 1) * (c - r) : ℕ) : ℝ) * G' p q (r + 1) = β * G p q r) :
    α * ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), G' p q r * F' p q r =
      β * ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), F p q r * G p q r := by
  simp only [mul_sum]
  calc _ = ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        (Real.sqrt ((p * (a + 1 - p) : ℕ) : ℝ) * F (p - 1) q r +
          Real.sqrt ((q * (b + 1 - q) : ℕ) : ℝ) * F p (q - 1) r +
          Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) * F p q (r - 1)) * G' p q r :=
        sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ by
          rw [hF]
          ring
    _ = _ := (sum_mul_lowering_eq_sum_raising_mul a b c F G').symm
    _ = _ := sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ by
          rw [hG]
          ring

/-- Summation by parts for the diagonal step `(q, r) ↦ (q + 1, r - 1)` of the Casimir
recursion. -/
theorem sum_mul_sqrt_mul_succ_pred (b c : ℕ) (F H : ℕ → ℕ → ℝ) :
    ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        F q r * (Real.sqrt (((b - q) * (q + 1) * (c + 1 - r) * r : ℕ) : ℝ) * H (q + 1) (r - 1)) =
      ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
        Real.sqrt (((b + 1 - q) * q * (c - r) * (r + 1) : ℕ) : ℝ) * F (q - 1) (r + 1) * H q r := by
  have hs : ∀ x y z w : ℕ, Real.sqrt ((x * y * z * w : ℕ) : ℝ) =
      Real.sqrt ((y * x : ℕ) : ℝ) * Real.sqrt ((w * z : ℕ) : ℝ) := fun x y z w ↦ by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
    congr 2
    ring
  simp only [hs]
  calc ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), F q r *
        (Real.sqrt (((q + 1) * (b - q) : ℕ) : ℝ) * Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) *
          H (q + 1) (r - 1))
      = ∑ r ∈ range (c + 1), ∑ q ∈ range (b + 1), F q r *
        (Real.sqrt (((q + 1) * (b - q) : ℕ) : ℝ) *
          (Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) * H (q + 1) (r - 1))) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ r ∈ range (c + 1), ∑ q ∈ range (b + 1), Real.sqrt ((q * (b + 1 - q) : ℕ) : ℝ) *
        F (q - 1) r * (Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) * H q (r - 1)) :=
        sum_congr rfl fun r _ ↦ sum_mul_sqrt_mul_succ b (fun q ↦ F q r)
          (fun q ↦ Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) * H q (r - 1))
    _ = ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), Real.sqrt ((r * (c + 1 - r) : ℕ) : ℝ) *
        H q (r - 1) * (Real.sqrt ((q * (b + 1 - q) : ℕ) : ℝ) * F (q - 1) r) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), H q r *
        (Real.sqrt (((r + 1) * (c - r) : ℕ) : ℝ) *
          (Real.sqrt ((q * (b + 1 - q) : ℕ) : ℝ) * F (q - 1) (r + 1))) :=
        sum_congr rfl fun q _ ↦ (sum_mul_sqrt_mul_succ c (fun r ↦ H q r)
          (fun r ↦ Real.sqrt ((q * (b + 1 - q) : ℕ) : ℝ) * F (q - 1) r)).symm
    _ = _ := sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-! ### The two-term relation of a highest weight -/

/-- The ladder weight `√((p + 1)(n - p))` is positive for `p < n`. -/
theorem sqrt_succ_mul_sub_pos {p n : ℕ} (h : p < n) :
    0 < Real.sqrt (((p + 1) * (n - p) : ℕ) : ℝ) :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.mul_pos p.succ_pos (Nat.sub_pos_of_lt h)))

/-- The ladder factor `(i + 1)(d - i) = (j + m + 1)(j - m)` determines the spin at a given weight:
for `m = i - d / 2 = i' - d' / 2` in range, equal factors force `d = d'` and `i = i'`. -/
theorem eq_and_eq_of_succ_mul_sub_eq {i d i' d' : ℕ} (hi : i ≤ d) (hi' : i' ≤ d')
    (hw : 2 * i + d' = 2 * i' + d) (h : (i + 1) * (d - i) = (i' + 1) * (d' - i')) :
    d = d' ∧ i = i' := by
  zify [hi, hi'] at h hw
  have h0 : ((i' : ℤ) - i) * (d + 1 + i' - i) = 0 := by linear_combination -h - (i' + 1) * hw
  rcases mul_eq_zero.1 h0 with h0 | h0 <;> omega

/-- Two solutions of the two-term top relation on the line `p + l = n + l₀` are proportional:
`Y(n - k, l₀ + k) C(n, l₀) = Y(n, l₀) C(n - k, l₀ + k)`. -/
theorem mul_eq_mul_of_ladder {n m l₀ : ℕ} {Y C : ℕ → ℕ → ℝ}
    (hY : ∀ p l, Real.sqrt (((p + 1) * (n - p) : ℕ) : ℝ) * Y p (l + 1) +
      Real.sqrt (((l + 1) * (m - l) : ℕ) : ℝ) * Y (p + 1) l = 0)
    (hC : ∀ p l, Real.sqrt (((p + 1) * (n - p) : ℕ) : ℝ) * C p (l + 1) +
      Real.sqrt (((l + 1) * (m - l) : ℕ) : ℝ) * C (p + 1) l = 0) :
    ∀ k ≤ n, Y (n - k) (l₀ + k) * C n l₀ = Y n l₀ * C (n - k) (l₀ + k) := by
  intro k
  induction k with
  | zero => intro _; simp only [Nat.sub_zero, add_zero]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have h₁ := hY (n - (k + 1)) (l₀ + k)
    have h₂ := hC (n - (k + 1)) (l₀ + k)
    rw [show n - (k + 1) + 1 = n - k by omega] at h₁ h₂
    refine mul_left_cancel₀ (sqrt_succ_mul_sub_pos (p := n - (k + 1)) (n := n) (by omega)).ne' ?_
    rw [show n - (k + 1) + 1 = n - k by omega, ← add_assoc]
    linear_combination C n l₀ * h₁ - Y n l₀ * h₂ -
      Real.sqrt (((l₀ + k + 1) * (m - (l₀ + k)) : ℕ) : ℝ) * ih

/-- A zero propagates along a solution of the two-term top relation: if `Y(0, l₀) = 0` and
`n ≤ l₀ ≤ m`, then `Y(p, l₀ - p) = 0` for all `p ≤ n`. -/
theorem eq_zero_of_ladder {n m l₀ : ℕ} {Y : ℕ → ℕ → ℝ}
    (hY : ∀ p l, Real.sqrt (((p + 1) * (n - p) : ℕ) : ℝ) * Y p (l + 1) +
      Real.sqrt (((l + 1) * (m - l) : ℕ) : ℝ) * Y (p + 1) l = 0)
    (h₀ : Y 0 l₀ = 0) (hn : n ≤ l₀) (hm : l₀ ≤ m) : ∀ p ≤ n, Y p (l₀ - p) = 0 := by
  intro p
  induction p with
  | zero => intro _; simpa using h₀
  | succ p ih =>
    intro hp
    have h := hY p (l₀ - (p + 1))
    have hp' : Y p (l₀ - (p + 1) + 1) = 0 := by
      rw [show l₀ - (p + 1) + 1 = l₀ - p by omega]; exact ih (by omega)
    rw [hp', mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_left
      (sqrt_succ_mul_sub_pos (p := l₀ - (p + 1)) (n := m) (by omega)).ne'

/-- The component along the top coefficients of a solution `Y` of the two-term top relation:
`⟪Y, C⟫ C(n, l₀) = Y(n, l₀)` for a normalized solution `C` supported on `p + l = n + l₀`. -/
theorem sum_mul_mul_eq_of_ladder {n m l₀ : ℕ} {Y C : ℕ → ℕ → ℝ}
    (hY : ∀ p l, Real.sqrt (((p + 1) * (n - p) : ℕ) : ℝ) * Y p (l + 1) +
      Real.sqrt (((l + 1) * (m - l) : ℕ) : ℝ) * Y (p + 1) l = 0)
    (hC : ∀ p l, Real.sqrt (((p + 1) * (n - p) : ℕ) : ℝ) * C p (l + 1) +
      Real.sqrt (((l + 1) * (m - l) : ℕ) : ℝ) * C (p + 1) l = 0)
    (hw : ∀ p l, p ≤ n → C p l ≠ 0 → p + l = n + l₀)
    (h₁ : ∑ p ∈ range (n + 1), ∑ l ∈ range (m + 1), C p l * C p l = 1) :
    (∑ p ∈ range (n + 1), ∑ l ∈ range (m + 1), Y p l * C p l) * C n l₀ = Y n l₀ := by
  have key : ∀ p ∈ range (n + 1), ∀ l ∈ range (m + 1),
      Y p l * C p l * C n l₀ = Y n l₀ * (C p l * C p l) := by
    intro p hp l _
    by_cases hc : C p l = 0
    · simp [hc]
    · have hpn : p ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hp)
      have h := mul_eq_mul_of_ladder (l₀ := l₀) hY hC (n - p) (Nat.sub_le n p)
      rw [Nat.sub_sub_self hpn, show l₀ + (n - p) = l by have := hw p l hpn hc; omega] at h
      rw [mul_right_comm, h]
      ring
  simp only [sum_mul]
  rw [sum_congr rfl fun p hp ↦ sum_congr rfl fun l hl ↦ key p hp l hl]
  simp only [← mul_sum, h₁, mul_one]

end TauCeti.SU2
