/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The derivative of Wigner's small `d`-functions

`TauCeti.SU2.hasDerivAt_wignerSmallD_zero` computes the derivative of Edmonds's reduced
matrix elements at the identity. In the explicit finite sum, only terms with a single sine
factor contribute; the derivative vanishes off the two neighbouring diagonals.

This is the scalar calculation used to identify the infinitesimal `SU(2)` operators.
The group law `d(x) = d(β) d(x - β)` then gives the first-order recurrence in the column
index at every real `β` (`TauCeti.SU2.hasDerivAt_wignerSmallD`).

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.1.6)–(4.1.9), pp. 54–55, and (4.1.15), p. 57.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.7.2, pp. 334–335.
-/

public section

open Finset

namespace TauCeti.SU2

/-! ### The derivative of `d^j` at the identity -/

/-- For admissible indices, the derivative of `d^j_{m'm}` at `0` is the `s`-sum of its
coefficients at the terms with a single factor `sin (β / 2)`. -/
private theorem hasDerivAt_wignerSmallD_zero_sum {d i k : ℕ} (hi : i ≤ d) (hk : k ≤ d) :
    HasDerivAt (wignerSmallD d i k)
      (Real.sqrt ((i.factorial * (d - i).factorial : ℕ) / (k.factorial * (d - k).factorial : ℕ)) *
        ∑ s ∈ range (d - i + 1), ((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) *
          (-1) ^ (d - i - s) * (if 2 * d - i - k - 2 * s = 1 then 1 / 2 else 0)) 0 := by
  have hf : wignerSmallD d i k = fun β ↦
      Real.sqrt ((i.factorial * (d - i).factorial : ℕ) / (k.factorial * (d - k).factorial : ℕ)) *
        ∑ s ∈ range (d - i + 1), ((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) *
          (-1) ^ (d - i - s) * Real.cos (β / 2) ^ (2 * s + i + k - d) *
            Real.sin (β / 2) ^ (2 * d - i - k - 2 * s) := by
    funext β
    rw [wignerSmallD_def, ite_eq_left ⟨hi, hk⟩]
  rw [hf]
  refine (HasDerivAt.fun_sum fun s _ ↦ ?_).const_mul _
  simpa only [mul_assoc] using (hasDerivAt_cos_half_pow_mul_sin_half_pow_zero (2 * s + i + k - d)
    (2 * d - i - k - 2 * s)).const_mul (((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) *
      (-1) ^ (d - i - s))

/-- The coefficient sum of `hasDerivAt_wignerSmallD_zero_sum` on the subdiagonal `i = k + 1`. -/
private theorem wignerSmallD_deriv_sum_succ_left (d k : ℕ) :
    Real.sqrt (((k + 1).factorial * (d - (k + 1)).factorial : ℕ) /
          (k.factorial * (d - k).factorial : ℕ)) *
        ∑ s ∈ range (d - (k + 1) + 1), ((k.choose (d - (k + 1) - s) * (d - k).choose s : ℕ) : ℝ) *
          (-1) ^ (d - (k + 1) - s) * (if 2 * d - (k + 1) - k - 2 * s = 1 then 1 / 2 else 0) =
      1 / 2 * Real.sqrt ((d - k : ℕ) * ((k : ℝ) + 1)) := by
  by_cases hk : k + 1 ≤ d
  swap
  · rw [Finset.sum_eq_zero fun s _ ↦ by rw [ite_eq_right (by omega), mul_zero],
      show d - k = 0 by omega]
    simp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h₁ : k + 1 + n - (k + 1) = n := by omega
  have h₂ : k + 1 + n - k = n + 1 := by omega
  rw [h₁, h₂, Finset.sum_eq_single n]
  · rw [ite_eq_left (by omega), Nat.sub_self, Nat.choose_zero_right, Nat.choose_succ_self_right,
      Nat.factorial_succ, Nat.factorial_succ]
    have hr : (((k + 1) * k.factorial * n.factorial : ℕ) : ℝ) /
        ((k.factorial * ((n + 1) * n.factorial) : ℕ) : ℝ) = ((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hr, mul_comm ((n + 1 : ℕ) : ℝ) ((k : ℝ) + 1),
      Real.sqrt_mul_eq_mul_sqrt_div _ (by positivity)]
    push_cast
    ring
  · intro s hs hsn
    rw [ite_eq_right (by have := mem_range.mp hs; omega), mul_zero]
  · exact fun h ↦ absurd (self_mem_range_succ n) h

/-- The coefficient sum of `hasDerivAt_wignerSmallD_zero_sum` on the superdiagonal
`k = i + 1`. -/
private theorem wignerSmallD_deriv_sum_succ_right {d i : ℕ} (hi : i + 1 ≤ d) :
    Real.sqrt ((i.factorial * (d - i).factorial : ℕ) /
          ((i + 1).factorial * (d - (i + 1)).factorial : ℕ)) *
        ∑ s ∈ range (d - i + 1), (((i + 1).choose (d - i - s) * (d - (i + 1)).choose s : ℕ) : ℝ) *
          (-1) ^ (d - i - s) * (if 2 * d - i - (i + 1) - 2 * s = 1 then 1 / 2 else 0) =
      -(1 / 2 * Real.sqrt (((i + 1 : ℕ) : ℝ) * (d - (i + 1) + 1 : ℕ))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h₁ : i + 1 + n - (i + 1) = n := by omega
  have h₂ : i + 1 + n - i = n + 1 := by omega
  rw [h₁, h₂, Finset.sum_eq_single n]
  · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.choose_one_right, Nat.choose_self,
      Nat.factorial_succ, Nat.factorial_succ]
    have hr : ((i.factorial * ((n + 1) * n.factorial) : ℕ) : ℝ) /
        (((i + 1) * i.factorial * n.factorial : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hr, mul_comm ((i + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ),
      Real.sqrt_mul_eq_mul_sqrt_div _ (by positivity)]
    push_cast
    ring
  · intro s hs hsn
    rw [ite_eq_right (by have := mem_range.mp hs; omega), mul_zero]
  · exact fun h ↦ absurd (mem_range.mpr (by omega)) h

/-- For admissible indices, the coefficient sum of `hasDerivAt_wignerSmallD_zero_sum` vanishes
off the two neighbouring diagonals. -/
private theorem wignerSmallD_deriv_sum_eq_zero {d i k : ℕ} (hi : i ≤ d) (hk : k ≤ d)
    (h₁ : i + 1 ≠ k) (h₂ : i ≠ k + 1) :
    ∑ s ∈ range (d - i + 1), ((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) *
      (-1) ^ (d - i - s) * (if 2 * d - i - k - 2 * s = 1 then 1 / 2 else 0) = 0 := by
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  by_cases hc : 2 * d - i - k - 2 * s = 1
  · rw [Nat.choose_eq_zero_of_lt (show d - k < s by omega), mul_zero, Nat.cast_zero, zero_mul,
      zero_mul]
  · rw [ite_eq_right hc, mul_zero]

/-- **The derivative of `d^j` at the identity.** For `k ≤ d`, the derivative of
`β ↦ d^j_{m'm}(β)` at `β = 0` is `-(1 / 2) √(k (d - k + 1))` if `i + 1 = k`,
`(1 / 2) √((d - k) (k + 1))` if `i = k + 1`, and `0` otherwise: the entries of `i J_y`. -/
theorem hasDerivAt_wignerSmallD_zero {d i k : ℕ} (hk : k ≤ d) :
    HasDerivAt (wignerSmallD d i k)
      (if i + 1 = k then -(1 / 2 * Real.sqrt ((k : ℝ) * (d - k + 1 : ℕ)))
        else if i = k + 1 then 1 / 2 * Real.sqrt ((d - k : ℕ) * ((k : ℝ) + 1)) else 0) 0 := by
  by_cases hi : i ≤ d
  swap
  · -- For `i > d` the function vanishes identically and the claimed derivative is `0`.
    have hf : wignerSmallD d i k = fun _ ↦ 0 :=
      funext fun β ↦ by rw [wignerSmallD_def, ite_eq_right fun h ↦ hi h.1]
    rw [hf]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_deriv ?_
    split_ifs with h₁ h₂
    · omega
    · rw [show d - k = 0 by omega]
      simp
    · rfl
  refine (hasDerivAt_wignerSmallD_zero_sum hi hk).congr_deriv ?_
  split_ifs with h₁ h₂
  · subst h₁
    exact wignerSmallD_deriv_sum_succ_right hk
  · subst h₂
    exact wignerSmallD_deriv_sum_succ_left d k
  · rw [wignerSmallD_deriv_sum_eq_zero hi hk h₁ h₂, mul_zero]

/-! ### The derivative at an arbitrary angle -/

/-- **The first-order recurrence in the column index** [Vilenkin–Klimyk, §6.7.2]. For every
real `β`, every row `i` and every column `k ≤ d`,
`d/dβ d_{m'm} = ½ (√((j-m)(j+m+1)) d_{m',m+1} - √((j+m)(j-m+1)) d_{m',m-1})`; with `m = k - j`
the neighbours are the columns `k + 1` and `k - 1`, and the coefficients vanish at the ends
`k = d` and `k = 0`. -/
theorem hasDerivAt_wignerSmallD (d i k : ℕ) (hk : k ≤ d) (β : ℝ) :
    HasDerivAt (wignerSmallD d i k)
      (1 / 2 * (Real.sqrt ((d - k : ℕ) * (k + 1)) * wignerSmallD d i (k + 1) β -
        Real.sqrt (k * (d - k + 1 : ℕ)) * wignerSmallD d i (k - 1) β)) β := by
  -- by the group law, `d(x) = d(β) d(x - β)`, and `d(x - β)` has the derivative at `x = β`
  -- computed at the identity
  have hf : wignerSmallD d i k = fun x ↦
      ∑ μ ∈ range (d + 1), wignerSmallD d i μ β * wignerSmallD d μ k (x - β) := by
    funext x
    rw [← wignerSmallD_add, add_sub_cancel]
  rw [hf]
  have h := HasDerivAt.fun_sum (u := range (d + 1)) fun μ _ ↦
    ((HasDerivAt.comp_sub_const β β (f := wignerSmallD d μ k)
      (by rw [sub_self]; exact hasDerivAt_wignerSmallD_zero hk)).const_mul
      (wignerSmallD d i μ β))
  refine h.congr_deriv ?_
  -- only the neighbouring columns `μ = k - 1` and `μ = k + 1` contribute
  have hsplit : ∀ μ ∈ range (d + 1), wignerSmallD d i μ β *
      (if μ + 1 = k then -(1 / 2 * Real.sqrt ((k : ℝ) * (d - k + 1 : ℕ)))
        else if μ = k + 1 then 1 / 2 * Real.sqrt ((d - k : ℕ) * ((k : ℝ) + 1)) else 0) =
      (if μ = k + 1 then 1 / 2 * Real.sqrt ((d - k : ℕ) * ((k : ℝ) + 1)) *
          wignerSmallD d i μ β else 0) -
        (if μ + 1 = k then 1 / 2 * Real.sqrt ((k : ℝ) * (d - k + 1 : ℕ)) *
          wignerSmallD d i μ β else 0) := by
    intro μ _
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl hsplit, sum_sub_distrib, sum_ite_eq', mul_sub]
  congr 1
  · split_ifs with h
    · ring
    · rw [show d - k = 0 by rw [mem_range] at h; omega, Nat.cast_zero, zero_mul, Real.sqrt_zero,
        zero_mul, mul_zero]
  · rcases k with - | k
    · simp
    · simp only [Nat.add_right_cancel_iff, sum_ite_eq', mem_range, add_tsub_cancel_right]
      rw [ite_eq_left (by omega)]
      ring

end TauCeti.SU2
